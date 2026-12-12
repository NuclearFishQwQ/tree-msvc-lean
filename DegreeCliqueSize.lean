import DegreeCliqueFinal
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace MSVC.Degree.Clique

theorem length_flat_le {A B : Type} (xs : List A) (f : A → List B) (m : Nat)
    (h : ∀ a ∈ xs,(f a).length≤m) : (xs.flatMap f).length≤xs.length*m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have q := h a List.mem_cons_self
    have t := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem candidate_count (G : Graph) (k : Nat) :
    (candidates G k).length ≤ (k+k*k)*((G.n+1)*(G.n+1)) := by
  have sub := (unique_sublist (raw G k)).length_le
  have a : ((List.range k).flatMap (fun i => (List.range G.n).map (Object.vertex i))).length≤k*G.n := by
    simpa only [List.length_range] using length_flat_le (List.range k)
      (fun i => (List.range G.n).map (Object.vertex i)) G.n (by simp)
  have b : ((List.range k).flatMap (fun i => (List.range k).flatMap (fun j =>
        (List.range G.n).flatMap (fun u =>
          ((List.range G.n).filter (fun v => decide (i<j) && G.adj u v)).map
            (Object.edge i j u))))).length ≤ k*(k*(G.n*G.n)) := by
    apply Nat.le_trans (length_flat_le (List.range k) _ (k*(G.n*G.n)) ?_) (by simp)
    intro i _
    apply Nat.le_trans (length_flat_le (List.range k) _ (G.n*G.n) ?_) (by simp)
    intro j _
    apply Nat.le_trans (length_flat_le (List.range G.n) _ G.n ?_) (by simp)
    intro u _
    rw [List.length_map]
    simpa only [List.length_range] using
      (List.filter_sublist (p:=fun v => decide (i<j) && G.adj u v) (l:=List.range G.n)).length_le
  have e : k*G.n+k*(k*(G.n*G.n)) ≤ (k+k*k)*((G.n+1)*(G.n+1)) := by
    rw [Nat.add_mul,Nat.mul_assoc k k]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ ?_) (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))))
    have h := Nat.mul_le_mul_right (G.n+1) (show 1≤G.n+1 by omega)
    simp only [Nat.one_mul] at h
    omega
  change (candidates G k).length≤_ at sub
  simp only [raw,List.length_append] at sub
  omega

def numberScale (N : Nat) := (N+1)*(N+1)
def cap (k N : Nat) := (k+1)*numberScale N

theorem small_product {k N x : Nat} (le : x≤numberScale N) : (k-1)*x≤cap k N :=
  Nat.mul_le_mul (by omega) le

theorem square_cap (N : Nat) : N*N≤numberScale N :=
  Nat.mul_le_mul (by omega) (by omega)

theorem number_le_scale (N : Nat) : N ≤ numberScale N := by
  have h := Nat.mul_le_mul_right (N+1) (show 1≤N+1 by omega)
  unfold numberScale
  simp only [Nat.one_mul] at h; omega

theorem nat_le_cap (k N : Nat) : numberScale N ≤ cap k N := by
  have h := Nat.mul_le_mul_right (numberScale N) (show 1≤k+1 by omega)
  simpa [cap] using h

theorem basic_vc (k N a j : Nat) : vc k N a j ≤ cap k N := by
  have nn := number_le_scale N
  have sq := square_cap N
  have lc := nat_le_cap k N
  have lf : 1≤numberScale N := by unfold numberScale; exact Nat.mul_pos (by omega) (by omega)
  cases j with
  | zero => simpa [vc] using Nat.le_trans lf lc
  | succ j =>
    cases j with
    | zero => simp [vc]
    | succ j =>
      cases j with
      | zero => exact small_product (Nat.le_trans (Nat.sub_le ..) nn)
      | succ j => exact small_product (Nat.le_trans (Nat.sub_le ..) sq)

theorem basic_tc (k N j : Nat) : tc k N j ≤ cap k N := by
  have nn := number_le_scale N
  have sq := square_cap N
  have lf : 1≤numberScale N := by unfold numberScale; exact Nat.mul_pos (by omega) (by omega)
  cases j with
  | zero => simpa [tc] using Nat.le_trans lf (nat_le_cap k N)
  | succ j =>
    cases j with
    | zero => simpa [tc] using (Nat.mul_le_mul (show k-1≤k+1 by omega) lf)
    | succ j =>
      cases j with
      | zero => exact small_product nn
      | succ j => exact small_product sq

theorem basic_ec (k N b j : Nat) (h : b≤N) : ec b j ≤ cap k N := by
  have nn := Nat.le_trans (number_le_scale N) (nat_le_cap k N)
  have sq := Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_trans (square_cap N) (nat_le_cap k N))
  have lf : 1≤numberScale N := by unfold numberScale; exact Nat.mul_pos (by omega) (by omega)
  cases j with
  | zero => simp [ec]
  | succ j =>
    cases j with
    | zero => simpa [ec] using Nat.le_trans lf (nat_le_cap k N)
    | succ j =>
      cases j with
      | zero => exact Nat.le_trans h nn
      | succ j => exact sq

theorem feature_cap {G : Graph} {k : Nat} {o : Object} (h : Good G k o) (i j : Nat) :
    feature k G.n o i j ≤ 2*cap k G.n := by
  unfold feature
  have le_v : ((atVertex i o).map (fun a => vc k G.n a j)).getD 0 ≤ cap k G.n := by
    cases hv : atVertex i o with
    | none => simp
    | some a => exact basic_vc ..
  have le_e : ((atEdge i o).map (fun b => ec b.2 j)).getD 0 ≤ cap k G.n := by
    cases o with
    | vertex _ _ => simp [atEdge]
    | edge l r a b =>
      have h1 : a≤G.n := Nat.le_of_lt h.2.2.1
      have h2 : b≤G.n := Nat.le_of_lt h.2.2.2.1
      by_cases e : i=l
      · simpa [atEdge,e] using basic_ec k G.n a j h1
      · by_cases f : i=r
        · have ne : r≠l := by have := h.1; omega
          simpa [atEdge,f,ne] using basic_ec k G.n b j h2
        · simp [atEdge,e,f]
  omega

theorem size_code (k M : Nat) (f : Nat → Nat → Nat)
    (h : ∀ i<k, ∀ j<4, f i j≤M) : (encode k f).length≤k*(4*M) := by
  unfold encode
  apply Nat.le_trans (length_flat_le (List.range k) _ (4*M) ?_) (by simp)
  intro i hi
  apply Nat.le_trans (length_flat_le (List.range 4) _ M ?_) (by simp)
  intro j hj
  rw [List.length_replicate]
  exact h i (List.mem_range.mp hi) j (List.mem_range.mp hj)

def unaryFactor (k : Nat) := (k+k*k)*(k*(4*(2*(k+1)))) + k*(4*(k+1))+1

theorem unary_clique_size (G : Graph) (k : Nat) :
    unarySize (vectors G k) ≤ unaryFactor k * (numberScale G.n*numberScale G.n) := by
  let n := numberScale G.n
  let p := k+k*k
  let q := k*(4*(2*(k+1)))
  let r := k*(4*(k+1))
  have h1 : (candidates G k).length≤p*n := candidate_count G k
  have h2 : ∀ a ∈ (vectors G k).items, a.length≤q*n := by
    intro a ha
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
    have le := size_code k (2*cap k G.n) (feature k G.n o)
      (fun i _ j _ => feature_cap (good_iff.mp ho) i j)
    simpa only [q,n,cap,Nat.mul_assoc] using le
  have uu := list_sum_le (xs:=(vectors G k).items.map List.length) (H:=q*n) (by
    intro a h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact h2 b hb)
  rw [List.length_map] at uu
  have l : (vectors G k).items.length=(candidates G k).length := by simp [vectors]
  rw [l] at uu
  have mul := Nat.mul_le_mul_right (q*n) h1
  have com : p*n*(q*n)=(p*q)*(n*n) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
  rw [com] at mul
  have target : (vectors G k).target.length≤r*n := by
    have le := size_code k (cap k G.n) (fun _ => tc k G.n) (fun _ _ j _ => basic_tc k G.n j)
    simpa only [r,n,cap,Nat.mul_assoc,vectors] using le
  have pos : 1≤n := by unfold n numberScale; exact Nat.mul_pos (by omega) (by omega)
  have nn := Nat.mul_le_mul_right n pos
  simp only [Nat.one_mul] at nn
  have nnt := Nat.mul_le_mul_left r nn
  change unarySize (vectors G k) ≤ (p*q+r+1)*(n*n)
  unfold unarySize units
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

def exponentFactor (k : Nat) := factor (4*k)*unaryFactor k

/-- The source graph is presented by its Boolean adjacency predicate on
    n labelled vertices. The target is the explicit tree and doubled budget. -/
theorem clique_to_tree_bound (G : Graph) (k : Nat) :
    let I := vectors G k
    let (vs,es,K) := output I
    (HasClique G k ↔ GraphYes vs es K) ∧
    B.Rooted vs es 0 (tree I).dep ∧
    ShallowSpine (tree I) ∧
    (∀ v ∈ vs, incident es v≤8*k+7) ∧ incident es 0=8*k+7 ∧
    vs.length≤exponentFactor k * ((G.n+1)*(G.n+1)*((G.n+1)*(G.n+1))) ∧
    let A : Int := (layerFactor (4*k):Int)*unarySize I
    0≤K ∧ K≤(8*k+7:Int)*(A*A+A) := by
  have e := clique_to_tree G k
  obtain ⟨h,s,p,m,r,l⟩ := e
  refine ⟨h,s,p,m,r,?_ ,?_⟩
  · exact Nat.le_trans l (by
      have q := Nat.mul_le_mul_left (factor (4*k)) (unary_clique_size G k)
      simpa only [exponentFactor,numberScale,Nat.mul_assoc] using q)
  · change 0≤budget (vectors G k) ∧ _
    have b := budget_bound (vectors G k)
    dsimp only at b
    have H : (hubDegree (vectors G k).d:Int)=(8*k+7:Int) := by
      change (hubDegree (4*k):Int)=_
      unfold hubDegree dimensionCap
      simp only [Int.natCast_add,Int.natCast_mul]; omega
    rw [H] at b; exact b

end MSVC.Degree.Clique

#print axioms MSVC.Degree.Clique.clique_to_tree_bound
