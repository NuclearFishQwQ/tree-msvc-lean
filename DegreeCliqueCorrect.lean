import DegreeClique
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MSVC.Degree.Clique

theorem filterMap_nodup {A B : Type} {xs : List A} {f : A → Option B}
    (nd : xs.Nodup)
    (key : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c, f a=some c → f b=some c → a=b) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    have tail := ih nd (fun a ha b hb c ha' hb' =>
      key a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) c ha' hb')
    cases he : f a with
    | none => simpa [List.filterMap_cons,he] using tail
    | some c =>
      rw [List.filterMap_cons,he,List.nodup_cons]
      exact ⟨fun hh => by
        obtain ⟨b,hb,e⟩ := List.mem_filterMap.mp hh
        have eq := key a List.mem_cons_self b (List.mem_cons_of_mem _ hb) c he e
        subst b; contradiction,tail⟩

theorem perm_of_subset_length {A : Type} [DecidableEq A] {xs ys : List A}
    (nd : xs.Nodup) (inset : xs ⊆ ys) (le : ys.length ≤ xs.length) :
    xs.Perm ys := by
  induction xs generalizing ys with
  | nil => have e : ys=[] := List.length_eq_zero_iff.mp (by simpa using le); subst ys; exact .nil
  | cons a xs ih =>
    have hm := inset (List.mem_cons_self (a:=a) (l:=xs))
    have p : ys.Perm (a::ys.erase a) := List.perm_cons_erase hm
    have len := p.length_eq
    have nd' := List.nodup_cons.mp nd
    have sub : xs ⊆ ys.erase a := by
      intro x hx
      have hx' : x∈a::ys.erase a := p.mem_iff.mp (inset (List.mem_cons_of_mem _ hx))
      exact (List.mem_cons.mp hx').resolve_left (fun eq => nd'.1 (eq ▸ hx))
    have pl := ih nd'.2 sub (by simp only [List.length_cons] at len le; omega)
    exact (pl.cons _).trans p.symm

theorem feature_sum (k N i j : Nat) (xs : List Object) :
    S xs (fun o => (feature k N o i j:Int)) =
      S (vsAt i xs) (fun a => (vc k N a j:Int)) +
      S (esAt i xs) (fun e => (ec e.2 j:Int)) := by
  unfold vsAt esAt
  rw [s_filterMap',s_filterMap',← s_add]
  apply s_congr; intro o _
  cases h : atVertex i o <;> cases g : atEdge i o <;> simp [feature,h,g]

theorem vertex_good {G : Graph} {k i a : Nat} {xs : List Object}
    (good : ∀ o ∈ xs, Good G k o) (h : a∈vsAt i xs) :
    i<k ∧ a<G.n ∧ Object.vertex i a ∈ xs := by
  obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp h
  cases o with
  | edge _ _ _ _ => simp [atVertex] at eq
  | vertex j b =>
    by_cases e : j=i
    · subst j
      have r : b=a := by simpa [atVertex] using eq
      subst b
      exact ⟨(good _ ho).1,(good _ ho).2,ho⟩
    · simp [atVertex,e] at eq

theorem edge_good {G : Graph} {k i j a : Nat} {xs : List Object}
    (good : ∀ o ∈ xs, Good G k o) (h : (j,a)∈esAt i xs) :
    i<k ∧ j<k ∧ i≠j ∧
    (∃ b<G.n, (Object.edge i j a b ∈ xs ∧ i<j ∧ G.adj a b=true) ∨
                 (Object.edge j i b a ∈ xs ∧ j<i ∧ G.adj b a=true)) := by
  obtain ⟨o,ho,eq⟩ := List.mem_filterMap.mp h
  cases o with
  | vertex _ _ => simp [atEdge] at eq
  | edge p q a' b =>
    have gp := good _ ho
    unfold Good at gp
    by_cases e : i=p
    · subst p
      have ep : (q,a')=(j,a) := by simpa [atEdge] using eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep
      exact ⟨by omega,gp.2.1,by omega,b,gp.2.2.2.1,.inl ⟨ho,gp.1,gp.2.2.2.2⟩⟩
    · by_cases ex : i=q
      · subst q
        have ep : (p,b)=(j,a) := by simpa [atEdge,e] using eq
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj ep
        exact ⟨gp.2.1,by omega,by omega,a',gp.2.2.1,.inr ⟨ho,gp.1,gp.2.2.2.2⟩⟩
      · simp [atEdge,e,ex] at eq

theorem square_nn (z : Int) : 0≤z*z := by
  by_cases h : 0≤z
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem zero_squares {A : Type} {xs : List A} (f : A → Int)
    (h : S xs (fun x => f x*f x)=0) : ∀ a ∈ xs, f a=0 := by
  have nn (l : List A) : 0 ≤ S l (fun x => f x*f x) := by
    have z := s_le (xs:=l) (f:=fun _ => 0) (g:=fun x => f x*f x)
      (fun x _ => square_nn (f x))
    simpa [s_const] using z
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [s_cons] at h
    have q := nn as
    have p := square_nn (f a)
    have z : f a*f a=0 := by omega
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (Int.mul_eq_zero.mp z).elim id id
    · exact ih (by omega) _ hb

theorem squares_expand {A : Type} (l : List A) (f : A → Int) (a : Int) :
    S l (fun x => (f x-a)*(f x-a)) =
      S l (fun x => f x*f x) + (l.length:Int)*(a*a) - 2*a*S l f := by
  have e : S l (fun x => (f x-a)*(f x-a)) =
      S l (fun x => f x*f x + a*a - (2*a)*f x) := by
    apply s_congr; intro x _
    simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm (f x) a,show (2:Int)=1+1 by decide,
      Int.add_mul,Int.one_mul]
    omega
  rw [e,s_sub,s_add,s_const,s_scale]

theorem moments {G : Graph} {k i : Nat} {xs : List Object} (h : Balances G k xs)
    (hi : i<k) (ok : ∀ o ∈ xs, Good G k o) :
    ∃ a, vsAt i xs = [a] ∧ a<G.n ∧ (esAt i xs).length = k-1 ∧
      ∀ b ∈ esAt i xs, b.2=a := by
  have cv := h i hi 0 (by decide)
  rw [feature_sum] at cv
  simp only [vc,ec,tc,s_const,Int.mul_one,Int.mul_zero,Int.add_zero] at cv
  obtain ⟨a,aa⟩ := List.length_eq_one_iff.mp (by omega : (vsAt i xs).length=1)
  have ta := (vertex_good ok (show a∈vsAt i xs by simp [aa])).2.1
  have ce := h i hi 1 (by decide)
  rw [feature_sum] at ce
  simp only [vc,ec,tc,s_const,Int.mul_one,Int.mul_zero,Int.zero_add] at ce
  have c : (esAt i xs).length=k-1 := by omega
  have cs := h i hi 2 (by decide)
  rw [feature_sum,aa] at cs
  simp only [s_cons,s_nil,Int.add_zero,vc,ec,tc,Int.natCast_mul] at cs
  rw [show ((G.n-a:Nat):Int)=(G.n:Int)-a by omega,Int.mul_sub] at cs
  have cs' : S (esAt i xs) (fun e => (e.2:Int)) = ((k-1:Nat):Int)*a := by omega
  have cq := h i hi 3 (by decide)
  rw [feature_sum,aa] at cq
  have ge := Nat.mul_le_mul (Nat.le_of_lt ta) (Nat.le_of_lt ta)
  simp only [s_cons,s_nil,Int.add_zero,vc,ec,tc] at cq
  have ec : ((G.n*G.n-a*a:Nat):Int) = (G.n:Int)*G.n - (a:Int)*a := by
    rw [← Int.natCast_mul,← Int.natCast_mul]; omega
  rw [Int.natCast_mul,ec,Int.mul_sub,Int.natCast_mul,Int.natCast_mul] at cq
  simp only [Int.natCast_mul] at cq
  have cq' : S (esAt i xs) (fun e => (e.2:Int)*(e.2:Int)) = ((k-1:Nat):Int)*(a*a) := by omega
  have eq : S (esAt i xs) (fun e => (((e.2:Nat):Int)-a)*(((e.2:Nat):Int)-a)) = 0 := by
    rw [squares_expand,cs',cq',c]
    rw [show (2:Int)=1+1 by decide,Int.add_mul,Int.one_mul,Int.add_mul]
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  refine ⟨a,aa,ta,c,fun b hb => ?_⟩
  have z := zero_squares (fun e : Nat×Nat => ((e.2:Nat):Int)-a) eq b hb
  change (b.2:Int)-(a:Int)=0 at z
  omega

theorem edge_fidelity {xs : List Object} {a : Nat → Nat}
    (fit : ∀ i (p : Nat×Nat), p∈esAt i xs → p.2=a i)
    {i j u v : Nat} (ij : i<j) (he : Object.edge i j u v∈xs) : u=a i ∧ v=a j := by
  constructor
  · exact fit i (j,u) (List.mem_filterMap.mpr ⟨_,he,by simp [atEdge]⟩)
  · exact fit j (i,v) (List.mem_filterMap.mpr ⟨_,he,by simp [atEdge,show j≠i by omega]⟩)

theorem neighbor_nodup {G : Graph} {k i : Nat} {xs : List Object} {a : Nat → Nat}
    (ok : ∀ o ∈ xs, Good G k o) (nd : xs.Nodup)
    (fit : ∀ i (p : Nat×Nat), p∈esAt i xs → p.2=a i) :
    ((esAt i xs).map Prod.fst).Nodup := by
  rw [esAt,List.map_filterMap]
  apply filterMap_nodup nd
  intro e he e' he' j ej ej'
  have g := ok e he
  have g' := ok e' he'
  cases e with
  | vertex _ _ => simp [atEdge] at ej
  | edge p q u v =>
    cases e' with
    | vertex _ _ => simp [atEdge] at ej'
    | edge p' q' u' v' =>
      have gp : p<q := g.1
      have gp' : p'<q' := g'.1
      obtain ⟨rfl,rfl⟩ := edge_fidelity fit gp he
      obtain ⟨rfl,rfl⟩ := edge_fidelity fit gp' he'
      simp only [atEdge] at ej ej'
      split at ej <;> split at ej' <;> simp_all <;> omega

theorem balances_clique {G : Graph} {k : Nat} {xs : List Object}
    (sub : xs.Sublist (candidates G k)) (h : Balances G k xs) :
    HasClique G k := by
  have ok : ∀ o ∈ xs, Good G k o := fun _ h => good_iff.mp (sub.subset h)
  classical
  let a : Nat → Nat := fun i => if hi : i<k then Classical.choose (moments h hi ok) else 0
  have data (i : Nat) (hi : i<k) :
      vsAt i xs = [a i] ∧ (a i)<G.n ∧ (esAt i xs).length=k-1 ∧
      ∀ b∈esAt i xs, b.2=a i := by
    unfold a; rw [dif_pos hi]; exact Classical.choose_spec (moments h hi ok)
  have fit (i : Nat) (p : Nat×Nat) (hp : p∈esAt i xs) : p.2=a i :=
    (data i (edge_good ok hp).1).2.2.2 p hp
  refine ⟨a,fun i hi => (data i hi).2.1,?_⟩
  intro i j ij hj
  let ys := (esAt i xs).map Prod.fst
  let other := (List.range k).erase i
  have nodup : ys.Nodup := neighbor_nodup ok (sub.nodup (nodup_unique _)) fit
  have ne : i≠j := by omega
  have hi : i<k := by omega
  have le : other.length≤ys.length := by
    have pp := List.perm_cons_erase (List.mem_range.mpr hi)
    have ln := pp.length_eq
    rw [List.length_range,List.length_cons] at ln
    change k=other.length+1 at ln
    simp only [ys,List.length_map,(data i hi).2.2.1]; omega
  have ss : ys ⊆ other := by
    intro p hp
    obtain ⟨⟨r,b⟩,hr,rfl⟩ := List.mem_map.mp hp
    have step := edge_good ok hr
    exact (List.Nodup.mem_erase_iff List.nodup_range).mpr ⟨Ne.symm step.2.2.1,List.mem_range.mpr step.2.1⟩
  have je : j∈ys := (perm_of_subset_length nodup ss le).mem_iff.mpr
    ((List.Nodup.mem_erase_iff List.nodup_range).mpr ⟨Ne.symm ne,List.mem_range.mpr hj⟩)
  obtain ⟨⟨p,b⟩,hp,rfl⟩ := List.mem_map.mp je
  obtain ⟨_,_,_,c,_,⟨he,lt,hA⟩|⟨he,lt,hA⟩⟩ := edge_good ok hp
  · obtain ⟨rfl,rfl⟩ := edge_fidelity fit lt he
    exact hA
  · exact False.elim (by omega)

end MSVC.Degree.Clique
