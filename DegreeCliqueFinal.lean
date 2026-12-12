import DegreeCliqueCorrect
set_option autoImplicit false
set_option maxHeartbeats 6500000
namespace MSVC.Degree.Clique

def chosen (a : Nat → Nat) : Object → Bool
  | .vertex i v => decide (v=a i)
  | .edge i j u v => decide (u=a i ∧ v=a j)

theorem subset_len {A : Type} [DecidableEq A] {xs ys : List A}
    (nd : xs.Nodup) (inset : xs ⊆ ys) : xs.length≤ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hm := inset (List.mem_cons_self (a:=a) (l:=xs))
    have p : ys.Perm (a::ys.erase a) := List.perm_cons_erase hm
    have len := p.length_eq
    have nd' := List.nodup_cons.mp nd
    have sub : xs ⊆ ys.erase a := by
      intro x hx
      have hx' : x∈a::ys.erase a := p.mem_iff.mp (inset (List.mem_cons_of_mem _ hx))
      exact (List.mem_cons.mp hx').resolve_left (fun eq => nd'.1 (eq ▸ hx))
    have pl := ih nd'.2 sub
    simp only [List.length_cons] at len ⊢
    omega

theorem nodup_of_mapped {A B : Type} {f : A → B} {xs : List A} (h : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons,List.nodup_cons] at h ⊢
    exact ⟨fun w => h.1 (List.mem_map.mpr ⟨a,w,rfl⟩),ih h.2⟩

theorem clique_balances {G : Graph} {k : Nat} (h : HasClique G k) :
    ∃ xs : List Object, xs.Sublist (candidates G k) ∧ Balances G k xs := by
  obtain ⟨a,ha,adj⟩ := h
  let xs := (candidates G k).filter (chosen a)
  have sub : xs.Sublist (candidates G k) := List.filter_sublist
  have ok : ∀ o ∈ xs, Good G k o := fun o ho => good_iff.mp (sub.subset ho)
  have sel : ∀ o ∈ xs, chosen a o = true := fun o ho => (List.mem_filter.mp ho).2
  have choose (o : Object) (e : Good G k o) (q : chosen a o = true) : o∈xs :=
    List.mem_filter.mpr ⟨good_iff.mpr e,q⟩
  have nd := sub.nodup (nodup_unique (raw G k))
  have fit (i : Nat) (p : Nat×Nat) (hp : p∈esAt i xs) : p.2=a i := by
    obtain ⟨o,ho,e⟩ := List.mem_filterMap.mp hp
    have hh := sel o ho
    cases o with
    | vertex _ _ => simp [atEdge] at e
    | edge i' j' u v =>
      have both : u=a i' ∧ v=a j' := by simpa [chosen] using hh
      obtain ⟨rfl,rfl⟩ := both
      by_cases e' : i=i'
      · subst i'; simp [atEdge] at e; rw [← e]
      · by_cases e'' : i=j'
        · subst j'; simp [atEdge,e'] at e; rw [← e]
        · simp [atEdge,e',e''] at e
  refine ⟨xs,sub,fun i hi j hj => ?_⟩
  have vas : vsAt i xs = [a i] := by
    have hmem : a i ∈ vsAt i xs := List.mem_filterMap.mpr
      ⟨.vertex i (a i),choose _ ⟨hi,ha i hi⟩ (by simp [chosen]),by simp [atVertex]⟩
    have vn : (vsAt i xs).Nodup := by
      apply filterMap_nodup nd
      intro v hv w hw b ev ew
      have vp (o : Object) (e : atVertex i o=some b) : o=.vertex i b := by
        cases o with
        | edge _ _ _ _ => simp [atVertex] at e
        | vertex p c =>
          by_cases e' : p=i
          · simpa [atVertex,e'] using e
          · simp [atVertex,e'] at e
      exact (vp v ev).trans (vp w ew).symm
    have ss : vsAt i xs ⊆ [a i] := by
      intro b hb
      have mem := (vertex_good ok hb).2.2
      simpa [chosen] using sel _ mem
    have le : (vsAt i xs).length≤1 := by simpa using subset_len vn ss
    have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)
    obtain ⟨c,e⟩ := List.length_eq_one_iff.mp (show (vsAt i xs).length=1 by omega)
    have hh := ss hmem
    rw [e] at hmem
    simpa using congrArg (fun x : Nat => [x]) (show c=a i by simpa [eq_comm] using hmem) ▸ e
  let rest := (List.range k).erase i
  let canon := rest.map (fun j => (j,a i))
  have eperm : (esAt i xs).Perm canon := by
    have n := nodup_of_mapped (neighbor_nodup ok nd fit (i:=i))
    have rn : canon.Nodup := by
      unfold canon rest
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ (List.nodup_range.erase i)
      intro x y e eq
      exact e (congrArg Prod.fst eq)
    have fwd : esAt i xs ⊆ canon := by
      intro p hp
      obtain ⟨r,b⟩ := p
      have e := fit i (r,b) hp
      change b=a i at e; subst b
      have ep := edge_good ok hp
      exact List.mem_map.mpr ⟨r,(List.Nodup.mem_erase_iff List.nodup_range).mpr
        ⟨Ne.symm ep.2.2.1,List.mem_range.mpr ep.2.1⟩,rfl⟩
    have back : canon ⊆ esAt i xs := by
      intro p hp
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      obtain ⟨ne,rl⟩ := (List.Nodup.mem_erase_iff List.nodup_range).mp hr
      have hk := List.mem_range.mp rl
      by_cases lt : i<r
      · have he := choose (.edge i r (a i) (a r)) ⟨lt,hk,ha i hi,ha r hk,adj i r lt hk⟩ (by simp [chosen])
        exact List.mem_filterMap.mpr ⟨_,he,by simp [atEdge]⟩
      · have le : r<i := by omega
        have he := choose (.edge r i (a r) (a i)) ⟨le,hi,ha r hk,ha i hi,adj r i le hi⟩ (by simp [chosen])
        exact List.mem_filterMap.mpr ⟨_,he,by simp [atEdge,Ne.symm ne]⟩
    exact perm_of_subset_length n fwd (subset_len rn back)
  have len : rest.length=k-1 := by
    have p := (List.perm_cons_erase (List.mem_range.mpr hi)).length_eq
    rw [List.length_range,List.length_cons] at p
    change k=rest.length+1 at p
    omega
  have ac := ha i hi
  have sq := Nat.mul_le_mul (Nat.le_of_lt ac) (Nat.le_of_lt ac)
  rw [feature_sum,vas,s_cons,s_nil,Int.add_zero,s_perm eperm, s_map']
  change _ + S rest (fun _ => (ec (a i) j:Int)) = _
  rw [s_const,len]
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
  · simp [vc,ec,tc]
  · simp [vc,ec,tc]
  · simp only [vc,ec,tc,Int.natCast_mul]
    rw [show ((G.n-a i:Nat):Int)=(G.n:Int)-a i by omega,Int.mul_sub]
    omega
  · simp only [vc,ec,tc,Int.natCast_mul]
    rw [show ((G.n*G.n-a i*a i:Nat):Int)=(G.n:Int)*G.n-(a i:Int)*a i by
      rw [← Int.natCast_mul,← Int.natCast_mul]; omega,Int.mul_sub]
    omega

theorem clique_to_vectors (G : Graph) (k : Nat) :
    HasClique G k ↔ Solvable (vectors G k) := by
  rw [vector_balances]
  exact ⟨clique_balances,fun ⟨_,s,h⟩ => balances_clique s h⟩

theorem clique_to_tree (G : Graph) (k : Nat) :
    let I := vectors G k
    let (vs,es,K) := output I
    (HasClique G k ↔ GraphYes vs es K) ∧
    B.Rooted vs es 0 (tree I).dep ∧
    ShallowSpine (tree I) ∧
    (∀ v ∈ vs, incident es v≤8*k+7) ∧ incident es 0=8*k+7 ∧
    vs.length≤factor (4*k)*unarySize I := by
  let I := vectors G k
  have e := explicit_reduction I
  dsimp only [output] at e ⊢
  obtain ⟨p,q,_,_,s,m,r,t⟩ := e
  refine ⟨(clique_to_vectors G k).trans p,q,s,?_ ,?_ ,t⟩
  · intro v hv
    have le := m v hv
    have h : 2*I.d+7=8*k+7 := by change 2*(4*k)+7=_; omega
    rw [h] at le; exact le
  · have h : 2*I.d+7=8*k+7 := by change 2*(4*k)+7=_; omega
    exact r.trans h

end MSVC.Degree.Clique
#print axioms MSVC.Degree.Clique.clique_to_tree
