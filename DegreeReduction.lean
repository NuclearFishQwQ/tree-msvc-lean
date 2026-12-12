import DegreeConstruction
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace MSVC.Degree
open B

def baseMass (d : Nat) (xs : List L) (f : Vec) :=
  S xs (fun a => mass (phase d 0 a false) f)
def gainMass (d : Nat) (xs : List L) (f : Vec) :=
  S xs (fun a => S a (pairDelta d f))
def want (I : Input) (f : Vec) :=
  baseMass I.d I.items f + S I.target (pairDelta I.d f)
def virtual (I : Input) : Vec := fun i => want I (point i)
def width (I : Input) := MSVC.slope (dimensionCap I.d) (virtual I)
def padding (I : Input) := MSVC.pad (virtual I) (width I) (dimensionCap I.d)
def pieces (I : Input) := I.items.map Piece.item ++ (padding I).map Piece.pad
def tree (I : Input) := assemble I.d true (pieces I)
def lineA (I : Input) : Int :=
  (pieces I).length+1+(width I : Int)*((dimensionCap I.d : Int)+1)
def budget (I : Input) : Int :=
  cost2 (dimensionCap I.d) (line (lineA I) (width I)) +
  T (hubDegree I.d-dimensionCap I.d)
    (fun _ => ((pieces I).length+1 : Int)*((pieces I).length+1)+((pieces I).length+1))

theorem pieces_ok (I : Input) : ∀ p ∈ pieces I, Piece.ok I.d p := by
  intro p h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact I.item_ok a ha
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact pad_bounded _ _ _ _ ha

theorem side_data {d : Nat} {xs : List L} {pad ds : L}
    (t : Profile d (xs.map Piece.item ++ pad.map Piece.pad) ds)
    (ok : ∀ a ∈ xs, a ≠ [] ∧ Tags d a) (bp : Bounded (dimensionCap d) pad) :
    Bounded (dimensionCap d) ds ∧
    mass ds one = baseMass d xs one + mass pad one ∧
    mass ds idx ≤ baseMass d xs idx + mass pad idx ∧
    (mass ds idx = baseMass d xs idx + mass pad idx →
      ∃ pick : List L, pick.Sublist xs ∧
        ∀ f, mass ds f = baseMass d xs f + gainMass d pick f + mass pad f) := by
  unfold baseMass gainMass
  induction xs generalizing ds with
  | nil =>
    simp only [List.map_nil,List.nil_append] at t
    have e : ds=pad := by
      induction pad generalizing ds with
      | nil => cases t; rfl
      | cons p ps ih =>
        rw [List.map_cons] at t
        cases t with
        | pad w =>
          rw [ih (fun i h => bp i (List.mem_cons_of_mem _ h)) w]
    subst ds
    exact ⟨bp,by simp [baseMass],by simp [baseMass],fun _ =>
      ⟨[],.slnil,by simp [baseMass,gainMass]⟩⟩
  | cons a xs ih =>
    simp only [List.map_cons,List.cons_append] at t
    cases t with
    | @item _ _ ls loc tr pf =>
      have ha := (ok a List.mem_cons_self).2
      obtain ⟨b1,area1,upper1,eq1⟩ := trace_data tr ha (by decide) (by decide) (Nat.zero_le _)
      have ref := phase_trace ha (l:=0) (by decide) false
      simp only [Bool.false_eq_true,if_false,Nat.zero_mul] at ref
      obtain ⟨_,area2,_,_⟩ := trace_data ref ha (by decide) (by decide) (Nat.zero_le _)
      have ir := phase_zero_loss ha (l:=0) (by decide) false
      simp only [Bool.false_eq_true,if_false,Nat.zero_mul,Int.natCast_zero,Int.zero_mul,Int.add_zero] at ir
      obtain ⟨b2,area3,upper2,eq2⟩ := ih pf (fun a h => ok a (List.mem_cons_of_mem _ h))
      refine ⟨?_,?_,?_,?_⟩
      · intro i hi
        exact (List.mem_append.mp hi).elim (b1 i) (b2 i)
      · simp only [mass_append,baseMass,s_cons]; omega
      · simp only [mass_append,baseMass,s_cons]
        clear eq1 eq2
        omega
      · intro eq
        simp only [mass_append,baseMass,s_cons] at eq
        obtain ⟨on,_,hOn⟩ := eq1 (by clear eq1 eq2; omega)
        obtain ⟨pick,hp,hpE⟩ := eq2 (by clear eq1 eq2; omega)
        cases on with
        | false =>
          refine ⟨pick,.cons a hp,fun f => ?_⟩
          simp only [mass_append,baseMass,s_cons,hOn f,hpE f]; omega
        | true =>
          refine ⟨a::pick,.cons₂ a hp,fun f => ?_⟩
          have dif := phase_diff ha (l:=0) (by decide) f
          simp only [Nat.zero_mul,Int.natCast_zero,Int.zero_mul,Int.sub_zero] at dif
          simp only [mass_append,baseMass,gainMass,s_cons,hOn f,hpE f] at *
          omega

theorem side_realize {d : Nat} {xs pick : List L} (hp : pick.Sublist xs) (pad : L)
    (ok : ∀ a ∈ xs, a ≠ [] ∧ Tags d a) :
    ∃ ds, Profile d (xs.map Piece.item ++ pad.map Piece.pad) ds ∧
      ∀ f, mass ds f = baseMass d xs f + gainMass d pick f + mass pad f := by
  induction hp with
  | slnil =>
    have p : Profile d (pad.map Piece.pad) pad := by
      induction pad with
      | nil => exact .nil
      | cons i ps ih => exact .pad ih
    exact ⟨pad,p,by simp [baseMass,gainMass]⟩
  | cons a hp ih =>
    obtain ⟨ds,h,eq⟩ := ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    have aok := (ok _ List.mem_cons_self).2
    have tr := phase_trace aok (l:=0) (by decide) false
    simp only [Bool.false_eq_true,if_false,Nat.zero_mul] at tr
    refine ⟨_,.item tr h,fun f => ?_⟩
    rw [mass_append,eq f]; simp only [baseMass,s_cons]; omega
  | cons₂ a hp ih =>
    obtain ⟨ds,h,eq⟩ := ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    have aok := (ok _ List.mem_cons_self).2
    have tr := phase_trace aok (l:=0) (by decide) true
    simp only [Bool.true_eq,if_true] at tr
    refine ⟨_,.item tr h,fun f => ?_⟩
    have dif := phase_diff aok (l:=0) (by decide) f
    simp only [Nat.zero_mul,Int.natCast_zero,Int.zero_mul,Int.sub_zero] at dif
    rw [mass_append,eq f]
    simp only [baseMass,gainMass,s_cons]; omega

theorem want_dual (I : Input) : Dual (dimensionCap I.d) (want I) := by
  apply dual_add
  · apply dual_sum; intro a ha
    have ht := (I.item_ok _ ha).2
    have tr := phase_trace ht (l:=0) (by decide) false
    simp only [Bool.false_eq_true,if_false,Nat.zero_mul] at tr
    exact mass_dual (trace_data tr ht (by decide) (by decide) (Nat.zero_le _)).1
  · apply dual_sum
    exact fun j hj => delta_dual (I.target_ok j hj)

theorem want_top (I : Input) : virtual I (dimensionCap I.d+1) = 0 := by
  have tp : ∀ j, 1 ≤ j → j ≤ dimensionCap I.d → point (dimensionCap I.d+1) j=0 :=
    fun j _ h => by simp [point,show dimensionCap I.d+1≠j by omega]
  have z := t_congr (n:=dimensionCap I.d) (fun i hi h => by dsimp; rw [tp _ hi h,Int.mul_zero])
    (f:=fun i => want I (point i)*point (dimensionCap I.d+1) i)
    (g:=fun _ => (0:Int)*1)
  rw [want_dual, t_scale] at z
  simpa [virtual] using z

theorem want_special (I : Input) :
    want I one = baseMass I.d I.items one ∧ want I idx = baseMass I.d I.items idx := by
  constructor
  · have e := s_congr (xs:=I.target) (f:=pairDelta I.d one) (g:=fun _ => 0)
      (fun _ _ => delta_one)
    simp [want,e,s_const]
  · have e := s_congr (xs:=I.target) (f:=pairDelta I.d idx) (g:=fun _ => 0)
      (fun j h => delta_idx (I.target_ok j h).2)
    simp [want,e,s_const]

theorem layers_line (I : Input) {i : Nat} (lo : 1≤i) (hi : i≤dimensionCap I.d) :
    line (lineA I) (width I) i =
      (pieces I).length+1+layers (padding I) i+virtual I i := by
  have h := pad_eq (dimensionCap I.d) (width I) (virtual I)
    (slope_ok (dimensionCap I.d) (virtual I)).2 i lo hi
  rw [want_top,Int.add_zero,Int.mul_sub] at h
  unfold line lineA padding
  omega

theorem profile_cost (I : Input) {ds z : L}
    (P : Profile I.d (pieces I) ds)
    (eq : ∀ f, mass z f = hubMass I.d (pieces I) f + mass ds f) :
    Feasible z (budget I) ↔
      ∀ f, mass ds f = mass (padding I) f + want I f := by
  obtain ⟨bound,area,upper,_⟩ := side_data P I.item_ok (pad_bounded _ _ _)
  have hz : Bounded (hubDegree I.d) z := by
    intro v hv
    by_cases he : v ≤ hubDegree I.d
    · exact he
    exfalso
    have low := s_le (xs:=z) (f:=fun d => if d=v then (1:Int) else 0)
      (g:=fun d => T d (point (hubDegree I.d+1))) (by
        intro d hd; dsimp; rw [t_point]
        split <;> split <;> omega)
    have nn : 0 < S z (fun d => if d=v then (1:Int) else 0) := by
      let ys := z.erase v
      have e : z.Perm (v::ys) := List.perm_cons_erase hv
      rw [s_perm e,s_cons,if_pos rfl]
      have := s_le (xs:=ys) (f:=fun _ => (0:Int))
        (g:=fun d => if d=v then 1 else 0) (by intro _ _; dsimp; split <;> decide)
      change (S ys (fun _ => 0)) ≤ _ at this
      simp [s_const] at this
      omega
    have top := eq (point (hubDegree I.d+1))
    have zb := layers_above ds bound (i:=hubDegree I.d+1) (by unfold hubDegree; omega)
    change mass ds (point (hubDegree I.d+1))=0 at zb
    rw [zb,hubMass,t_point,if_neg (by omega),Int.mul_zero,Int.add_zero] at top
    change S z (fun d => T d (point (hubDegree I.d+1)))=0 at top
    omega
  rw [Feasible,best_permutation z hz]
  let dev : Vec → Int := fun f => mass ds f - (mass (padding I) f + want I f)
  let zeta : Vec := fun i => dev (point i)
  have du : Dual (dimensionCap I.d) dev :=
    dual_sub (mass_dual bound) (dual_add (mass_dual (pad_bounded _ _ _)) (want_dual I))
  have za : T (dimensionCap I.d) (fun i => zeta i*1) = 0 := by
    have h := du one
    unfold dev at h
    rw [area,(want_special I).1] at h
    change _ = _
    simpa [zeta,one,Int.add_comm] using h
  have zn : T (dimensionCap I.d) (fun i => zeta i*idx i) ≤ 0 := by
    rw [du idx]
    have h := (want_special I).2
    unfold dev
    omega
  have low : ∀ i, 1 ≤ i → i ≤ dimensionCap I.d →
      layers z i = line (lineA I) (width I) i + zeta i := by
    intro i lo hi
    change mass z (point i) = _
    rw [eq,hubMass,t_point,if_pos ⟨lo,by unfold hubDegree; omega⟩,Int.mul_one,layers_line I lo hi]
    unfold zeta dev virtual
    change _ = (pieces I).length+1+mass (padding I) (point i)+_+_
    simp only [Int.natCast_add,Int.natCast_one] at *
    omega
  have top : ∀ j, 1 ≤ j → j ≤ hubDegree I.d-dimensionCap I.d →
      layers z (dimensionCap I.d+j) = (pieces I).length+1 := by
    intro j lo hi
    have zh := layers_above ds bound (i:=dimensionCap I.d+j) (by omega)
    change mass ds (point (dimensionCap I.d+j))=0 at zh
    change mass z (point (dimensionCap I.d+j)) = _
    rw [eq,zh,hubMass,t_point,if_pos ⟨by omega,by unfold hubDegree at *; omega⟩]
    simp
  have cut : cost2 (hubDegree I.d) (layers z) =
      cost2 (dimensionCap I.d) (fun i => line (lineA I) (width I) i+zeta i) +
      T (hubDegree I.d-dimensionCap I.d)
        (fun _ => ((pieces I).length+1 : Int)*((pieces I).length+1)+((pieces I).length+1)) := by
    unfold cost2
    conv => lhs; rw [show hubDegree I.d = dimensionCap I.d+(hubDegree I.d-dimensionCap I.d)
      by unfold hubDegree; omega,t_split]
    congr 1
    · apply t_congr; intro i lo hi; rw [low i lo hi]
    · apply t_congr; intro i lo hi; rw [top i lo hi]
  rw [cut,budget]
  constructor
  · intro h
    have hc : cost2 (dimensionCap I.d) (fun i => line (lineA I) (width I) i+zeta i)
        ≤ cost2 (dimensionCap I.d) (line (lineA I) (width I)) := by omega
    have pos : (0 : Int) < (width I:Int) := by
      have h := (slope_ok (dimensionCap I.d) (virtual I)).1
      unfold width; omega
    have tight := affine_tight za zn pos hc
    intro f
    have e : T (dimensionCap I.d) (fun i => dev (point i)*f i)=0 := by
      have e := t_congr (n:=dimensionCap I.d) (fun i lo hi => by dsimp; rw [tight.2 i lo hi,Int.zero_mul])
        (f:=fun i => zeta i*f i) (g:=fun _ => (0:Int)*1)
      rw [t_scale,Int.zero_mul] at e
      exact e
    rw [du f] at e
    unfold dev at e
    omega
  · intro h
    have e : ∀ i, zeta i=0 := fun i => by unfold zeta dev; rw [h]; omega
    simp [e]

theorem graph_equivalence (I : Input) :
    Solvable I ↔ GraphYes ((tree I).vs 0) ((tree I).es 0) (budget I) := by
  change Solvable I ↔ Five.yes (assemble I.d true (pieces I)) (budget I)
  rw [safe_yes (assembly_safe _ _ _ (pieces_ok I))]
  constructor
  · rintro ⟨pick,hp,hg⟩
    obtain ⟨ds,p,e⟩ := side_realize hp (padding I) I.item_ok
    obtain ⟨a,z,ha,hz⟩ := assembly_in p (pieces_ok I) true
    simp only [Bool.true_eq,if_true,Nat.add_zero] at hz
    refine ⟨a,z,ha,(profile_cost I p hz).mpr (fun f => ?_)⟩
    have eq := hg (pairDelta I.d f)
    simp only [e,want,gainMass]
    unfold gainMass at eq
    omega
  · rintro ⟨a,z,ha,hz⟩
    obtain ⟨ds,p,eq⟩ := assembly_out (pieces_ok I) ha
    simp only [Bool.true_eq,if_true,Nat.add_zero] at eq
    have v := (profile_cost I p eq).mp hz
    obtain ⟨_,_,_,choose⟩ := side_data p I.item_ok (pad_bounded _ _ _)
    obtain ⟨pick,hp,he⟩ := choose (by rw [v,(want_special I).2,Int.add_comm])
    refine ⟨pick,hp,fun g => ?_⟩
    let f := test I.d g
    have cancel := v f
    rw [he f,want] at cancel
    have take : gainMass I.d pick f = S pick (fun a => S a g) := by
      apply s_congr; intro a ha
      apply s_congr; intro j hj
      exact delta_test ((I.item_ok a (hp.subset ha)).2 j hj) g
    have target : S I.target (pairDelta I.d f) = S I.target g :=
      s_congr (fun j hj => delta_test (I.target_ok j hj) g)
    rw [take,target] at cancel
    omega

end MSVC.Degree
