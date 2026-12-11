import DiameterFive

/- Reconstruction for the centred representation. Private leaves have
   degree zero. The child at the top of a branch of size t has degree t-1
   if its centre wins that edge and t otherwise. The order of the cells
   here agrees with the concrete numbering of B.vs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace MSVC.Five
open B
variable {A B : L} {p q n : Nat} {w : Pick}

def kids (p : Nat) : L → L
  | [] => []
  | t::ts => kids p ts ++ (if t ≤ p then t-1 else t)::Z (t-1)

def degreesAt (A B : L) (p q : Nat) := (p::kids p A) ++ (q::kids q B)

theorem star_directed (n : Nat) : Orient (star n) n (Z n) := by
  induction n with
  | zero => exact .tip
  | succ n ih =>
    have e := Orient.edge 1 (by decide) ih Orient.tip
    have h : Z (n+1) = Z n ++ [0] := repadd n 1
    rw [star,h]; exact e

theorem kids_directed (ha : Pos A) (p : Nat) : Orient (cluster A) (cnt A p) (kids p A) := by
  induction A with
  | nil => exact .tip
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp ha
    have h := ih hs
    rw [cluster,kids]
    unfold cnt at *
    simp only [List.countP_cons,decide_eq_true_eq]
    split
    · exact .edge 1 (by decide) h (star_directed _)
    · have o := Orient.edge 0 (by decide) h (star_directed (t-1))
      rw [show t-1+(1-0)=t by omega] at o
      exact o

theorem kids_shape (A : L) (p : Nat) :
    ∃ u v : L, (u++v).Perm A ∧ Regular u v p ∧ (kids p A).Perm (shape u v A) := by
  induction A with
  | nil => exact ⟨[],[],.refl _,by simp [Regular],.refl _⟩
  | cons t ts ih =>
    obtain ⟨u,v,l,⟨lo,hi⟩,hp⟩ := ih
    rw [kids]
    split
    · rename_i e
      exact ⟨t::u,v,l.cons t,⟨List.forall_mem_cons.mpr ⟨e,lo⟩,hi⟩,
        (hp.append_right _).trans (group u v ts t (t-1))⟩
    · rename_i e
      refine ⟨u,t::v,List.perm_middle.trans (l.cons t),
        ⟨lo,List.forall_mem_cons.mpr ⟨by omega,hi⟩⟩,?_⟩
      exact (hp.append_right _).trans ((group u v ts t t).trans
        ((moveFront (down u) v t).append_right _).symm)

theorem directed (ha : Pos A) (hb : Pos B) (h : Witness A B w) :
    ∃ us, Heads ((tree5 A B).es 0) us ∧
      indegrees ((tree5 A B).vs 0) us = degreesAt A B w.p w.q := by
  have l := kids_directed ha w.p
  have r := kids_directed hb w.q
  rcases h with h|h
  · have e := encode (Orient.edge 0 (by decide) l r) 0
    obtain ⟨us,hs,eq⟩ := e
    have a := h.2.2.1
    have b := h.2.2.2.1
    unfold fixedAt at a b
    exact ⟨us,hs,by unfold tree5; rw [eq,← a,show cnt B w.q + (1-0) = w.q from b.symm]; rfl⟩
  · obtain ⟨us,hs,eq⟩ := encode (Orient.edge 1 (by decide) l r) 0
    have a : w.p = cnt A w.p + 1 := h.2.2.2.1
    have b : w.q = cnt B w.q + 0 := h.2.2.1
    exact ⟨us,hs,by unfold tree5; rw [eq,← a,show cnt B w.q + (1-1) = w.q from b.symm]; rfl⟩

theorem result_cost (h : Result A B n w) :
    cost2 n (layers (degreesAt A B w.p w.q)) = w.val := by
  obtain ⟨u,v,l,s,pu⟩ := kids_shape A w.p
  obtain ⟨x,y,r,t,px⟩ := kids_shape B w.q
  obtain ⟨lt,le,f,g,e⟩ := h
  unfold fixedAt at f g
  rw [count_fixed l s,Nat.add_zero] at f
  rw [count_fixed r t] at g
  have hp : (degreesAt A B w.p w.q).Perm (side A u v 0 ++ side B x y 1) := by
    unfold degreesAt side
    rw [f] at pu; rw [g] at px; rw [f,g]
    exact (pu.cons _).append (px.cons _)
  have el : layers (degreesAt A B w.p w.q) = layers (side A u v 0 ++ side B x y 1) :=
    funext (fun _ => s_perm hp _)
  rw [el,e,f,g]
  rw [f] at s lt; rw [g] at t lt le
  exact price_eq l r s t lt le

theorem witness_cost (h : Witness A B w) :
    cost2 (bound A B) (layers (degreesAt A B w.p w.q)) = w.val := by
  rcases h with h|h
  · exact result_cost h
  · have eq : layers (degreesAt A B w.p w.q) = layers (degreesAt B A w.q w.p) :=
      funext (fun _ => s_perm List.perm_append_comm _)
    rw [eq]; exact result_cost h


theorem clusterSize (ha : Pos A) : (cluster A).size = A.sum + 1 := by
  have stars (n : Nat) : (star n).size = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [star,size,ih,size]
  induction A with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp ha
    rw [cluster,size,stars,ih hs,List.sum_cons]; omega

def Sorted (ds : L) := ds.Pairwise (fun a b => b ≤ a)

-- The descending-degree specification always admits an order.
theorem sortable (vs us : L) :
    ∃ order : L, order.Perm vs ∧ Sorted (indegrees order us) := by
  let ds := indegrees vs us
  let cmp := fun a b : Nat => decide (b ≤ a)
  obtain ⟨order,hp,he⟩ := lift_perm (vs:=vs) (f:=fun x => us.count x)
    (List.mergeSort_perm ds cmp)
  refine ⟨order,hp,?_⟩
  change indegrees order us = ds.mergeSort cmp at he
  rw [he]
  have h := List.sorted_mergeSort (le:=cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) ds
  simpa [Sorted,cmp] using h

-- Every tie-breaking among equal degrees is allowed.
theorem sorted_reconstruction (ha : Pos A) (hb : Pos B)
    (sol : solve5 A B = some w) :
    ∃ us, Heads ((tree5 A B).es 0) us ∧
      indegrees ((tree5 A B).vs 0) us = degreesAt A B w.p w.q ∧
      ∀ order : L, order.Perm ((tree5 A B).vs 0) → Sorted (indegrees order us) →
        2*graphScore order ((tree5 A B).es 0) = w.val := by
  have h := witness ha hb sol
  obtain ⟨us,hh,e⟩ := directed ha hb h
  refine ⟨us,hh,e,?_⟩
  intro order perm sorted
  have len : us.length = bound A B := by
    have heads_len {es : List Edge} {xs : L} (o : Heads es xs) : xs.length = es.length := by
      induction o with
      | nil => rfl
      | step _ _ ih => simp [ih]
    have m := ((tree5 A B).rooted 0).count
    rw [interval,List.length_range',tree5,size,clusterSize ha,clusterSize hb] at m
    rw [heads_len hh,tree5]; unfold bound; omega
  have b : Bounded (bound A B) (indegrees order us) := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hi
    rw [← len]; exact List.count_le_length
  have eq : layers (indegrees order us) = layers (degreesAt A B w.p w.q) := by
    rw [← e]; exact funext (fun _ => s_perm (perm.map _) _)
  have val := (rank_bound _ b).2 sorted
  have valid := valid_perm ((tree5 A B).valid 0) perm
  obtain ⟨le,mem⟩ := heads_bound hh valid
  have pay_eq := weighted_heads order us valid.1 mem
  rw [weighted_formula] at pay_eq
  simp at pay_eq
  rw [eq,witness_cost h,pay_eq] at val
  have low := (solve5_iff (K:=2*graphScore order ((tree5 A B).es 0)) ha hb).mpr
    ⟨order,perm,Int.le_refl _⟩
  simp [hit,sol] at low
  omega

end MSVC.Five
#print axioms MSVC.Five.sortable
#print axioms MSVC.Five.sorted_reconstruction
