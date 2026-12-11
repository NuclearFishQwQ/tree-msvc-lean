import Time
set_option autoImplicit false
namespace MSVC.Cost
open SAT
-- Independent route for the original exact cover by three-sets problem.
-- Universe = {0,...,3q-1}. Rows are sets; invalid inputs are excluded by Valid3.
abbrev Three := Nat × Table
def Valid3 (x : Three) :=
  ∀ r ∈ x.2, r.length = 3 ∧ r.Nodup ∧ ∀ i ∈ r, i < 3*x.1
def X3C (x : Three) :=
  ∃ rs : Table, rs.Sublist x.2 ∧ ∀ i, i < 3*x.1 → rs.flatten.count i = 1
def asRaw (x : Three) : Raw := ⟨x.2,List.range (3*x.1),x.1⟩
def triples (x : Three) := emit (asRaw x).inst

theorem triple_length (rs : Table) (h : ∀ r ∈ rs, r.length = 3) :
    rs.flatten.length = 3*rs.length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    rw [List.flatten_cons,List.length_append,ha,ih ht,List.length_cons,Nat.mul_succ];omega

theorem triple_embed (x : Three) (v : Valid3 x) :
    X3C x ↔ Selected x.2 (List.range (3*x.1)) x.1 := by
  constructor
  · rintro ⟨rs,s,h⟩
    have len := triple_length rs (fun r hr => (v r (s.subset hr)).1)
    obtain ⟨z,sub,e⟩ := take_once (t := rs.flatten) (r := List.range (3*x.1))
      List.nodup_range (fun i hi => List.count_pos_iff.mp (by rw [h i (List.mem_range.mp hi)];decide))
    have empty : z = [] := by
      cases z with
      | nil => rfl
      | cons i z =>
        obtain ⟨r,hr,hi⟩ := List.mem_flatten.mp (sub.subset List.mem_cons_self)
        have mem := (v _ (s.subset hr)).2.2 _ hi
        have eq := s_perm e (point i)
        rw [s_append,pt_mem,pt_mem,pt_mem,h i mem,count_one List.nodup_range (List.mem_range.mpr mem),
          List.count_cons] at eq
        simp at eq; omega
    subst z; rw [List.append_nil] at e
    have hl := e.length_eq; rw [List.length_range] at hl
    exact ⟨rs,s,by omega,s_perm e⟩
  · rintro ⟨rs,s,_,h⟩
    refine ⟨rs,s,?_⟩
    intro i hi; have e := h (point i)
    rw [pt_mem,pt_mem,count_one List.nodup_range (List.mem_range.mpr hi)] at e; omega

theorem triples_correct (x : Three) (h : Valid3 x) :
    X3C x ↔ GraphYes (triples x).1 (triples x).2.1 (triples x).2.2 := by
  exact (triple_embed x h).trans ((raw_iff (asRaw x)).trans (tree_iff (asRaw x).inst))

theorem triples_fast : Fast triples := by
  have x := Fast.same (A := Three)
  exact (raw_ready (r := asRaw) x.right (((Fast.lit 3).times x.left).range) x.left).output

-- Arbitrary deterministic polynomially many iterations on a bounded
-- register are allowed by the cost model. The cap and iteration count
-- are unary and are charged as part of the input.
theorem Fast.bounded_loop {A : Type} [Space A] {f : A → A} (h : Fast f) :
    Fast (fun x : (Nat × Nat) × A => (repeatBound f x.1.2 x.1.1 x.2).1) := by
  obtain ⟨c,p,rc,hp,hc⟩ := h
  have b := (hp.add .var).add (.const 1)
  refine ⟨_,_,.loop rc,((Poly.var.add (.const 1)).add (.mul .var b)).add .var,?_⟩
  rintro ⟨⟨n,k⟩,x⟩
  let N := n + k + wt x
  have sz : ∀ i, wt (repeatBound f k i x).1 ≤ N := by
    intro i
    induction i with
    | zero => change wt x ≤ N; unfold N; omega
    | succ i ih =>
      rw [repeatBound]; simp only; split
      · unfold N; omega
      · exact ih
  have run : ∀ i, loopCost f c k i x ≤ N+1+i*(p N+N+1) := by
    intro i; induction i with
    | zero => rw [loopCost]; unfold N; omega
    | succ i ih =>
      have e := hc (repeatBound f k i x).1; have m := hp.mono (sz i)
      have bk : k ≤ N := by unfold N; omega
      rw [loopCost,Nat.succ_mul]; omega
  have le := Nat.mul_le_mul_right (p N+N+1) (show n ≤ N by unfold N; omega)
  exact Nat.add_le_add (Nat.le_trans (run n) (Nat.add_le_add_left le _)) (sz n)

end MSVC.Cost
#print axioms MSVC.Cost.triples_correct
#print axioms MSVC.Cost.triples_fast
