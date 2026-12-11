import FiveMetric
import FiveTime

/- Public theorem: an executable exact solver on any input B whose vertices
   are within five edges of one another. Vertex labels are those of B.vs.
   No tree decomposition, centre, or optimality witness is part of the input. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.Five
open B

theorem run_spec (t : MSVC.B) (h : DiameterLE t 5) :
    (run t).ticks ≤ 45*t.size + 2 ∧
    ∀ K, hit (run t).out K ↔ GraphYes (t.vs 0) (t.es 0) K := by
  have h5 := span_le h
  cases t with
  | tip =>
    refine ⟨by decide,?_⟩
    intro K
    simp [run,hit,GraphYes,es,vs,graphScore]
  | join l r =>
    have g := centered 6 (l.join r) (by simp) h5 (by have := dep_le (l.join r); omega)
    have cost := center_cost 6 (l.join r)
    rw [run]; dsimp only
    rw [cost.1]
    generalize hz : center 6 (l.join r) = z at *
    have a := sizes_cost z.1
    have b := sizes_cost z.2
    rw [a.1,b.1]
    have ha := sizes_pos z.1
    have hb := sizes_pos z.2
    have w := solve_cost _ _ ha hb
    rw [w.1]
    constructor
    · have len : bound (sizes z.1) (sizes z.2) + 1 = (l.join r).size := by
        unfold bound
        have := sizes_sum z.1
        have := sizes_sum z.2
        have := g.size; omega
      have := g.size
      omega
    · intro K
      rw [solve5_iff ha hb,tree5,is_cluster g.left,is_cluster g.right]
      exact (g.eq K).symm

-- A concrete output value (ordinary, not doubled). The fallback branch is
-- unreachable under the diameter promise, by optimum below.
def minimum (t : MSVC.B) : Int :=
  match (run t).out with
  | none => 0
  | some w => w.val / 2

theorem optimum (t : MSVC.B) (h : DiameterLE t 5) :
    ∃ w order, (run t).out = some w ∧ order.Perm (t.vs 0) ∧
      w.val = 2 * graphScore order (t.es 0) ∧
      minimum t = graphScore order (t.es 0) ∧
      ∀ other : L, other.Perm (t.vs 0) → minimum t ≤ graphScore other (t.es 0) := by
  have iff := (run_spec t h).2
  have here : GraphYes (t.vs 0) (t.es 0) (2*graphScore (t.vs 0) (t.es 0)) :=
    ⟨_,.refl _,Int.le_refl _⟩
  obtain ⟨w,e,_⟩ := (iff _).mpr here
  have lb (z : L) (p : z.Perm (t.vs 0)) : w.val ≤ 2*graphScore z (t.es 0) := by
    have g := (iff (2*graphScore z (t.es 0))).mpr ⟨_,p,Int.le_refl _⟩
    simpa [hit,e] using g
  obtain ⟨z,p,le⟩ := (iff w.val).mp ⟨w,e,Int.le_refl _⟩
  have eq := Int.le_antisymm (lb z p) le
  have v : minimum t = graphScore z (t.es 0) := by simp only [minimum,e]; omega
  exact ⟨w,z,e,p,eq,v,fun a ha => by have := lb a ha; omega⟩

theorem diameter_five_linear (t : MSVC.B) (h : DiameterLE t 5) :
    (run t).ticks ≤ 45*(t.vs 0).length + 2 ∧
    ∃ order : L, order.Perm (t.vs 0) ∧ graphScore order (t.es 0) = minimum t ∧
      ∀ other : L, other.Perm (t.vs 0) → minimum t ≤ graphScore other (t.es 0) := by
  have len : (t.vs 0).length = t.size := by rw [interval,List.length_range']
  obtain ⟨_,o,_,p,_,e,g⟩ := optimum t h
  exact ⟨by rw [len]; exact (run_spec t h).1,o,p,e.symm,g⟩

end MSVC.Five

#print axioms MSVC.Five.diameter_iff
#print axioms MSVC.Five.witness
#print axioms MSVC.Five.run_spec
#print axioms MSVC.Five.optimum
#print axioms MSVC.Five.diameter_five_linear
