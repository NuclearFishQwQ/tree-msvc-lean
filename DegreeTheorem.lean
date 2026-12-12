import DegreeSize
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MSVC.Degree
open B

/-- A list of consecutive vertices of the spine, with no repeated vertices. -/
inductive SpinePath (e : List Edge) : Nat → L → Prop where
  | root (v : Nat) : SpinePath e v [v]
  | step {v w : Nat} {vs : L} : (v,w) ∈ e → v ∉ vs → SpinePath e w vs →
      SpinePath e v (v::vs)

theorem SpinePath.lift {es fs : List Edge} {i : Nat} {p : L} (s : SpinePath es i p)
    (sub : ∀ e ∈ es, e ∈ fs) : SpinePath fs i p := by
  induction s with
  | root => exact .root _
  | step he hv _ ih => exact .step (sub _ he) hv ih

theorem SpinePath.nodup {es : List Edge} {i : Nat} {p : L} (s : SpinePath es i p) :
    p.Nodup := by
  induction s with
  | root => simp
  | step _ h _ ih => exact List.nodup_cons.mpr ⟨h,ih⟩

def ShallowSpine (t : B) : Prop :=
  ∀ i, ∃ path, SpinePath (t.es i) i path ∧
    (∀ a ∈ path, a ∈ t.vs i) ∧
    ∀ a ∈ t.vs i, ∃ b ∈ path, ∃ k≤2, Walk (t.es i) b a k

theorem spine_single {t : B} (h : t.dep≤2) : ShallowSpine t := by
  intro i
  refine ⟨[i],.root _,?_,?_⟩
  · intro a ha
    simp at ha; subst a; exact t.fst _
  · intro a ha
    obtain ⟨k,le,w⟩ := (t.rooted i).near a ha
    exact ⟨i,by simp,k,by omega,w⟩

theorem spine_prepend {l r : B} (h : l.dep≤2) (R : ShallowSpine r) :
    ShallowSpine (.join l r) := by
  intro i
  let j := i+l.size
  obtain ⟨path,s,hp,near⟩ := R j
  have he : ∀ e ∈ r.es j, e ∈ (.join l r : B).es i := fun e he => by simp [es,j,he]
  have hl : ∀ e ∈ l.es i, e ∈ (.join l r : B).es i := fun e he => by simp [es,he]
  refine ⟨i::path,.step List.mem_cons_self (fun z => B.split l r i i (l.fst _) (hp i z)) (s.lift he),?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact (.join l r : B).fst _
    · exact List.mem_append.mpr (.inr (hp a h))
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨k,le,w⟩ := (l.rooted i).near a ha
      exact ⟨i,by simp,k,by omega,w.lift hl⟩
    · obtain ⟨b,hb,k,le,w⟩ := near a ha
      exact ⟨b,by simp [hb],k,le,w.lift he⟩

theorem chain_spine (d l : Nat) (xs : L) {r : B} (h : ShallowSpine r) :
    ShallowSpine (chainTree d l xs r) := by
  induction xs generalizing l with
  | nil => exact h
  | cons j js ih =>
    exact spine_prepend (dep_cluster _) (spine_prepend (dep_cluster _) (ih 1))

theorem assembly_spine (d : Nat) (b : Bool) (ps : List Piece) :
    ShallowSpine (assemble d b ps) := by
  induction ps generalizing b with
  | nil => apply spine_single; have := dep_star (hubLeaves d b true); exact Nat.le_trans this (by decide)
  | cons p ps ih =>
    apply spine_prepend (by have := dep_star (hubLeaves d b false); exact Nat.le_trans this (by decide))
    cases p with
    | item xs => exact chain_spine d 0 xs (ih false)
    | pad i => exact spine_prepend (Nat.le_trans (dep_star i) (by decide)) (ih false)

/-- The output is the explicit graph of the constructed tree, in the repository's
    graph representation. The budget is doubled as in GraphYes. -/
def output (I : Input) : L × List Edge × Int :=
  ((tree I).vs 0,(tree I).es 0,budget I)

theorem explicit_reduction (I : Input) :
    let (vs,es,K) := output I
    (Solvable I ↔ GraphYes vs es K) ∧
    Rooted vs es 0 (tree I).dep ∧
    es.Nodup ∧ es.length+1=vs.length ∧
    ShallowSpine (tree I) ∧
    (∀ v ∈ vs, incident es v≤2*I.d+7) ∧
    incident es 0=2*I.d+7 ∧
    vs.length≤factor I.d*unarySize I := by
  dsimp only [output]
  have hc := max_degree I
  have hh : hubDegree I.d=2*I.d+7 := by unfold hubDegree dimensionCap; omega
  rw [hh] at hc
  refine ⟨graph_equivalence I,(tree I).rooted 0,((tree I).simple 0).1,
    ((tree I).rooted 0).count,assembly_spine I.d true (pieces I),hc.1,hc.2,?_⟩
  rw [(tree I).interval,List.length_range']
  exact size_bound I

end MSVC.Degree

#print axioms MSVC.Degree.explicit_reduction
