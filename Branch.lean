import Proof
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace MSVC

-- 根树语法。join 保留左根，并用一条边连到右根。
inductive B where
  | tip
  | join (l r : B)
deriving Repr
namespace B
def size : B → Nat
  | tip => 1
  | join l r => l.size + r.size
def dep : B → Nat
  | tip => 0
  | join l r => max l.dep (r.dep+1)
def vs : B → Nat → List Nat
  | tip, i => [i]
  | join l r, i => l.vs i ++ r.vs (i+l.size)
def es : B → Nat → List Edge
  | tip, _ => []
  | join l r, i => (i,i+l.size) :: (l.es i ++ r.es (i+l.size))

theorem pos (t : B) : 0 < t.size := by induction t <;> simp [size] <;> omega
theorem mem (t : B) (i x : Nat) : x ∈ t.vs i ↔ i ≤ x ∧ x < i+t.size := by
  induction t generalizing i with
  | tip => simp [vs,size]; omega
  | join l r a b => rw [vs, List.mem_append, a, b, size]; omega
theorem fst (t : B) (i : Nat) : i ∈ t.vs i := by rw [mem]; have := t.pos; omega
theorem split (l r : B) (i : Nat) : ∀ x ∈ l.vs i, x ∉ r.vs (i+l.size) := by
  intro x hx; rw [mem] at *; omega
theorem interval (t : B) (i : Nat) : t.vs i = List.range' i t.size := by
  induction t generalizing i with
  | tip => rfl
  | join l r a b => rw [vs, a, b, List.range'_append_1, size]
theorem valid (t : B) (i : Nat) : Valid (t.vs i) (t.es i) := by
  induction t generalizing i with
  | tip => simp [Valid, vs, es]
  | join l r a b =>
    obtain ⟨al,bl⟩ := a i
    obtain ⟨ar,br⟩ := b (i+l.size)
    rw [vs,es]
    constructor
    · exact List.pairwise_append.mpr ⟨al,ar,fun x h y g e => split l r i x h (e ▸ g)⟩
    · intro e he
      rcases List.mem_cons.mp he with h|h
      · subst e; simp [l.fst i,r.fst (i+l.size)]
      · rcases List.mem_append.mp h with h|h
        · have := bl e h; simp only [List.mem_append]; exact ⟨.inl this.1, .inl this.2⟩
        · have := br e h; simp only [List.mem_append]; exact ⟨.inr this.1, .inr this.2⟩

-- A tip is a singleton. A join is the disjoint union of two trees plus
-- one bridge between their roots. This is an inductive definition of a tree.
inductive Rooted : List Nat → List Edge → Nat → Nat → Prop where
  | leaf (v) : Rooted [v] [] v 0
  | bridge {v w e f i j a b} : Rooted v e i a → Rooted w f j b →
      (∀ x ∈ v, x ∉ w) → Rooted (v++w) ((i,j)::(e++f)) i (max a (b+1))
theorem rooted (t : B) (i : Nat) : Rooted (t.vs i) (t.es i) i t.dep := by
  induction t generalizing i with
  | tip => exact .leaf _
  | join l r a b => exact .bridge (a i) (b _) (split l r i)

-- b counts the unit gained by the left root; 1-b goes to the right.
inductive Orient : B → Nat → List Nat → Prop where
  | tip : Orient .tip 0 []
  | edge {l r a b xs ys} (k : Nat) : k ≤ 1 → Orient l a xs → Orient r b ys →
      Orient (.join l r) (a+k) (xs ++ (b+(1-k))::ys)


variable {l r t : B} {a b i : Nat} {xs ys u v : List Nat}

theorem heads_app {e f : List Edge} (h : Heads e u) (g : Heads f v) :
    Heads (e++f) (u++v) := by
  induction h with
  | nil => exact g
  | step he _ ih => exact .step he ih

theorem heads_cut {e f : List Edge} (h : Heads (e++f) u) :
    ∃ us vs, u = us++vs ∧ Heads e us ∧ Heads f vs := by
  induction e generalizing u with
  | nil => exact ⟨[],u,rfl,.nil,h⟩
  | cons x e ih =>
    rw [List.cons_append] at h
    cases h with
    | @step _ _ y w he hw =>
      obtain ⟨s,z,eq,h1,h2⟩ := ih hw
      exact ⟨y::s,z,by rw [eq];rfl,.step he h1,h2⟩

theorem cons_vs (t : B) (i : Nat) : ∃ vs, t.vs i = i::vs := by
  induction t with
  | tip => exact ⟨[],rfl⟩
  | join l r a _ => obtain ⟨w,h⟩ := a; rw [vs,h]; exact ⟨_,rfl⟩

theorem inj (t : B) (i z : Nat) (hu : indegrees (t.vs i) u = a::xs)
    (e : ∀ x ∈ t.vs i, v.count x = u.count x + (if z = x then 1 else 0))
    (hz : z = i ∨ z ∉ t.vs i) :
    indegrees (t.vs i) v = (a + (if z = i then 1 else 0))::xs := by
  have nd := (t.valid i).1
  obtain ⟨w,eq⟩ := t.cons_vs i
  rw [eq] at nd hu e hz ⊢
  simp only [indegrees,List.map_cons,List.cons.injEq] at hu ⊢
  constructor
  · rw [e i (by simp), hu.1]
  · rw [← hu.2]; apply List.map_congr_left; intro x hx
    have ne : z ≠ x := by
      intro h; subst x
      rcases hz with h|h
      · subst z; exact (List.nodup_cons.mp nd).1 hx
      · exact h (by simp [hx])
    rw [e x (by simp [hx]),if_neg ne,Nat.add_zero]

theorem combine {z : Nat} (hu : Heads (l.es i) u) (hv : Heads (r.es (i+l.size)) v)
    (lu : indegrees (l.vs i) u = a::xs) (rv : indegrees (r.vs (i+l.size)) v = b::ys)
    (hz : z = i ∨ z = i+l.size) :
    indegrees ((join l r).vs i) (z::(u++v)) =
    (a + (if z = i then 1 else 0))::(xs ++ (b + (if z = i+l.size then 1 else 0))::ys) := by
  have L := (heads_bound hu (l.valid i)).2
  have R := (heads_bound hv (r.valid _)).2
  have f : indegrees (l.vs i) (z::(u++v)) = (a + (if z = i then 1 else 0))::xs := by
    apply inj l i z lu
    · intro x hx
      have hx' : x ∉ v := fun h => split l r i x hx (R x h)
      simp [List.count_cons,List.count_append,List.count_eq_zero.mpr hx']
    · rcases hz with h|h
      · exact .inl h
      · exact .inr (fun h' => split l r i z h' (h.symm ▸ r.fst _))
  have g : indegrees (r.vs (i+l.size)) (z::(u++v)) = (b + (if z = i+l.size then 1 else 0))::ys := by
    apply inj r _ z rv
    · intro x hx
      have hx' : x ∉ u := fun h => split l r i x (L x h) hx
      simp [List.count_cons,List.count_append,List.count_eq_zero.mpr hx']
    · rcases hz with h|h
      · subst z; exact .inr (split l r i i (l.fst i))
      · exact .inl h
  rw [vs]; unfold indegrees at *; rw [List.map_append, f, g]; rfl

theorem encode (h : Orient t a xs) (i : Nat) :
    ∃ u, Heads (t.es i) u ∧ indegrees (t.vs i) u = a::xs := by
  induction h generalizing i with
  | tip => exact ⟨[], .nil, rfl⟩
  | @edge l r a b xs ys k hk _ _ hl hr =>
    obtain ⟨u, hu, lu⟩ := hl i
    obtain ⟨v, hv, rv⟩ := hr (i+l.size)
    have hp := l.pos
    rcases (show k = 0 ∨ k = 1 by omega) with e|e
    · subst k
      refine ⟨_,.step (Or.inr rfl) (heads_app hu hv),?_⟩
      simpa [show i+l.size ≠ i by omega] using combine hu hv lu rv (Or.inr rfl)
    · subst k
      refine ⟨_,.step (Or.inl rfl) (heads_app hu hv),?_⟩
      simpa [show i ≠ i+l.size by omega] using combine hu hv lu rv (Or.inl rfl)

theorem decode (t : B) (i : Nat) (h : Heads (t.es i) u) :
    ∃ a xs, Orient t a xs ∧ indegrees (t.vs i) u = a::xs := by
  induction t generalizing i u with
  | tip => rw [es] at h; cases h; exact ⟨0,[],.tip,rfl⟩
  | join l r hl hr =>
    rw [es] at h
    cases h with
    | @step _ _ z w hz hw =>
      obtain ⟨u,v,rfl,hu,hv⟩ := heads_cut hw
      obtain ⟨a,xs,ol,lu⟩ := hl i hu
      obtain ⟨b,ys,orr,rv⟩ := hr (i+l.size) hv
      have eq := combine hu hv lu rv (z := z) hz
      have hp := l.pos
      change z = i ∨ z = i + l.size at hz
      rcases hz with hz|hz <;> subst z
      · exact ⟨_,_,.edge 1 (by decide) ol orr,by simpa [show i ≠ i+l.size by omega] using eq⟩
      · exact ⟨_,_,.edge 0 (by decide) ol orr,by simpa [show i+l.size ≠ i by omega] using eq⟩
end B
end MSVC
