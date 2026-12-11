import Time
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace MSVC.Cost
open SAT
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool
def Holds (s : Assignment) (H : CNF) : Prop :=
  ∀ c ∈ H, ∃ t ∈ c, s t.1 = t.2
def Inside (n : Nat) (H : CNF) : Prop := ∀ c ∈ H, ∀ t ∈ c, t.1 < n

-- Inverted incidence list of one signed literal. A clause is indexed by
-- the number of clauses to its right, exactly as in indexed.
def locate (H : CNF) (i : Nat) (b : Bool) : L :=
  ((indexed H).map fun z =>
    (z.2.map fun t => if i = t.1 then
      (if b then (if t.2 then [z.1] else []) else (if t.2 then [] else [z.1])) else []).flatten).flatten

theorem locate_mem (H : CNF) (i j : Nat) (b : Bool) :
    j ∈ locate H i b ↔ ∃ c, (j,c) ∈ indexed H ∧ (i,b) ∈ c := by
  constructor
  · intro hj
    obtain ⟨l,hl,hj⟩ := List.mem_flatten.mp hj
    obtain ⟨⟨k,c⟩,hk,rfl⟩ := List.mem_map.mp hl
    obtain ⟨w,hw,hj⟩ := List.mem_flatten.mp hj
    obtain ⟨⟨v,u⟩,hu,rfl⟩ := List.mem_map.mp hw
    by_cases h : i = v
    · subst v
      cases b <;> cases u <;> simp at hj <;> subst k <;> exact ⟨_,hk,hu⟩
    · simp [h] at hj
  · rintro ⟨c,hc,ht⟩
    apply List.mem_flatten.mpr
    refine ⟨_, List.mem_map.mpr ⟨(j,c),hc,rfl⟩,List.mem_flatten.mpr
      ⟨_,List.mem_map.mpr ⟨(i,b),ht,rfl⟩,?_⟩⟩
    cases b <;> simp

def incidents (H : CNF) (ids : L) := ids.map fun i => (locate H i true,locate H i false)
def correspond (H : CNF) (ids r : L) (s : Assignment) :=
  ∀ j, j ∈ r ↔ ∃ i ∈ ids, j ∈ locate H i (s i)

theorem from_bits (H : CNF) (ids : L) (s : Assignment) :
    ∃ r, Pick (incidents H ids) r ∧ correspond H ids r s := by
  induction ids with
  | nil => exact ⟨[],.nil,by simp [correspond]⟩
  | cons a l ih =>
    obtain ⟨r,h,e⟩ := ih
    refine ⟨locate H a (s a) ++ r,?_,?_⟩
    · cases s a
      · exact .no h
      · exact .yes h
    · intro j; rw [List.mem_append,e]
      constructor
      · rintro (h|⟨i,hi,hj⟩)
        · exact ⟨a,by simp,h⟩
        · exact ⟨i,by simp [hi],hj⟩
      · rintro ⟨i,hi,hj⟩
        rcases List.mem_cons.mp hi with e|e
        · subst i; exact .inl hj
        · exact .inr ⟨i,e,hj⟩

theorem extend_bits {H : CNF} {ids r : L} {s : Assignment} {a : Nat}
    (b : Bool) (ha : a ∉ ids) (hr : correspond H ids r s) :
    ∃ u, correspond H (a::ids) (locate H a b ++ r) u := by
  let u : Assignment := fun i => if i = a then b else s i
  refine ⟨u,?_⟩
  intro j; rw [List.mem_append,hr]
  constructor
  · rintro (h|⟨i,hi,hj⟩)
    · exact ⟨a,by simp,by simpa [u] using h⟩
    · have ne : i ≠ a := by intro e; subst i; contradiction
      exact ⟨i,by simp [hi],by simpa [u,ne] using hj⟩
  · rintro ⟨i,hi,hj⟩
    rcases List.mem_cons.mp hi with e|e
    · subst i; exact .inl (by simpa [u] using hj)
    · have ne : i ≠ a := by intro ee; subst i; contradiction
      exact .inr ⟨i,e,by simpa [u,ne] using hj⟩

theorem to_bits (H : CNF) (ids r : L) (nd : ids.Nodup) (h : Pick (incidents H ids) r) :
    ∃ s, correspond H ids r s := by
  induction ids generalizing r with
  | nil =>
    unfold incidents at h; cases h
    exact ⟨fun _ => false,by simp [correspond]⟩
  | cons a ids ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp nd
    rw [incidents,List.map_cons] at h
    cases h with
    | yes ht =>
      obtain ⟨s,e⟩ := ih _ hd ht
      exact extend_bits true ha e
    | no ht =>
      obtain ⟨s,e⟩ := ih _ hd ht
      exact extend_bits false ha e

theorem ix_mem {H : CNF} {c : Clause} {k : Nat} (h : (k,c) ∈ indexed H) :
    c ∈ H ∧ k < H.length := by
  induction H with
  | nil => simp [indexed] at h
  | cons a l ih =>
    rw [indexed] at h
    rcases List.mem_cons.mp h with e|e
    · cases e; simp
    · have := ih e; exact ⟨by simp [this.1],by simp; omega⟩

theorem ix_all (H : CNF) (P : Clause → Prop) :
    (∀ j, j < H.length → ∃ c, (j,c) ∈ indexed H ∧ P c) ↔ ∀ c ∈ H, P c := by
  induction H with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons, ← ih]
    constructor
    · intro h; constructor
      · obtain ⟨c,hc,pc⟩ := h l.length (by simp)
        rw [indexed] at hc
        rcases List.mem_cons.mp hc with e|e
        · cases e; exact pc
        · have := ix_mem e; omega
      · intro j hj
        obtain ⟨c,hc,pc⟩ := h j (by simp;omega)
        rw [indexed] at hc
        rcases List.mem_cons.mp hc with e|e
        · cases e; omega
        · exact ⟨c,e,pc⟩
    · rintro ⟨pa,h⟩ j hj
      rw [indexed]; rw [List.length_cons] at hj
      by_cases e : j = l.length
      · subst j; exact ⟨a,by simp,pa⟩
      · obtain ⟨c,hc,pc⟩ := h j (by omega)
        exact ⟨c,by simp [hc],pc⟩

theorem meets {n : Nat} {H : CNF} {r : L} {s : Assignment} (v : Inside n H)
    (e : correspond H (List.range n) r s) :
    (∀ j, j < H.length → j ∈ r) ↔ Holds s H := by
  unfold Holds; rw [← ix_all]
  constructor
  · intro h j hj
    obtain ⟨i,_,hi⟩ := (e j).mp (h j hj)
    obtain ⟨c,hc,hmem⟩ := (locate_mem _ _ _ _).mp hi
    exact ⟨c,hc,(i,s i),hmem,rfl⟩
  · intro h j hj
    obtain ⟨c,hc,⟨i,b⟩,ht,hb⟩ := h j hj
    apply (e j).mpr
    refine ⟨i,List.mem_range.mpr (v c (ix_mem hc).1 _ ht), (locate_mem _ _ _ _).mpr ⟨c,hc,?_⟩⟩
    change s i = b at hb; rw [hb]; exact ht

def encodeCNF (n : Nat) (H : CNF) : Input := (H.length,incidents H (List.range n))
theorem cnf_iff {n : Nat} {H : CNF} (h : Inside n H) :
    (∃ s, Holds s H) ↔ Sat (formula (encodeCNF n H)) := by
  constructor
  · rintro ⟨s,e⟩
    obtain ⟨r,hr,cr⟩ := from_bits H (List.range n) s
    exact ⟨r,hr,(meets h cr).mpr e⟩
  · rintro ⟨r,hr,cr⟩
    obtain ⟨s,eq⟩ := to_bits H _ r List.nodup_range hr
    exact ⟨s,(meets h eq).mp cr⟩
end MSVC.Cost

namespace MSVC.Cost
open SAT
abbrev Bits := List Bool
abbrev Gate := Nat × Nat × Nat
-- A circuit is (number of wires, output index, list of (x,y,z) NAND gates).
-- The first n wires hold the input. Other non-gate wires are witness bits.
abbrev Circuit := Nat × Nat × List Gate
def ValidCircuit (n : Nat) (C : Circuit) : Prop :=
  n ≤ C.1 ∧ C.2.1 < C.1 ∧ (C.2.2.map (fun g => g.2.2)).Nodup ∧
    ∀ g ∈ C.2.2, n ≤ g.2.2 ∧ g.2.2 < C.1 ∧ g.1 < g.2.2 ∧ g.2.1 < g.2.2
def ports (w : Bits) := (List.range w.length).zip w
def accepts (C : Circuit) (w : Bits) :=
  ∃ s : Assignment, (∀ a ∈ ports w, s a.1 = a.2) ∧ s C.2.1 = true ∧
    ∀ g ∈ C.2.2, s g.2.2 = !(s g.1 && s g.2.1)
def Language := Bits → Prop
-- P-uniform polynomial size verifier circuits, one circuit per input length.
def NP (L : Language) : Prop :=
  ∃ G : Nat → Circuit, Fast G ∧ (∀ n, ValidCircuit n (G n)) ∧
    ∀ w, L w ↔ accepts (G w.length) w

def clauses (g : Gate) : CNF :=
  [[(g.1,true),(g.2.2,true)],[(g.2.1,true),(g.2.2,true)],
    [(g.1,false),(g.2.1,false),(g.2.2,false)]]
def tseitin (C : Circuit) (w : Bits) : CNF :=
  [(C.2.1,true)] :: ((ports w).map (fun a => [a]) ++ C.2.2.flatMap clauses)

theorem nand_iff (g : Gate) (s : Assignment) :
    Holds s (clauses g) ↔ s g.2.2 = !(s g.1 && s g.2.1) := by
  rcases g with ⟨x,y,z⟩
  simp [Holds,clauses,List.forall_mem_cons,exists_or]
  cases s x <;> cases s y <;> cases s z <;> decide

theorem tseitin_iff (C : Circuit) (w : Bits) : accepts C w ↔ ∃ s, Holds s (tseitin C w) := by
  constructor
  · rintro ⟨s,hw,ho,hg⟩
    refine ⟨s,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with h|h
    · subst c; exact ⟨_,List.mem_cons_self,ho⟩
    · rcases List.mem_append.mp h with p|p
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
        exact ⟨a,by simp,hw _ ha⟩
      · obtain ⟨g,hm,he⟩ := List.mem_flatMap.mp p
        exact (nand_iff g s).mpr (hg g hm) _ he
  · rintro ⟨s,h⟩
    refine ⟨s,?_,?_,?_⟩
    · intro a ha
      have hh := h [a] (by simp [tseitin,ha])
      simpa using hh
    · have hh := h [(C.2.1,true)] List.mem_cons_self
      simpa using hh
    · intro g hg; apply (nand_iff g s).mp
      intro c hc
      exact h c (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g,hg,hc⟩)))

theorem port_lt {w : Bits} {a : Lit} (h : a ∈ ports w) : a.1 < w.length := by
  have aux : ∀ (l : L) (r : Bits), a ∈ l.zip r → a.1 ∈ l := by
    intro l; induction l with
    | nil => simp
    | cons i l ih =>
      intro r hr
      cases r with
      | nil => simp at hr
      | cons b r =>
        change a ∈ (i,b)::l.zip r at hr
        rcases List.mem_cons.mp hr with e|e
        · subst a; simp
        · exact List.mem_cons_of_mem _ (ih r e)
  exact List.mem_range.mp (aux _ _ h)

theorem tseitin_inside {C : Circuit} {w : Bits} (v : ValidCircuit w.length C) :
    Inside C.1 (tseitin C w) := by
  intro c hc t ht
  rcases List.mem_cons.mp hc with h|h
  · subst c; simp at ht; subst t; exact v.2.1
  · rcases List.mem_append.mp h with p|p
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp p
      simp at ht; subst t; exact Nat.lt_of_lt_of_le (port_lt ha) v.1
    · obtain ⟨g,hg,he⟩ := List.mem_flatMap.mp p
      obtain ⟨_,o,l,r⟩ := v.2.2.2 g hg
      simp only [clauses,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht <;>
        rcases ht with h|h <;> first | (subst t; simp only; omega) | (rcases h with rfl|rfl <;> simp only <;> omega)

variable {A : Type} [Space A] [Plain A]
theorem Fast.loc {H : A → CNF} {i : A → Nat} (h : Fast H) (e : Fast i) (b : Bool) :
    Fast (fun x => locate (H x) (i x) b) := by
  unfold locate
  apply Fast.flat; apply Fast.map h.enum
  apply Fast.flat; apply Fast.map Fast.same.right.right
  have j := (Fast.same (A := (A × (Nat × Clause)) × Lit))
  exact (j.left.left.seq e).condEq j.right.left
    ((Fast.lit b).mux (j.right.right.mux j.left.right.left.single (.lit []))
      (j.right.right.mux (.lit []) j.left.right.left.single)) (.lit [])
theorem Fast.encoder {n : A → Nat} {H : A → CNF} (e : Fast n) (h : Fast H) :
    Fast (fun x => encodeCNF (n x) (H x)) := by
  apply Fast.fork h.len; unfold incidents
  apply Fast.map e.range
  have hh : Fast (fun z : A × Nat => H z.1) := Fast.same.left.seq h
  exact (hh.loc Fast.same.right true).fork (hh.loc Fast.same.right false)

theorem gate_fast : Fast clauses := by
  have j := Fast.same (A := Gate)
  have a := j.left; have b := j.right.left; have c := j.right.right
  have l := (a.fork (Fast.lit true)).cons (c.fork (.lit true)).single
  have r := (b.fork (Fast.lit true)).cons (c.fork (.lit true)).single
  have z := (a.fork (Fast.lit false)).cons ((b.fork (.lit false)).cons (c.fork (.lit false)).single)
  exact l.cons (r.cons z.single)

def runCircuit (G : Nat → Circuit) (w : Bits) : Input :=
  let C := G w.length
  encodeCNF C.1 (tseitin C w)

theorem circuit_fast {G : Nat → Circuit} (h : Fast G) : Fast (runCircuit G) := by
  have j := Fast.same (A := Bits)
  have g := j.len.seq h
  have p := (j.len.range.zip j).map' (k := fun a => [a]) Fast.same.single
  have t : Fast (fun w => tseitin (G w.length) w) := by
    unfold tseitin; simp only [List.flatMap_def]
    exact (g.right.left.fork (.lit true)).single.cons (p.app (g.right.right.map' gate_fast).flat)
  exact g.left.encoder t
end MSVC.Cost
