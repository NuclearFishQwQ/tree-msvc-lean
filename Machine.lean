import Gadget
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.Cost
-- Data are explicit: unary integers, pairs, linked lists and full binary trees.
class Space (α : Type) where
  wt : α → Nat
export Space (wt)
instance : Space Nat := ⟨id⟩
instance : Space Int := ⟨Int.natAbs⟩
instance : Space Bool := ⟨fun _ => 1⟩
instance : Space B := ⟨B.size⟩
variable {A B₁ C : Type} [Space A] [Space B₁] [Space C]
instance : Space (A × B₁) := ⟨fun x => wt x.1 + wt x.2⟩
def mass : List A → Nat
  | [] => 0
  | a::l => 1+wt a+mass l
instance : Space (List A) := ⟨mass⟩

@[simp] theorem wn (a : Nat) : wt a = a := rfl
@[simp] theorem wi (a : Int) : wt a = a.natAbs := rfl
@[simp] theorem wb (a : B) : wt a = a.size := rfl
@[simp] theorem wp (a : A) (b : B₁) : wt (a,b) = wt a + wt b := rfl
@[simp] theorem wnil : wt ([] : List A) = 0 := rfl
@[simp] theorem wc (a : A) (l : List A) : wt (a::l) = 1+wt a+wt l := rfl
@[simp] theorem wapp (l r : List A) : wt (l++r) = wt l + wt r := by
  induction l <;> simp [*] <;> omega
theorem member (l : List A) (a : A) (h : a ∈ l) : 1 + wt a ≤ wt l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [wc]; rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega
theorem length_le (l : List A) : l.length ≤ wt l := by induction l <;> simp <;> omega

-- Only the following canonical encodings are accepted in programs.
inductive Encoding : {α : Type} → (α → Nat) → Prop where
  | nat : Encoding (fun a : Nat => a)
  | int : Encoding Int.natAbs
  | bit : Encoding (fun _ : Bool => 1)
  | tree : Encoding B.size
  | prod {X Y : Type} {u : X → Nat} {v : Y → Nat} :
      Encoding u → Encoding v → Encoding (fun x : X × Y => u x.1 + v x.2)
  | seq {X : Type} [Space X] : Encoding (α := X) wt → Encoding (mass (A := X))
class Plain (X : Type) [Space X] : Prop where
  safe : Encoding (α := X) wt
instance : Plain Nat := ⟨.nat⟩
instance : Plain Int := ⟨.int⟩
instance : Plain Bool := ⟨.bit⟩
instance : Plain B := ⟨.tree⟩
instance [Plain A] [Plain B₁] : Plain (A × B₁) :=
  ⟨Encoding.prod (Plain.safe (X := A)) (Plain.safe (X := B₁))⟩
instance [Plain A] : Plain (List A) := ⟨Encoding.seq (Plain.safe (X := A))⟩

-- Nonnegative, monotone, univariate polynomials. No arbitrary bound functions.
inductive Poly : (Nat → Nat) → Prop where
  | var : Poly (fun n => n)
  | const (c : Nat) : Poly (fun _ => c)
  | add {p q} : Poly p → Poly q → Poly (fun n => p n + q n)
  | mul {p q} : Poly p → Poly q → Poly (fun n => p n * q n)
theorem Poly.mono {p} (h : Poly p) {x y : Nat} (le : x ≤ y) : p x ≤ p y := by
  induction h with
  | var => exact le
  | const => exact Nat.le_refl _
  | add _ _ a b => exact Nat.add_le_add a b
  | mul _ _ a b => exact Nat.mul_le_mul a b
theorem Poly.comp {p q} (h : Poly p) (g : Poly q) : Poly (fun n => p (q n)) := by
  induction h with
  | var => exact g
  | const => exact .const _
  | add _ _ a b => exact .add a b
  | mul _ _ a b => exact .mul a b

-- Primitive vocabulary. No constructor for an oracle or an arbitrary program.
-- Consuming input and materializing output is charged even to a primitive.
def chain (z : B) (ts : List B) := ts.foldr (fun r l => B.join l r) z
def scan (t : B) := t.es 0
def indexed {α : Type} : List α → List (Nat × α)
  | [] => []
  | a::l => (l.length,a)::indexed l

inductive Op : {α β : Type} → (α → β) → Prop where
  | id {A : Type} : Op (fun a : A => a)
  | lit {A B₁ : Type} (b : B₁) : Op (fun _ : A => b)
  | left {A B₁ : Type} : Op (fun x : A × B₁ => x.1)
  | right {A B₁ : Type} : Op (fun x : A × B₁ => x.2)
  | plus : Op (fun x : Nat × Nat => x.1 + x.2)
  | minus : Op (fun x : Nat × Nat => x.1 - x.2)
  | times : Op (fun x : Nat × Nat => x.1 * x.2)
  | imul : Op (fun x : Int × Int => x.1 * x.2)
  | iadd : Op (fun x : Int × Int => x.1 + x.2)
  | isub : Op (fun x : Int × Int => x.1 - x.2)
  | nat : Op (fun x : Int => x.toNat)
  | int : Op (fun x : Nat => (x : Int))
  | le : Op (fun x : Nat × Nat => decide (x.1 ≤ x.2))
  | eq : Op (fun x : Nat × Nat => decide (x.1 = x.2))
  | mux {A : Type} : Op (fun x : Bool × (A × A) => if x.1 then x.2.1 else x.2.2)
  | cons {A : Type} : Op (fun x : A × List A => x.1 :: x.2)
  | app {A : Type} : Op (fun x : List A × List A => x.1 ++ x.2)
  | zip {A B₁ : Type} : Op (fun x : List A × List B₁ => x.1.zip x.2)
  | len {A : Type} : Op (fun x : List A => x.length)
  | flat {A : Type} : Op (fun x : List (List A) => x.flatten)
  | ns : Op (fun x : List Nat => x.sum)
  | isum : Op (fun x : List Int => x.sum)
  | mx : Op (fun x : List Nat => x.foldr Nat.max 1)
  | range : Op (fun x : Nat => List.range x)
  | enum {A : Type} : Op (fun x : List A => indexed x)
  | dup {A : Type} : Op (fun x : Nat × A => List.replicate x.1 x.2)
  | width : Op (fun t : B => t.size)
  | node : Op (fun x : B × B => B.join x.1 x.2)
  | first {A : Type} : Op (fun x : A × List A => x.2.headD x.1)
  | tail {A : Type} : Op (fun x : List A => x.tail)
  | bit : Op (fun x : Bool => !x)

def tally (ts : List Nat) := ts.sum
def charge (a b : Nat) := (a+b+1)*(a+b+1)
-- Operational cost. Sequential composition, parallel outputs, iteration over
-- an explicit list with a read-only environment, and bounded register loops.
def repeatBound (f : A → A) (cap : Nat) : Nat → A → A × Nat
  | 0, x => (x,0)
  | n+1, x =>
    let y := (repeatBound f cap n x).1
    (if wt (f y) ≤ cap then f y else y,0)

def loopCost (f : A → A) (c : A → Nat) (cap : Nat) : Nat → A → Nat
  | 0, x => wt x + 1
  | n+1, x =>
    let y := (repeatBound f cap n x).1
    loopCost f c cap n x + c y + wt (f y) + cap + 1

-- Generic structural recursion. The model charges every inner call, even
-- when the accumulated state is bigger than one input cell.
def foldCost (z : A) (f : B₁ × A → A) (c : B₁ × A → Nat) : List B₁ → Nat
  | [] => wt z + 1
  | b :: l => foldCost z f c l + c (b, l.foldr (fun x a => f (x,a)) z) + 1
def foldTree (z : A) (f : A × A → A) : B → A
  | .tip => z
  | .join l r => f (foldTree z f l,foldTree z f r)
def treeCost (z : A) (f : A × A → A) (c : A × A → Nat) : B → Nat
  | .tip => wt z + 1
  | .join l r => treeCost z f c l + treeCost z f c r + c (foldTree z f l,foldTree z f r) + 1

inductive Run : {α β : Type} → [Space α] → [Space β] → (α → β) → (α → Nat) → Prop where
  | op {A B₁ : Type} [Space A] [Space B₁] [Plain A] [Plain B₁] {f : A → B₁} : Op f → Run f (fun x => charge (wt x) (wt (f x)))
  | seq {A B₁ C : Type} [Space A] [Space B₁] [Space C] {f : A → B₁} {g : B₁ → C} {c d} : Run f c → Run g d →
      Run (fun x => g (f x)) (fun x => c x + d (f x) + 1)
  | fork {A B₁ C : Type} [Space A] [Space B₁] [Space C] {f : A → B₁} {g : A → C} {c d} : Run f c → Run g d →
      Run (fun x => (f x,g x)) (fun x => c x + d x + 1)
  | each {A B₁ C : Type} [Space A] [Space B₁] [Space C] {f : A × B₁ → C} {c} : Run f c →
      Run (fun x : A × List B₁ => x.2.map (fun b => f (x.1,b)))
        (fun x => wt x + 1 + tally (x.2.map (fun b => c (x.1,b)+1)))
  | fold {A X : Type} [Space A] [Space X] {f : X × A → A} {c} : Run f c →
      Run (fun x : A × List X => x.2.foldr (fun b a => f (b,a)) x.1) (fun x => foldCost x.1 f c x.2)
  | descend {A : Type} [Space A] {f : A × A → A} {c} (z : A) : Run f c →
      Run (foldTree z f) (treeCost z f c)
  | loop {A : Type} [Space A] {f : A → A} {c} : Run f c →
      Run (fun x : (Nat × Nat) × A => (repeatBound f x.1.2 x.1.1 x.2).1)
        (fun x => loopCost f c x.1.2 x.1.1 x.2)

def Fast (f : A → B₁) : Prop :=
  ∃ c p, Run f c ∧ Poly p ∧ ∀ x, c x + wt (f x) ≤ p (wt x)

namespace Fast
variable {f : A → B₁} {g : B₁ → C}
theorem op [Plain A] [Plain B₁] (h : Op f) {p} (hp : Poly p) (b : ∀ a, wt (f a) ≤ p (wt a)) : Fast f := by
  have m := (Poly.var.add hp).add (.const 1)
  refine ⟨_,_,.op h,(m.mul m).add hp,?_⟩
  intro a
  exact Nat.add_le_add (Nat.mul_le_mul (by have := b a; omega) (by have := b a; omega)) (b a)
theorem seq (h : Fast f) (k : Fast g) : Fast (fun x => g (f x)) := by
  obtain ⟨c,p,hc,hp,b⟩ := h
  obtain ⟨d,q,hd,hq,e⟩ := k
  refine ⟨_,_,.seq hc hd,(hp.add (hq.comp hp)).add (.const 1),?_⟩
  intro x; dsimp only; have := b x; have := e (f x)
  have := hq.mono (show wt (f x) ≤ p (wt x) by omega); omega
theorem fork {g : A → C} (h : Fast f) (k : Fast g) : Fast (fun x => (f x,g x)) := by
  obtain ⟨c,p,hc,hp,b⟩ := h
  obtain ⟨d,q,hd,hq,e⟩ := k
  refine ⟨_,_,.fork hc hd,(hp.add hq).add (.const 1),?_⟩
  intro x; rw [wp]; have := b x; have := e x; omega

theorem each {a : A × B₁ → C} (h : Fast a) :
    Fast (fun x : A × List B₁ => x.2.map (fun b => a (x.1,b))) := by
  obtain ⟨c,p,hc,hp,b⟩ := h
  refine ⟨_,_,.each hc, (Poly.var.add (.const 1)).add (Poly.var.mul (hp.add (.const 2))),?_⟩
  rintro ⟨x,l⟩
  have aux : ∀ r : List B₁, wt r ≤ wt l →
      tally (r.map (fun y => c (x,y)+1)) + wt (r.map (fun y => a (x,y))) ≤
      r.length * (p (wt x + wt l) + 2) := by
    intro r; induction r with
    | nil => simp [tally]
    | cons y r ih =>
      intro le; rw [wc] at le
      have ih' := ih (by omega)
      have sy := b (x,y); rw [wp] at sy
      have := hp.mono (show wt x + wt y ≤ wt x + wt l by omega)
      unfold tally at *; rw [List.map_cons,List.sum_cons,List.map_cons,wc,List.length_cons,Nat.succ_mul]
      omega
  have ht := aux l (Nat.le_refl _)
  have := Nat.mul_le_mul_right (p (wt x+wt l)+2) (show l.length ≤ wt x+wt l by have := length_le l; omega)
  simp only [wp]; omega
end Fast
end MSVC.Cost
