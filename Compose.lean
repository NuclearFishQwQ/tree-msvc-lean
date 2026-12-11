import Branch
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace MSVC
abbrev L := List Nat
variable {x y z : L}
theorem nc (a : Nat) (h : Normalize x y) : Normalize (a::x) (a::y) := by
  induction h with
  | perm p => exact .perm (p.cons _)
  | chain _ _ f g => exact .chain f g
  | shift u v ds le =>
    apply Normalize.chain (ys := (u+1)::v::a::ds) (.perm (List.perm_middle (l₁ := [u+1,v]) (a := a)).symm)
    exact .chain (.shift _ _ _ le) (.perm (List.perm_middle (l₁ := [u,v+1]) (a := a)))
theorem nr (h : Normalize x y) (w : L) : Normalize (x++w) (y++w) := by
  induction h with
  | perm p => exact .perm (p.append_right _)
  | chain _ _ f g => exact .chain f g
  | shift u v ds le => exact .shift _ _ _ le
theorem nl (w : L) (h : Normalize x y) : Normalize (w++x) (w++y) := by
  induction w with
  | nil => exact h
  | cons a w ih => exact nc a ih

theorem combinePerm {a b c d : L} (h : a.Perm b) (g : c.Perm d) :
    (a++c).Perm (b++d) := h.append g
theorem flip4 (a b c d : L) : (a++b++(c++d)).Perm (a++c++(b++d)) := by
  have h := ((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a
  simpa only [List.append_assoc] using h
theorem flip3 (a b c : L) : (a++(b++c)).Perm (b++(a++c)) := by
  simpa only [List.append_assoc] using
    ((List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c)
theorem moveFront (x y : L) (a : Nat) : (x++a::y).Perm (a::(x++y)) := List.perm_middle
theorem repadd (a b : Nat) : List.replicate (a+b) 0 = (List.replicate a 0 ++ List.replicate b 0 : L) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
theorem sumapp (xs ys : L) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.cons_append, List.sum_cons, ih, Nat.add_assoc]

namespace B
abbrev Desc := Nat → L → Prop
-- 外部额外贡献 k 只加在根上。归纳时不能只证明 k = 0 的版本。
structure Good (t : B) (P : Desc) : Prop where
  make : ∀ a x, P a x → ∃ y, Orient t a y ∧ y.Perm x
  fix : ∀ a x, Orient t a x → ∀ k : Nat, ∃ b y, P b y ∧ Normalize ((a+k)::x) ((b+k)::y)

variable {t l r : B} {P Q R : Desc}

theorem convert (h : Good t P)
    (f : ∀ a x, P a x → ∃ y, Q a y ∧ x.Perm y)
    (g : ∀ a x, Q a x → ∃ y, P a y ∧ y.Perm x) : Good t Q := by
  constructor
  · intro a x hx
    obtain ⟨y,p,e⟩ := g a x hx
    obtain ⟨w,ho,hp⟩ := h.make a y p
    exact ⟨w,ho,hp.trans e⟩
  · intro a x ho k
    obtain ⟨b,y,hy,hn⟩ := h.fix a x ho k
    obtain ⟨z,hz,eq⟩ := f b y hy
    exact ⟨b,z,hz,.chain hn (.perm (eq.cons _))⟩

def joinP (force : Bool) (P Q : Desc) : Desc := fun c z =>
  ∃ a b x y k, P a x ∧ Q b y ∧ k ≤ 1 ∧ (force = true → k = 1) ∧
    c = a+k ∧ z = x ++ (b+(1-k))::y

theorem joinGood (force : Bool) (h : Good l P) (g : Good r Q)
    (dom : force = true → ∀ a x b y, P a x → Q b y → b ≤ a) :
    Good (join l r) (joinP force P Q) := by
  constructor
  · rintro _ _ ⟨a,b,x,y,k,ha,hb,hk,_,rfl,rfl⟩
    obtain ⟨xs,ox,px⟩ := h.make a x ha
    obtain ⟨ys,oy,py⟩ := g.make b y hb
    exact ⟨_,.edge k hk ox oy,px.append (py.cons _)⟩
  · intro c z o extra
    cases o with
    | @edge _ _ u v xs ys k hk ox oy =>
      obtain ⟨a,x,ha,nx⟩ := h.fix u xs ox (k+extra)
      obtain ⟨b,y,hb,ny⟩ := g.fix v ys oy (1-k)
      have step : Normalize ((u+k+extra)::(xs ++ (v+(1-k))::ys))
          ((a+k+extra)::(x ++ (b+(1-k))::y)) := by
        rw [Nat.add_assoc, Nat.add_assoc a]
        exact .chain (nr nx _) (nc _ (nl x ny))
      by_cases f : force = true ∧ k ≠ 1
      · have le := dom f.1 a x b y ha hb
        have k0 : k = 0 := by omega
        subst k
        refine ⟨a+1, x++b::y, ⟨a,b,x,y,1,ha,hb,by decide,fun _ => rfl,rfl,rfl⟩, .chain step ?_⟩
        have s := Normalize.shift b (a+extra) (x++y) (by omega)
        rw [show a+1+extra = a+extra+1 by omega]
        exact .chain (.perm (((moveFront x y (b+1)).cons (a+extra)).trans (.swap _ _ _)))
          (.chain s (.perm ((List.Perm.swap _ _ _).trans ((moveFront x y b).symm.cons _))))
      · exact ⟨_,_,⟨a,b,x,y,k,ha,hb,hk,fun hh => by by_cases e : k = 1; exact e; exact False.elim (f ⟨hh,e⟩),rfl,rfl⟩,step⟩

def fixed (a : Nat) (x : L) : Desc := fun b y => b = a ∧ y = x
theorem good_tip : Good tip (fixed 0 []) := by
  constructor
  · rintro _ _ ⟨rfl,rfl⟩; exact ⟨[],.tip,.refl _⟩
  · intro a x o k; cases o; exact ⟨_,_,⟨rfl,rfl⟩,.perm (.refl _)⟩

abbrev Z (n : Nat) : L := List.replicate n 0
def star : Nat → B
  | 0 => tip
  | n+1 => join (star n) tip

theorem good_star (n : Nat) : Good (star n) (fixed n (Z n)) := by
  induction n with
  | zero => exact good_tip
  | succ n ih =>
    apply convert (joinGood true ih good_tip (by rintro _ _ _ _ _ _ ⟨rfl,_⟩; omega))
    · rintro _ _ ⟨a,b,x,y,k,⟨rfl,rfl⟩,⟨rfl,rfl⟩,_,h,rfl,rfl⟩
      rw [h rfl]; exact ⟨_,⟨rfl,rfl⟩,moveFront _ [] 0 |>.trans (by simp [Z,List.replicate_succ])⟩
    · rintro _ _ ⟨rfl,rfl⟩
      refine ⟨_,⟨n,0,Z n,[],1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,by decide,fun _ => rfl,rfl,rfl⟩,?_⟩
      exact (moveFront (Z n) [] 0).trans (by simp [Z,List.replicate_succ])
end B
end MSVC
