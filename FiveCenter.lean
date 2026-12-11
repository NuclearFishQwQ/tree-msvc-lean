import FiveShape

/- The input is the repository's arbitrary rooted tree syntax B. In a join the
   two roots are adjacent and the left root is retained. No centre is supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace MSVC.Five
open B
variable {s t l r a b c : MSVC.B} {K : Int}

def span : MSVC.B → Nat
  | .tip => 0
  | .join l r => max (max (span l) (span r)) (l.dep + r.dep + 1)

theorem dep_le (t : MSVC.B) : t.dep ≤ span t := by
  induction t with
  | tip => exact Nat.le_refl _
  | join l r il ir => rw [dep,span]; omega

-- Equality of rooted orientation profiles is a congruence for adding branches.
def Sub (s t : MSVC.B) :=
  ∀ i ds, Orient s i ds → ∃ es, Orient t i es ∧ ds.Perm es
def Same (s t : MSVC.B) := Sub s t ∧ Sub t s

theorem same_refl (t : MSVC.B) : Same t t := by
  constructor <;> exact fun _ _ h => ⟨_,h,.refl _⟩

theorem Sub.trans (f : Sub s t) (g : Sub t l) : Sub s l := by
  intro i ds h
  obtain ⟨_,a,p⟩ := f i ds h
  obtain ⟨_,b,q⟩ := g _ _ a
  exact ⟨_,b,p.trans q⟩

theorem Same.trans (f : Same s t) (g : Same t l) : Same s l :=
  ⟨f.1.trans g.1,g.2.trans f.2⟩

theorem Sub.add (f : Sub s t) (r : MSVC.B) : Sub (.join s r) (.join t r) := by
  intro i ds h
  cases h with
  | edge k hk l g =>
    obtain ⟨_,o,p⟩ := f _ _ l
    exact ⟨_,.edge k hk o g,p.append_right _⟩

theorem Same.add (f : Same s t) (r : MSVC.B) : Same (.join s r) (.join t r) :=
  ⟨f.1.add r,f.2.add r⟩

theorem reorder (a b c : MSVC.B) :
    Sub (.join (.join a b) c) (.join (.join a c) b) := by
  intro i ds h
  cases h with
  | @edge _ _ _ _ _ _ j hj l oc =>
    cases l with
    | @edge _ _ d _ _ _ k hk oa ob =>
      rw [show d+k+j=d+j+k by omega]
      refine ⟨_,.edge k hk (.edge j hj oa oc) ob,?_⟩
      rw [List.append_assoc,List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm

theorem sub_yes (h : Sub s t) (y : yes s K) : yes t K := by
  rw [orient_iff] at *
  obtain ⟨p,x,o,f⟩ := y
  obtain ⟨_,b,eq⟩ := h _ _ o
  exact ⟨_,_,b,feasible_perm (eq.cons _) f⟩

theorem Same.eq (h : Same s t) : yes s K ↔ yes t K := ⟨sub_yes h.1,sub_yes h.2⟩

theorem rev_yes (h : yes (.join l r) K) : yes (.join r l) K := by
  rw [orient_iff] at *
  obtain ⟨p,x,o,f⟩ := h
  cases o with
  | @edge _ _ a b xs ys k hk oa ob =>
    refine ⟨_,_,.edge (1-k) (by omega) ob oa,?_⟩
    rw [show 1-(1-k)=k by omega]
    exact feasible_perm (List.perm_append_comm (l₁:=(a+k)::xs) (l₂:=(b+(1-k))::ys)) f

theorem symmetric : yes (.join l r) K ↔ yes (.join r l) K := ⟨rev_yes,rev_yes⟩

-- Peel off one branch of depth at least two. The right subtrees inspected
-- while following the left spine are disjoint.
def peel : MSVC.B → MSVC.B × MSVC.B
  | .tip => (.tip,.tip)
  | .join l r =>
    if 2 ≤ r.dep then (l,r)
    else let z := peel l; (.join z.1 r,z.2)

structure Split (t a b : MSVC.B) : Prop where
  eq : Same t (.join a b)
  size : t.size = a.size + b.size
  dep : t.dep = max a.dep (b.dep+1)
  dia : span t = span (.join a b)
  deep : 2 ≤ b.dep

theorem peeled (t : MSVC.B) (h : 3 ≤ t.dep) : Split t (peel t).1 (peel t).2 := by
  induction t with
  | tip => simp [dep] at h
  | join l r ih =>
    rw [peel]
    split
    · exact ⟨same_refl _,rfl,rfl,rfl,by assumption⟩
    · rename_i small
      rw [dep] at h
      have f := ih (by omega)
      refine ⟨(f.eq.add r).trans ⟨reorder _ _ _,reorder _ _ _⟩,?_,?_,?_,f.deep⟩
      · simp only [size,f.size]; omega
      · simp only [dep,f.dep]; omega
      · simp only [span,f.dia,dep,f.dep]; omega

-- At most five rotations are needed. Fuel is a constant, not the size.
def center : Nat → MSVC.B → MSVC.B × MSVC.B
  | 0, t => (t,.tip)
  | _+1, .tip => (.tip,.tip)
  | f+1, .join l r =>
    if 3 ≤ (MSVC.B.join l r).dep then
      let z := peel (.join l r)
      if 3 ≤ z.2.dep then center f (.join z.2 z.1) else z
    else (l,r)

structure Centered (t a b : MSVC.B) : Prop where
  eq : ∀ K, yes t K ↔ yes (.join a b) K
  size : t.size = a.size + b.size
  left : a.dep ≤ 2
  right : b.dep ≤ 2

theorem centered (f : Nat) (t : MSVC.B) (nt : t ≠ .tip) (h : span t ≤ 5)
    (large : t.dep < f) : Centered t (center f t).1 (center f t).2 := by
  induction f generalizing t with
  | zero => omega
  | succ f ih =>
    cases t with
    | tip => contradiction
    | join l r =>
      rw [center]; split
      · rename_i deep
        have g := peeled (.join l r) deep
        generalize he : peel (.join l r) = z at *
        have hz := g.dia
        rw [show span (MSVC.B.join z.1 z.2) = max (max (span z.1) (span z.2)) (z.1.dep + z.2.dep + 1) from rfl] at hz
        have lb := g.deep
        have ed := g.dep
        dsimp only
        split
        · rename_i big
          have d : span (.join z.2 z.1) ≤ 5 := by rw [span]; omega
          have d' : (MSVC.B.join z.2 z.1).dep < f := by rw [dep]; omega
          have rec := ih _ (by simp) d d'
          exact ⟨fun K => g.eq.eq.trans (symmetric.trans (rec.eq K)),
            by have := g.size; have e := rec.size; rw [size] at e; omega,rec.left,rec.right⟩
        · exact ⟨fun _ => g.eq.eq,g.size,by omega,by omega⟩
      · rename_i small
        rw [dep] at small
        exact ⟨fun _ => Iff.rfl,rfl,by dsimp; omega,by dsimp; omega⟩

def sizes : MSVC.B → L
  | .tip => []
  | .join l r => r.size :: sizes l

theorem sizes_pos (t : MSVC.B) : Pos (sizes t) := by
  induction t with
  | tip => simp [sizes,Pos]
  | join l r il _ => rw [sizes]; exact List.forall_mem_cons.mpr ⟨r.pos,il⟩

theorem sizes_sum (t : MSVC.B) : (sizes t).sum + 1 = t.size := by
  induction t with
  | tip => rfl
  | join l r il _ => rw [sizes,List.sum_cons,size]; omega

theorem is_star (h : t.dep ≤ 1) : star (t.size-1) = t := by
  induction t with
  | tip => rfl
  | join l r ih _ =>
    rw [dep] at h
    cases r with
    | tip =>
      have := l.pos
      rw [size,size,show l.size+1-1=(l.size-1)+1 by omega,star,ih (by omega)]
    | join a b => rw [dep] at h; omega

theorem is_cluster (h : t.dep ≤ 2) : cluster (sizes t) = t := by
  induction t with
  | tip => rfl
  | join l r ih _ =>
    rw [dep] at h
    rw [sizes,cluster,ih (by omega),is_star (t:=r) (by omega)]
end MSVC.Five
