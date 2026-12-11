import FiveCenter

/- Relate the recursive diameter to the undirected Walk predicate of Main.
   A 1-Lipschitz integer labelling certifies a lower bound on walk length. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace MSVC.Five
open B
abbrev Label := Nat → Int
def Lip (es : List Edge) (f : Label) :=
  ∀ a b, (a,b) ∈ es → f a ≤ f b + 1 ∧ f b ≤ f a + 1

theorem walk_lip {e : List Edge} {f : Label} {a b k : Nat}
    (w : Walk e a b k) (h : Lip e f) :
    f a ≤ f b + k ∧ f b ≤ f a + k := by
  induction w with
  | here => simp
  | edge he => simpa using h _ _ he
  | rev _ ih => exact ih.symm
  | cat _ _ il ir => omega

def glue (j : Nat) (f g : Label) : Label := fun x => if x < j then f x else g x
variable {l r : MSVC.B} {i x : Nat} {f g : Label}
theorem left_at (h : x ∈ l.vs i) : glue (i+l.size) f g x = f x := by
  exact if_pos ((l.mem i x).mp h).2
theorem right_at (h : x ∈ r.vs (i+l.size)) : glue (i+l.size) f g x = g x := by
  exact if_neg (Nat.not_lt.mpr ((r.mem _ _).mp h).1)

theorem glue_lip (hl : Lip (l.es i) f) (hr : Lip (r.es (i+l.size)) g)
    (link : f i ≤ g (i+l.size)+1 ∧ g (i+l.size) ≤ f i+1) :
    Lip ((l.join r).es i) (glue (i+l.size) f g) := by
  intro a b h
  rw [es] at h
  rcases List.mem_cons.mp h with e|h
  · cases e; rw [left_at (l.fst i),right_at (l:=l) (r.fst _)]; exact link
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨ha,hb⟩ := (l.valid i).2 _ h
      rw [left_at (show a ∈ l.vs i from ha),left_at (show b ∈ l.vs i from hb)]
      exact hl _ _ h
    · obtain ⟨ha,hb⟩ := (r.valid _).2 _ h
      rw [right_at (l:=l) (show a ∈ r.vs (i+l.size) from ha),
          right_at (l:=l) (show b ∈ r.vs (i+l.size) from hb)]
      exact hr _ _ h

theorem high (t : MSVC.B) (i : Nat) :
    ∃ f : Label, Lip (t.es i) f ∧ f i = 0 ∧ ∃ x ∈ t.vs i, f x = t.dep := by
  induction t generalizing i with
  | tip => exact ⟨fun _ => 0,by simp [Lip,es],rfl,i,MSVC.B.tip.fst i,rfl⟩
  | join l r il ir =>
    obtain ⟨f,hf,zf,x,hx,ex⟩ := il i
    obtain ⟨g,hg,zg,y,hy,ey⟩ := ir (i+l.size)
    have gg : Lip (r.es (i+l.size)) (fun x => g x+1) := by
      intro a b he; have := hg _ _ he; dsimp; omega
    refine ⟨_,glue_lip hf gg (by omega),by rw [left_at (l.fst i),zf],?_⟩
    rw [vs,dep]
    by_cases d : r.dep+1 ≤ l.dep
    · exact ⟨x,List.mem_append.mpr (.inl hx),by rw [left_at hx,ex,Nat.max_eq_left d]⟩
    · refine ⟨y,List.mem_append.mpr (.inr hy),?_⟩
      rw [right_at (l:=l) hy]; omega

theorem wide (t : MSVC.B) (i : Nat) :
    ∃ f : Label, Lip (t.es i) f ∧ ∃ x ∈ t.vs i, ∃ y ∈ t.vs i, (span t : Int) ≤ f y-f x := by
  induction t generalizing i with
  | tip => exact ⟨fun _ => 0,by simp [Lip,es],i,MSVC.B.tip.fst _,i,MSVC.B.tip.fst _,by simp [span]⟩
  | join l r il ir =>
    rw [span,vs]
    by_cases a : max (span r) (l.dep+r.dep+1) ≤ span l
    · obtain ⟨f,hf,x,hx,y,hy,h⟩ := il i
      have g : Lip (r.es (i+l.size)) (fun _ => f i) := by intro _ _ _; dsimp; omega
      refine ⟨_,glue_lip hf g (by omega),x,List.mem_append.mpr (.inl hx),
        y,List.mem_append.mpr (.inl hy),?_⟩
      rw [left_at hx,left_at hy]; omega
    by_cases b : max (span l) (l.dep+r.dep+1) ≤ span r
    · obtain ⟨g,hg,x,hx,y,hy,h⟩ := ir (i+l.size)
      have f : Lip (l.es i) (fun _ => g (i+l.size)) := by intro _ _ _; dsimp; omega
      refine ⟨_,glue_lip f hg (by omega),x,List.mem_append.mpr (.inr hx),
        y,List.mem_append.mpr (.inr hy),?_⟩
      rw [right_at (l:=l) hx,right_at (l:=l) hy]; omega
    obtain ⟨f,hf,zf,x,hx,ex⟩ := high l i
    obtain ⟨g,hg,zg,y,hy,ey⟩ := high r (i+l.size)
    have ff : Lip (l.es i) (fun w => -f w) := by
      intro u v he; have := hf _ _ he; dsimp; omega
    have gg : Lip (r.es (i+l.size)) (fun w => g w+1) := by
      intro u v he; have := hg _ _ he; dsimp; omega
    refine ⟨_,glue_lip ff gg (by omega),x,List.mem_append.mpr (.inl hx),
      y,List.mem_append.mpr (.inr hy),?_⟩
    rw [left_at hx,right_at (l:=l) hy]; omega

def DiameterLE (t : MSVC.B) (d : Nat) :=
  ∀ u ∈ t.vs 0, ∀ v ∈ t.vs 0, ∃ k ≤ d, Walk (t.es 0) u v k

theorem span_le {t : MSVC.B} {d : Nat} (h : DiameterLE t d) : span t ≤ d := by
  obtain ⟨f,hf,x,hx,y,hy,le⟩ := wide t 0
  obtain ⟨k,hk,w⟩ := h x hx y hy
  have := walk_lip w hf
  omega

theorem walks (t : MSVC.B) (i : Nat) (u v : Nat) (hu : u ∈ t.vs i) (hv : v ∈ t.vs i) :
    ∃ k ≤ span t, Walk (t.es i) u v k := by
  induction t generalizing i u v with
  | tip =>
    simp [vs] at hu hv
    subst u; subst v; exact ⟨0,Nat.zero_le _,.here _⟩
  | join l r il ir =>
    rw [vs] at hu hv
    rw [es,span]
    have cross (x y : Nat) (a : x ∈ l.vs i) (b : y ∈ r.vs (i+l.size)) :
        ∃ k ≤ max (max (span l) (span r)) (l.dep+r.dep+1),
          Walk ((i,i+l.size)::(l.es i ++ r.es (i+l.size))) x y k := by
      obtain ⟨p,hp,wp⟩ := (l.rooted i).near _ a
      obtain ⟨q,hq,wq⟩ := (r.rooted _).near _ b
      refine ⟨p+1+q,by omega,Walk.cat (Walk.cat (wp.rev.lift ?_) (.edge List.mem_cons_self))
        (wq.lift ?_)⟩ <;> intro e he <;> simp [he]
    rcases List.mem_append.mp hu with a|a <;> rcases List.mem_append.mp hv with b|b
    · obtain ⟨k,hk,w⟩ := il i _ _ a b
      exact ⟨k,by omega,w.lift (by intro e he; simp [he])⟩
    · exact cross u v a b
    · obtain ⟨k,hk,w⟩ := cross v u b a
      exact ⟨k,hk,w.rev⟩
    · obtain ⟨k,hk,w⟩ := ir _ _ _ a b
      exact ⟨k,by omega,w.lift (by intro e he; simp [he])⟩

theorem diameter_iff (t : MSVC.B) (d : Nat) : DiameterLE t d ↔ span t ≤ d := by
  refine ⟨span_le,?_⟩
  intro h x hx y hy
  obtain ⟨k,le,w⟩ := walks t 0 x y hx hy
  exact ⟨k,by omega,w⟩
end MSVC.Five
