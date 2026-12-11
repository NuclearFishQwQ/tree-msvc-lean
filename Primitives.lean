import Machine
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
namespace MSVC.Cost
namespace Fast
variable {A X Y Z : Type} [Space A] [Space X] [Space Y] [Space Z]
  [Plain A] [Plain X] [Plain Y] [Plain Z]
variable {f : A → X} {g : A → Y}

theorem same : Fast (fun x : A => x) := op .id .var (fun _ => Nat.le_refl _)
theorem lit (a : X) : Fast (fun _ : A => a) := op (.lit _) (.const (wt a)) (fun _ => Nat.le_refl _)
theorem left {h : A → X × Y} (e : Fast h) : Fast (fun x => (h x).1) :=
  e.seq (op .left .var (by rintro ⟨x,y⟩; simp))
theorem right {h : A → X × Y} (e : Fast h) : Fast (fun x => (h x).2) :=
  e.seq (op .right .var (by rintro ⟨x,y⟩; simp))
theorem map {l : A → List X} {k : A → X → Y} (a : Fast l)
    (b : Fast (fun z : A × X => k z.1 z.2)) : Fast (fun x => (l x).map (k x)) :=
  (same.fork a).seq (each b)
theorem map' {l : A → List X} {k : X → Y} (a : Fast l)
    (b : Fast k) : Fast (fun x => (l x).map k) := (same.fork a).seq (each (same.right.seq b))
theorem app {l r : A → List X} (a : Fast l) (b : Fast r) : Fast (fun x => l x ++ r x) :=
  (a.fork b).seq (op .app .var (by rintro ⟨x,y⟩; simp))
theorem cons {l : A → List X} (a : Fast f) (b : Fast l) : Fast (fun x => f x :: l x) :=
  (a.fork b).seq (op .cons (.add .var (.const 1)) (by rintro ⟨x,y⟩; simp; omega))
theorem single (a : Fast f) : Fast (fun x => [f x]) := a.cons (lit [])
theorem len {l : A → List X} (a : Fast l) : Fast (fun x => (l x).length) :=
  a.seq (op .len .var (fun z => length_le z))
theorem flat {l : A → List (List X)} (a : Fast l) : Fast (fun x => (l x).flatten) := by
  apply a.seq; apply op .flat .var
  intro z; induction z with
  | nil => simp
  | cons z zs ih => rw [List.flatten_cons,wapp,wc]; omega
theorem zip {l : A → List X} {r : A → List Y} (a : Fast l) (b : Fast r) :
    Fast (fun x => (l x).zip (r x)) := by
  refine (a.fork b).seq (op .zip .var ?_); rintro ⟨x,y⟩
  simp only [wp]
  induction x generalizing y with
  | nil => simp
  | cons z zs ih =>
    cases y with
    | nil => simp
    | cons t ts => have := ih ts; change wt ((z,t)::zs.zip ts) ≤ _; rw [wc,wp,wc,wc]; omega

theorem range {n : A → Nat} (a : Fast n) : Fast (fun x => List.range (n x)) := by
  apply a.seq; apply op .range (.mul .var .var)
  intro z; simp only [wn]
  induction z with
  | zero => simp
  | succ z ih => rw [List.range_succ,wapp,wc,wn,wnil,Nat.succ_mul,Nat.mul_succ]; omega
theorem dup {n : A → Nat} (a : Fast n) (b : Fast f) :
    Fast (fun x => List.replicate (n x) (f x)) := by
  refine (a.fork b).seq (op .dup (.mul .var (.add .var (.const 1))) ?_)
  rintro ⟨n,y⟩; simp only [wp,wn]
  have e : wt (List.replicate n y) = n * (1+wt y) := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,wc,ih,Nat.succ_mul]; omega
  rw [e]; exact Nat.mul_le_mul (by omega) (by omega)
theorem enum {l : A → List X} (a : Fast l) : Fast (fun x => indexed (l x)) := by
  apply a.seq; apply op .enum (.add .var (.mul .var .var))
  intro z; induction z with
  | nil => simp [indexed]
  | cons x l ih =>
    have b := length_le l
    have e := Nat.mul_le_mul_right (wt l) (show wt l+1 ≤ 1+wt x+wt l by omega)
    have d := Nat.mul_le_mul_left (1+wt x+wt l) (show wt l ≤ 1+wt x+wt l by omega)
    rw [Nat.succ_mul] at e
    rw [indexed,wc,wc,wp,wn]; omega
theorem ns {l : A → L} (a : Fast l) : Fast (fun x => (l x).sum) := by
  apply a.seq; apply op .ns .var; intro z
  simp only [wn]; induction z <;> simp <;> omega
theorem isum {l : A → List Int} (a : Fast l) : Fast (fun x => (l x).sum) := by
  apply a.seq; apply op .isum .var; intro z
  simp only [wi]; induction z with
  | nil => simp
  | cons x xs ih => have := Int.natAbs_add_le x xs.sum; rw [List.sum_cons,wc,wi]; omega
theorem mx {l : A → L} (a : Fast l) : Fast (fun x => (l x).foldr Nat.max 1) := by
  apply a.seq; apply op .mx (.add .var (.const 1)); intro z
  simp only [wn]; induction z with
  | nil => simp
  | cons x xs ih => rw [List.foldr_cons,wc,wn]; apply Nat.max_le.mpr; constructor <;> omega

variable {a b : A → Nat} {u v : A → Int}
theorem plus (h : Fast a) (g : Fast b) : Fast (fun x => a x + b x) :=
  (h.fork g).seq (op .plus .var (by rintro ⟨x,y⟩; simp))
theorem minus (h : Fast a) (g : Fast b) : Fast (fun x => a x - b x) :=
  (h.fork g).seq (op .minus .var (by rintro ⟨x,y⟩; simp; omega))
theorem times (h : Fast a) (g : Fast b) : Fast (fun x => a x * b x) :=
  (h.fork g).seq (op .times (.mul .var .var) (by
    rintro ⟨x,y⟩; simp only [wp,wn]; exact Nat.mul_le_mul (by omega) (by omega)))
theorem int (h : Fast a) : Fast (fun x => (a x : Int)) :=
  h.seq (op .int .var (by intro x; simp))
theorem nat (h : Fast u) : Fast (fun x => (u x).toNat) :=
  h.seq (op .nat .var (by intro x; simp; omega))
theorem iadd (h : Fast u) (g : Fast v) : Fast (fun x => u x + v x) :=
  (h.fork g).seq (op .iadd .var (by rintro ⟨x,y⟩; exact Int.natAbs_add_le _ _))
theorem isub (h : Fast u) (g : Fast v) : Fast (fun x => u x - v x) :=
  (h.fork g).seq (op .isub .var (by rintro ⟨x,y⟩; exact Int.natAbs_sub_le _ _))
theorem imul (h : Fast u) (g : Fast v) : Fast (fun x => u x * v x) :=
  (h.fork g).seq (op .imul (.mul .var .var) (by
    rintro ⟨x,y⟩; simp only [wp,wi,Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)))
theorem le (h : Fast a) (g : Fast b) : Fast (fun x => decide (a x ≤ b x)) :=
  (h.fork g).seq (op .le (.const 1) (fun _ => Nat.le_refl _))
theorem eq (h : Fast a) (g : Fast b) : Fast (fun x => decide (a x = b x)) :=
  (h.fork g).seq (op .eq (.const 1) (fun _ => Nat.le_refl _))
theorem mux {p : A → Bool} {r s : A → X} (e : Fast p) (h : Fast r) (g : Fast s) :
    Fast (fun x => if p x then r x else s x) := by
  refine (e.fork (h.fork g)).seq (op .mux .var ?_)
  rintro ⟨q,x,y⟩; simp only [wp]; split <;> omega
theorem condLE {r s : A → X} (e : Fast a) (d : Fast b) (h : Fast r) (g : Fast s) :
    Fast (fun x => if a x ≤ b x then r x else s x) := by simpa using (e.le d).mux h g
theorem condEq {r s : A → X} (e : Fast a) (d : Fast b) (h : Fast r) (g : Fast s) :
    Fast (fun x => if a x = b x then r x else s x) := by simpa using (e.eq d).mux h g


theorem chain_bound (a : B) (l : List B) : (chain a l).size ≤ a.size + wt l := by
  unfold chain
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons,B.size,wc,wb]; omega

theorem chain_fast : Fast (fun x : B × List B => chain x.1 x.2) := by
  let step : B × B → B := fun q => B.join q.2 q.1
  have h : Fast step := (Fast.same.right.fork Fast.same.left).seq
    (op .node .var (by rintro ⟨l,r⟩; simp [B.size]))
  obtain ⟨c,p,rc,hp,hc⟩ := h
  refine ⟨_,_,.fold rc,((Poly.var.add (.const 1)).add
    (.mul .var (hp.add (.const 1)))).add .var,?_⟩
  rintro ⟨a,l⟩
  have bound : ∀ r : List B, wt r ≤ wt l →
      foldCost a step c r ≤ a.size + 1 + r.length * (p (a.size + wt l) + 1) := by
    intro r; induction r with
    | nil => simp [foldCost]
    | cons y r ih =>
      intro e; rw [wc,wb] at e
      have ih' := ih (by omega)
      have ht := chain_bound a r
      have hg := hc (y,chain a r)
      have hm := hp.mono (show wt (y,chain a r) ≤ a.size + wt l by rw [wp,wb,wb]; omega)
      rw [foldCost,List.length_cons,Nat.succ_mul]
      change foldCost a step c r + c (y,chain a r) + 1 ≤ _
      omega
  have hx := bound l (Nat.le_refl _)
  have hy := Nat.mul_le_mul_right (p (a.size+wt l)+1)
    (show l.length ≤ a.size + wt l by have := length_le l; omega)
  simp only [wp,wb]; have := chain_bound a l; omega
theorem joins {t : A → B} {l : A → List B} (h : Fast t) (g : Fast l) :
    Fast (fun x => chain (t x) (l x)) := (h.fork g).seq chain_fast
theorem width {t : A → B} (h : Fast t) : Fast (fun x => (t x).size) :=
  h.seq (op .width .var (fun _ => Nat.le_refl _))

theorem tree_fold {f : X × X → X} (z : X) (h : Fast f) {q : Nat → Nat} (hq : Poly q)
    (bd : ∀ t, wt (foldTree z f t) ≤ q t.size) : Fast (foldTree z f) := by
  obtain ⟨c,p,rc,hp,hc⟩ := h
  have hr := (hp.comp (hq.add hq)).add (.const 1)
  refine ⟨_,_,.descend z rc,
    ((Poly.var.mul (.const (wt z + 1))).add (Poly.var.mul hr)).add hq,?_⟩
  intro t
  let R := p (q t.size + q t.size) + 1
  have aux : ∀ s : B, s.size ≤ t.size →
      treeCost z f c s ≤ s.size * (wt z+1) + (s.size-1)*R := by
    intro s
    induction s with
    | tip => simp [treeCost,B.size]
    | join l r hl hr =>
      intro e; rw [B.size] at e
      have a := hl (by omega); have b := hr (by omega)
      have m1 := hq.mono (show l.size ≤ t.size by omega)
      have m2 := hq.mono (show r.size ≤ t.size by omega)
      have b1 := bd l; have b2 := bd r
      have mc := hp.mono (show wt (foldTree z f l,foldTree z f r) ≤ q t.size + q t.size by
        rw [wp]; omega)
      have cc := hc (foldTree z f l,foldTree z f r)
      have gl := l.pos; have gr := r.pos
      rw [treeCost,B.size,Nat.add_mul,show l.size+r.size-1 = l.size-1+(r.size-1)+1 by omega,
        Nat.succ_mul,Nat.add_mul]
      unfold R at *; omega
  have le := aux t (Nat.le_refl _)
  have := Nat.mul_le_mul_right R (Nat.sub_le t.size 1)
  exact Nat.add_le_add (Nat.le_trans le (Nat.add_le_add_left this _)) (bd t)

def bump (k : Nat) (e : Edge) : Edge := (k+e.1,k+e.2)
def merge (s : (Nat × List Edge) × (Nat × List Edge)) : Nat × List Edge :=
  (s.1.1+s.2.1,(0,s.1.1)::(s.1.2 ++ s.2.2.map (bump s.1.1)))
def seed : Nat × List Edge := (1,[])
theorem merge_fast : Fast merge := by
  have h := Fast.same (A := (Nat × List Edge) × (Nat × List Edge))
  have x := h.left.left; have y := h.right.left
  have z := Fast.same (A := ((Nat × List Edge) × (Nat × List Edge)) × Edge)
  have u := z.left.left.left
  have m := h.right.right.map (k := fun a : (Nat × List Edge) × (Nat × List Edge) => bump a.1.1)
    ((u.plus z.right.left).fork (u.plus z.right.right))
  exact (x.plus y).fork (((Fast.lit 0).fork x).cons (h.left.right.app m))
theorem bump_es (t : B) (i j : Nat) :
    (t.es i).map (bump j) = t.es (j+i) := by
  induction t generalizing i with
  | tip => rfl
  | join l r ih jh =>
    rw [B.es,List.map_cons,List.map_append,ih,jh,B.es]
    simp [bump,Nat.add_assoc]
theorem scan_eq (t : B) : foldTree seed merge t = (t.size,t.es 0) := by
  induction t with
  | tip => rfl
  | join l r a b => rw [foldTree,a,b,merge,B.size,B.es,bump_es]; simp

theorem scan_fast : Fast scan := by
  have bnd : ∀ t : B, wt (foldTree seed merge t) ≤
      t.size + t.size*(t.size+t.size+1) := by
    intro t
    rw [scan_eq,wp,wn]
    apply Nat.add_le_add_left
    suffices ∀ s : B, ∀ i, i+s.size ≤ t.size → wt (s.es i) ≤ (s.size-1)*(t.size+t.size+1) by
      exact Nat.le_trans (this t 0 (by omega)) (Nat.mul_le_mul_right _ (Nat.sub_le ..))
    intro s; induction s with
    | tip => simp [B.es]
    | join l r ih jh =>
      intro i e
      rw [B.size] at e
      have x := ih i (by omega); have y := jh (i+l.size) (by omega)
      have hl := l.pos; have hr := r.pos
      rw [B.es,wc,wp,wn,wn,wapp,B.size,
        show l.size+r.size-1 = l.size-1+(r.size-1)+1 by omega,Nat.succ_mul,Nat.add_mul]
      omega
  have h := tree_fold seed merge_fast
    (Poly.var.add (.mul .var (.add (.add .var .var) (.const 1)))) bnd
  have e : (fun t => (foldTree seed merge t).2) = scan := by funext t; rw [scan_eq]; rfl
  rw [← e]; exact h.right
theorem trace {t : A → B} (h : Fast t) : Fast (fun x => scan (t x)) := h.seq scan_fast
end Fast
end MSVC.Cost
