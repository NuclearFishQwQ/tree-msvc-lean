import FiveShape
/- Two linear sweeps. No search over pairs, sorting, or repeated countP
   calls in the executable code. Array cells are read only during a sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace MSVC.Five
variable {A B : L} {n i p q : Nat} {K : Int}

def fill (a : Array Nat) : L → Array Nat
  | [] => a
  | t::ts => fill (a.modify t (· + 1)) ts

def table (n : Nat) (A : L) := fill (Array.replicate (n+1) 0) A

theorem fill_get (a : Array Nat) (z : Nat) (h : a[i]? = some z) (A : L) :
    (fill a A)[i]? = some (z + A.count i) := by
  induction A generalizing a z with
  | nil => simp [fill,h]
  | cons t ts ih =>
    rw [fill]
    by_cases e : t = i
    · subst t
      rw [ih _ (z+1) (by simp [Array.getElem?_modify,h])]
      simp [List.count_cons]; omega
    · rw [ih _ z (by simp [Array.getElem?_modify,h,e])]
      simp [List.count_cons,e]

theorem lookup (h : i ≤ n) (A : L) :
    (table n A).getD i 0 = A.count i := by
  have init : (Array.replicate (n+1) 0)[i]? = some (0 : Nat) := by
    rw [Array.getElem?_replicate,if_pos (by omega)]
  rw [Array.getD_eq_getD_getElem?,table,fill_get _ 0 init,Nat.zero_add]; rfl

theorem count_step (A : L) (i : Nat) : cnt A (i+1) = cnt A i + A.count (i+1) := by
  induction A with
  | nil => simp [cnt]
  | cons t ts ih =>
    unfold cnt at *
    rw [List.countP_cons,List.countP_cons,List.count_cons,ih]
    simp only [decide_eq_true_eq,beq_iff_eq]
    split <;> split <;> split <;> omega

structure Pick where
  p : Nat
  q : Nat
  val : Int
deriving Repr, DecidableEq

def cheaper : Option Pick → Option Pick → Option Pick
  | none, v => v
  | u, none => u
  | some u, some v => if u.val ≤ v.val then some u else some v

def hit (o : Option Pick) (k : Int) := ∃ t, o = some t ∧ t.val ≤ k

theorem hit_min (a b : Option Pick) (k : Int) :
    hit (cheaper a b) k ↔ hit a k ∨ hit b k := by
  cases a <;> cases b <;> simp [cheaper,hit]
  split <;> simp <;> omega

theorem hit_map (a : Option Pick) (f : Pick → Pick) (c : Int)
    (h : ∀ u, (f u).val = u.val + c) (k : Int) :
    hit (a.map f) k ↔ hit a (k-c) := by
  cases a <;> simp [hit,h]; omega

structure State where
  ca : Nat := 0
  cb : Nat := 0
  e : Int := 0
  m : Int := 0
  l : Int := 0
  left : Option Pick := none
  pair : Option Pick := none
deriving Repr

def start (p : Nat) (s : State) :=
  cheaper s.left (if p = s.ca then some ⟨p,0,s.e-s.m⟩ else none)

def finish (q : Nat) (d : Int) (u : Pick) : Pick := ⟨u.p,q,u.val+d⟩
def step (a b i da db : Nat) (s : State) : State :=
  let ca := s.ca + da
  let cb := s.cb + db
  let e := s.e + quad (((a : Int)-ca+1) + ((b : Int)-cb+1))
  let m := s.m + quad (((a : Int)-s.ca) + ((b : Int)-cb+1))
  let l := s.l + quad (((a : Int)-s.ca) + ((b : Int)-s.cb))
  let left := start i s
  let pair := cheaper s.pair
    (if i+1 = cb+1 then left.map (finish (i+1) (m-l)) else none)
  ⟨ca,cb,e,m,l,left,pair⟩

def sweep (a b : Nat) (ha hb : Array Nat) : Nat → State
  | 0 => {}
  | i+1 => step a b i (ha.getD (i+1) 0) (hb.getD (i+1) 0) (sweep a b ha hb i)

def prefixCost (A B : L) (p : Nat) := T p (early A B) - T p (mid A B)
def suffixCost (A B : L) (q : Nat) := T q (mid A B) - T q (late A B)

def LeftOK (A B : L) (i : Nat) (w : Pick) :=
  w.p < i ∧ fixedAt A 0 w.p ∧ w.val = prefixCost A B w.p

def PairOK (A B : L) (i : Nat) (w : Pick) :=
  w.p < w.q ∧ w.q ≤ i ∧ fixedAt A 0 w.p ∧ fixedAt B 1 w.q ∧
    w.val = prefixCost A B w.p + suffixCost A B w.q

def Best (o : Option Pick) (P : Pick → Prop) :=
  (∀ w, o = some w → P w) ∧ (∀ w, P w → hit o w.val)

theorem choose_mem (a b : Option Pick) (w : Pick) (h : cheaper a b = some w) :
    a = some w ∨ b = some w := by
  cases a <;> cases b <;> simp [cheaper] at *
  all_goals first | assumption | (split at h <;> simp_all)

structure Inv (A B : L) (i : Nat) (s : State) : Prop where
  ca : s.ca = cnt A i
  cb : s.cb = cnt B i
  e : s.e = T i (early A B)
  m : s.m = T i (mid A B)
  l : s.l = T i (late A B)
  left : Best s.left (LeftOK A B i)
  pair : Best s.pair (PairOK A B i)

theorem start_ok {s : State} (h : Inv A B i s) :
    Best (start i s) (LeftOK A B (i+1)) := by
  have val : s.e-s.m = prefixCost A B i := by rw [h.e,h.m]; rfl
  have valA : s.ca = cnt A i := h.ca
  unfold start
  constructor
  · intro w hw
    rcases choose_mem _ _ _ hw with l|r
    · obtain ⟨lt,f,g⟩ := h.left.1 _ l
      exact ⟨by omega,f,g⟩
    · split at r
      · rename_i cond; cases r; exact ⟨by simp,by simp [fixedAt]; omega,val⟩
      · contradiction
  · rintro w ⟨lt,f,g⟩
    rw [hit_min]
    by_cases e : w.p = i
    · right
      rw [e] at g f
      have : i = s.ca := by unfold fixedAt at f; omega
      rw [if_pos this]; exact ⟨_,rfl,by simp [val,g]⟩
    · exact .inl (h.left.2 w ⟨by omega,f,g⟩)

theorem pair_ok {s : State} (h : Inv A B i s) :
    Best (cheaper s.pair (if i+1 = cnt B (i+1)+1 then
        (start i s).map (finish (i+1) (suffixCost A B (i+1))) else none))
      (PairOK A B (i+1)) := by
  have H := start_ok h
  constructor
  · intro w hw
    rcases choose_mem _ _ _ hw with l|r
    · obtain ⟨lt,le,f,g,e⟩ := h.pair.1 _ l
      exact ⟨lt,by omega,f,g,e⟩
    · split at r
      · rename_i cond
        cases hu : start i s with
        | none => simp [hu] at r
        | some u =>
          rw [hu] at r; cases r
          obtain ⟨lt,f,g⟩ := H.1 _ hu
          exact ⟨lt,Nat.le_refl _,f,cond,by simp [finish,g]⟩
      · contradiction
  · rintro w ⟨lt,le,f,g,e⟩
    rw [hit_min]
    by_cases eq : w.q = i+1
    · right
      rw [eq] at g e lt
      change i+1 = cnt B (i+1)+1 at g
      rw [if_pos g,hit_map _ _ (suffixCost A B (i+1)) (fun _ => rfl)]
      rw [e,Int.add_sub_cancel]
      exact H.2 ⟨w.p,0,prefixCost A B w.p⟩ ⟨lt,f,rfl⟩
    · exact .inl (h.pair.2 w ⟨lt,by omega,f,g,e⟩)


theorem sweep_inv (ha : Pos A) (hb : Pos B) (le : i ≤ n) :
    Inv A B i (sweep A.length B.length (table n A) (table n B) i) := by
  induction i with
  | zero =>
    have z (xs : L) (h : Pos xs) : cnt xs 0 = 0 := by
      apply List.countP_eq_zero.mpr
      intro a e; have := h a e; simp; omega
    constructor
    · exact (z A ha).symm
    · exact (z B hb).symm
    · rfl
    · rfl
    · rfl
    · simp [sweep,Best,LeftOK]
    · simp [sweep,Best,PairOK]; intro w; omega
  | succ i ih =>
    have h := ih (by omega)
    rw [sweep,lookup le,lookup le]
    constructor
    · simp only [step,h.ca,count_step]
    · simp only [step,h.cb,count_step]
    · simp only [step,h.e,h.ca,h.cb,count_step,T,early]
    · simp only [step,h.m,h.ca,h.cb,count_step,T,mid,Nat.add_sub_cancel]
    · simp only [step,h.l,h.ca,h.cb,T,late,Nat.add_sub_cancel]
    · exact start_ok h
    · have r := pair_ok h
      simp only [suffixCost,T,mid,late,count_step,Nat.add_sub_cancel] at r
      simp only [step,h.ca,h.cb,h.m,h.l]
      exact r

def total (s : State) := s.pair.map (fun w => { w with val := w.val + s.l })
def Result (A B : L) (n : Nat) (w : Pick) :=
  w.p < w.q ∧ w.q ≤ n ∧ fixedAt A 0 w.p ∧ fixedAt B 1 w.q ∧
  w.val = price A B n w.p w.q

theorem total_ok {s : State} (h : Inv A B n s) : Best (total s) (Result A B n) := by
  unfold total
  constructor
  · intro w hw
    cases e : s.pair with
    | none => simp [e] at hw
    | some a =>
      rw [e] at hw; cases hw
      obtain ⟨lt,le,f,g,eq⟩ := h.pair.1 _ e
      exact ⟨lt,le,f,g,by simp [h.l,eq,price,prefixCost,suffixCost]⟩
  · rintro w ⟨lt,le,f,g,eq⟩
    rw [hit_map _ _ s.l (fun _ => rfl),eq,h.l]
    unfold price
    rw [Int.add_sub_cancel]
    exact h.pair.2 ⟨w.p,w.q,prefixCost A B w.p + suffixCost A B w.q⟩ ⟨lt,le,f,g,rfl⟩

theorem best_hit {o : Option Pick} (h : Best o (Result A B n)) :
    hit o K ↔ Candidate A B n K := by
  constructor
  · rintro ⟨w,e,le⟩
    obtain ⟨l,r,f,g,v⟩ := h.1 w e
    exact ⟨_,_,l,r,f,g,by omega⟩
  · rintro ⟨p,q,l,r,f,g,v⟩
    obtain ⟨w,e,le⟩ := h.2 ⟨p,q,price A B n p q⟩ ⟨l,r,f,g,rfl⟩
    exact ⟨w,e,Int.le_trans le v⟩

def solve5 (A B : L) :=
  let n := bound A B
  let a := table n A
  let b := table n B
  let l := total (sweep A.length B.length a b n)
  let r := total (sweep B.length A.length b a n)
  cheaper l (r.map fun w => ⟨w.q,w.p,w.val⟩)

theorem solve5_iff (ha : Pos A) (hb : Pos B) :
    hit (solve5 A B) K ↔ GraphYes ((tree5 A B).vs 0) ((tree5 A B).es 0) K := by
  change _ ↔ yes (tree5 A B) K
  unfold solve5
  simp only [hit_min,hit_map _ (fun w => (⟨w.q,w.p,w.val⟩ : Pick)) 0 (fun _ => by simp),Int.sub_zero]
  rw [best_hit (total_ok (sweep_inv ha hb (Nat.le_refl _))),
    best_hit (total_ok (sweep_inv hb ha (Nat.le_refl _))),candidates ha hb]


-- The retained indices themselves are valid, not just their objective value.
def Witness (A B : L) (w : Pick) :=
  Result A B (bound A B) w ∨ Result B A (bound A B) ⟨w.q,w.p,w.val⟩

theorem witness (ha : Pos A) (hb : Pos B) {w : Pick}
    (h : solve5 A B = some w) : Witness A B w := by
  let n := bound A B
  have s := total_ok (sweep_inv ha hb (Nat.le_refl n))
  have t := total_ok (sweep_inv hb ha (Nat.le_refl n))
  unfold solve5 at h
  rcases choose_mem _ _ w h with hl|hr
  · exact .inl (s.1 _ hl)
  · right
    cases e : total (sweep B.length A.length (table n B) (table n A) n) with
    | none => unfold n at e; rw [e] at hr; contradiction
    | some b =>
      have good := t.1 b e
      unfold n at e; rw [e] at hr; cases hr; exact good

end MSVC.Five
