/-
  树上 MSVC 归约的核心证明  |  Lean 4.19.0  |  仅依赖标准库

  阅读建议
  1. 先看文件末尾的 Demo.yes 和 Demo.no。用它们观察输入如何改变答案。
  2. 回到 normalized_iff。这条定理没有假设任何图上的最优性结论。
  3. 看 gap 和 strict_partial。前者负责配方，后者迫使每一组全选或全不选。
  4. 最后看 graph_reduction。它的 Realizes 前提由 Gadget.lean 的 realizes_tree 证明。

  单文件检查命令  lean -t 0 -DwarningAsError=true Proof.lean
  Lean 4.19.0, standard library only.
  A machine-checked reduction at the level of normalized degree profiles.
  The graph construction and complexity results are in the subsequent modules.
-/
import Std

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace MSVC

-- All finite sums below are integer valued. Rows of a Ferrers diagram start at 1.
abbrev Vec := Nat → Int

-- S 对列表求和。T n f 是 f(1) 到 f(n) 之和。全部使用整数，避免自然数减法截断。
def S {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

variable {α : Type} {xs ys : List α} {n m : Nat}
@[simp] theorem s_nil (f : α → Int) : S [] f = 0 := rfl
@[simp] theorem s_cons (a : α) (l : List α) (f : α → Int) :
    S (a :: l) f = f a + S l f := by simp [S]
@[simp] theorem s_append (l r : List α) (f : α → Int) :
    S (l ++ r) f = S l f + S r f := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, s_cons, s_cons, ih, Int.add_assoc]
theorem s_perm (h : xs.Perm ys) (f : α → Int) : S xs f = S ys f  := by
  induction h with
  | nil => rfl
  | cons a h ih => rw [s_cons, s_cons, ih]
  | swap a b l => simp only [s_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂
theorem s_congr {f g : α → Int} (h : ∀ a ∈ xs, f a = g a) :
    S xs f = S xs g := by unfold S; rw [List.map_congr_left h]
theorem s_const (l : List α) (a : Int) : S l (fun _ => a) = (l.length : Int) * a := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [s_cons, ih, List.length_cons, Int.natCast_add,
      Int.natCast_one, Int.add_mul, Int.one_mul]; omega
theorem s_add (l : List α) (f g : α → Int) :
    S l (fun a => f a + g a) = S l f + S l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [s_cons, ih]; omega
theorem s_sub (l : List α) (f g : α → Int) :
    S l (fun a => f a - g a) = S l f - S l g := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [s_cons, ih]; omega
theorem s_scale (l : List α) (c : Int) (f : α → Int) :
    S l (fun a => c * f a) = c * S l f := by
  induction l with
  | nil => simp
  | cons x l ih => rw [s_cons, ih, s_cons, Int.mul_add]
theorem s_le {f g : α → Int} (h : ∀ a ∈ xs, f a ≤ g a) : S xs f ≤ S xs g := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have := h a (by simp)
    have := ih (fun b hb => h b (by simp [hb]))
    simp only [s_cons]; omega
theorem s_repl (k : Nat) (a : α) (f : α → Int) :
    S (List.replicate k a) f = (k : Int) * f a := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, s_cons, ih]; simp [Int.add_mul]; omega

def T : Nat → Vec → Int
  | 0, _ => 0
  | k+1, f => T k f + f (k+1)
def one : Vec := fun _ => 1
def idx : Vec := fun i => i
def point (i : Nat) : Vec := fun j => if i = j then 1 else 0
def tri (r : Nat) : Int := (r : Int) * (r + (1 : Int))

theorem t_one (r : Nat) : T r one = (r : Int) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [T, ih]; simp [one]
theorem t_idx (r : Nat) : 2 * T r idx = tri r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [T, Int.mul_add, ih]
    simp only [tri, idx, Int.natCast_add, Int.natCast_one, Int.add_mul,
      Int.mul_add, Int.one_mul, Int.mul_one]
    omega
theorem t_add (r : Nat) (f g : Vec) :
    T r (fun i => f i + g i) = T r f + T r g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [T, ih, T, T]; omega
theorem t_sub (r : Nat) (f g : Vec) :
    T r (fun i => f i - g i) = T r f - T r g := by
  induction r with
  | zero => rfl
  | succ r ih => rw [T, ih, T, T]; omega
theorem t_scale (r : Nat) (c : Int) (f : Vec) :
    T r (fun i => c * f i) = c * T r f := by
  induction r with
  | zero => simp [T]
  | succ r ih => rw [T, ih, T, Int.mul_add]
theorem t_congr {f g : Vec} (h : ∀ i, 1 ≤ i → i ≤ n → f i = g i) :
    T n f = T n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [T, T, ih (fun i hi hj => h i hi (by omega)), h _ (by omega) (by omega)]
theorem t_point (r i : Nat) : T r (point i) = if 1 ≤ i ∧ i ≤ r then 1 else 0 := by
  induction r with
  | zero => simp [T]; split <;> omega
  | succ r ih => rw [T, ih]; unfold point; split <;> split <;> split <;> omega

-- Rows may have varying lengths. Unused slots are filled by the neutral label p.
-- 元素 i ∈ {1,...,m} 用标签 m+1+i 表示。补充标签为 p，镜像标签为 D+1-t。
def p (m : Nat) := 2*m + 2
def D (m : Nat) := 2*p m
def mirror (m t : Nat) := D m + 1 - t
def label (m t : Nat) : Prop := m+2 ≤ t ∧ t < p m
structure Row (m : Nat) where
  tags : List Nat
  size : tags.length ≤ p m
  ok : ∀ t ∈ tags, label m t

def low (a : Row m) := a.tags ++ List.replicate (p m - a.tags.length) (p m)
def params (a : Row m) := low a ++ (low a).map (mirror m)
def pair (m : Nat) (f : Vec) (t : Nat) := f t + f (mirror m t)
def fill (m : Nat) (f : Vec) : Int := (p m : Int) * pair m f (p m)
-- 每个标签替换掉一对填充参数，故相对贡献要减掉这对填充参数。
def adjusted (m : Nat) (f : Vec) (t : Nat) := pair m f t - pair m f (p m)

theorem low_len (_hm : 1 ≤ m) (a : Row m) : (low a).length = p m := by
  have := a.size; simp [low]; omega
theorem params_len (hm : 1 ≤ m) (a : Row m) : (params a).length = D m := by
  simp [params, low_len hm, D]; omega
theorem low_ok (a : Row m) {t : Nat} (h : t ∈ low a) : m+2 ≤ t ∧ t ≤ p m := by
  rcases List.mem_append.mp h with ha | hb
  · have := a.ok t ha; unfold label at this; omega
  · have : t = p m := (List.mem_replicate.mp hb).2
    unfold p at *; omega
theorem params_ok (a : Row m) {t : Nat} (h : t ∈ params a) :
    m+2 ≤ t ∧ t ≤ 3*m+3 := by
  rcases List.mem_append.mp h with ha | hb
  · have := low_ok a ha; unfold p at *; omega
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
    have := low_ok a hu; unfold mirror D p at *; omega

theorem paired (a : Row m) (f : Vec) :
    S (params a) f = S (low a) (pair m f) := by
  rw [params, s_append]; unfold pair; rw [s_add]
  simp [S, List.map_map, Function.comp_def]
theorem params_split (a : Row m) (f : Vec) :
    S (params a) f = S a.tags (adjusted m f) + fill m f := by
  unfold adjusted fill
  rw [paired, low, s_append, s_repl, s_sub, s_const]
  have h := a.size
  rw [show ((p m - a.tags.length : Nat) : Int) = (p m : Int) - a.tags.length by omega, Int.sub_mul]
  omega
theorem params_idx (hm : 1 ≤ m) (a : Row m) : S (params a) idx = T (D m) idx := by
  rw [paired]
  have e : S (low a) (pair m idx) = S (low a) (fun _ => (D m : Int) + 1) := by
    apply s_congr; intro t ht; have := low_ok a ht
    unfold pair idx mirror D at *; omega
  rw [e, s_const, low_len hm]
  have := t_idx (D m)
  unfold tri D at *
  simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl] at *
  rw [Int.mul_assoc] at this
  omega

-- Every arbitrary orientation of the D centre edges is a split into two lists.
-- moved 和 kept 是实际参数的一个多重集划分。legal 允许任意部分反向。
structure Move (m : Nat) where
  row : Row m
  moved : List Nat
  kept : List Nat
  legal : (moved ++ kept).Perm (params row)

-- 对测试函数 f，反向 r 条边给中心增加前 r 层，再从每个相应儿子扣掉第 t 层。
-- 取 f = idx 得到辅助量 W 的变化，取 f = point i 得到第 i 层点数的变化。
def gain (a : Move m) (f : Vec) := T a.moved.length f - S a.moved f
def Extreme (a : Move m) := a.moved = [] ∨ a.kept = []
def moves (l : List (Move m)) (f : Vec) := S l (fun a => gain a f)

theorem moved_len (hm : 1 ≤ m) (a : Move m) :
    a.moved.length + a.kept.length = D m := by
  simpa [params_len hm] using a.legal.length_eq
theorem move_bounds (a : Move m) {l : List Nat} (h : l = a.moved ∨ l = a.kept) :
    (l.length : Int) * ((m : Int)+2) ≤ S l idx ∧
    S l idx ≤ (l.length : Int) * (3*(m : Int)+3) := by
  have b : ∀ t ∈ l, m+2 ≤ t ∧ t ≤ 3*m+3 := by
    intro t ht; apply params_ok a.row; apply a.legal.mem_iff.mp
    rcases h with rfl | rfl <;> simp [ht]
  rw [← s_const, ← s_const l (3*(m : Int)+3)]
  constructor
  · apply s_le; intro t ht; have := b t ht; unfold idx; omega
  · apply s_le; intro t ht; have := b t ht; unfold idx; omega

-- 核心局部不等式。只要两边都非空，W 就严格下降。第二个分支从全选状态倒推。
theorem strict_partial (hm : 1 ≤ m) (a : Move m)
    (hu : a.moved ≠ []) (hv : a.kept ≠ []) : gain a idx < 0 := by
  have len := moved_len hm a
  have u : 0 < a.moved.length := List.length_pos_iff.mpr hu
  have v : 0 < a.kept.length := List.length_pos_iff.mpr hv
  have t := t_idx a.moved.length
  unfold gain
  by_cases h : a.moved.length ≤ p m
  · have lo := (move_bounds a (Or.inl rfl)).1
    have lt := Int.mul_lt_mul_of_pos_left
      (show (a.moved.length : Int) + 1 < ((m : Int)+2) + (m+2) by unfold p at h; omega)
      (show (0 : Int) < a.moved.length by omega)
    rw [Int.mul_add _ ((m : Int)+2)] at lt
    unfold tri at t; omega
  · have hi := (move_bounds a (Or.inr rfl)).2
    have e := s_perm a.legal idx
    rw [s_append, params_idx hm] at e
    have tt := t_idx (D m)
    have lt := Int.mul_lt_mul_of_pos_left
      (show (3*(m : Int)+3) + (3*m+3) < (D m : Int) + a.moved.length + 1 by
        unfold D p at *; omega)
      (show (0 : Int) < a.kept.length by omega)
    rw [Int.mul_add _ (3*(m : Int)+3)] at lt
    have ident : tri (D m) - tri a.moved.length =
        (a.kept.length : Int) * ((D m : Int) + a.moved.length + 1) := by
      rw [← len]
      simp only [tri, Int.natCast_add, Int.mul_add, Int.add_mul, Int.mul_one,
        Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    omega

theorem extreme_gain (hm : 1 ≤ m) (a : Move m) :
    gain a idx ≤ 0 ∧ (gain a idx = 0 ↔ Extreme a) := by
  by_cases u : a.moved = []
  · simp [gain, u, T, Extreme]
  by_cases v : a.kept = []
  · have e := s_perm a.legal idx
    have len := moved_len hm a
    rw [v, List.append_nil, params_idx hm] at e
    simp [v] at len
    simp [gain, len, e, Extreme, v]
  have := strict_partial hm a u v
  simp [Extreme, u, v]; omega

theorem all_extreme (hm : 1 ≤ m) (l : List (Move m)) :
    moves l idx ≤ 0 ∧ (moves l idx = 0 ↔ ∀ a ∈ l, Extreme a) := by
  induction l with
  | nil => simp [moves]
  | cons a l ih =>
    obtain ⟨e, he⟩ := extreme_gain hm a
    simp only [moves, s_cons, List.forall_mem_cons] at ih ⊢
    rw [← he, ← ih.2]; omega

-- The universe is shifted into [m+2,2m+1]. A list of tags is treated as a
-- multiset by testing it against all integer functions (including point masses).
-- 允许行长不同和重复标签。X3C 的普通定义与对应关系见 Triples.lean。
structure Instance (m : Nat) where
  pos : 1 ≤ m
  q : Nat
  U : List Nat
  labels : ∀ t ∈ U, label m t
  rows : List (Row m)

def evalTags (l : List (Row m)) (f : Vec) := S l (fun a => S a.tags f)
-- 任意测试函数的和相等就能识别多重集。取各标签的指示函数即可分别读出重数。
def Cover (I : Instance m) : Prop :=
  ∃ l : List (Row m), l.Sublist I.rows ∧ l.length = I.q ∧ ∀ f, evalTags l f = S I.U f

-- 目标变化只使用 q 和全集。这里没有读取或假定某个精确覆盖方案。
def target (I : Instance m) (f : Vec) : Int :=
  I.q * (T (D m) f - fill m f) - S I.U (adjusted m f)

def chosen : List (Move m) → List (Row m)
  | [] => []
  | a :: l => if a.moved.isEmpty then chosen l else a.row :: chosen l

theorem sub_chosen (l : List (Move m)) : (chosen l).Sublist (l.map Move.row) := by
  induction l with
  | nil => exact .slnil
  | cons a l ih =>
    rw [chosen, List.map_cons]; split
    · exact .cons _ ih
    · exact .cons₂ _ ih

theorem realize {r l : List (Row m)} (h : r.Sublist l) (hm : 1 ≤ m) :
    ∃ z : List (Move m), z.map Move.row = l ∧ chosen z = r ∧ ∀ a ∈ z, Extreme a := by
  induction h with
  | slnil => exact ⟨[], rfl, rfl, by simp⟩
  | @cons r l a h ih =>
    obtain ⟨z, hz, he, hx⟩ := ih
    let b : Move m := ⟨a, [], params a, List.Perm.refl _⟩
    exact ⟨b :: z, by simp [b, hz], by simp [chosen, b, he],
      List.forall_mem_cons.mpr ⟨Or.inl rfl, hx⟩⟩
  | @cons₂ r l a h ih =>
    obtain ⟨z, hz, he, hx⟩ := ih
    let b : Move m := ⟨a, params a, [], by rw [List.append_nil]⟩
    have ne : (params a).isEmpty = false := by
      have le := params_len hm a
      cases e : params a with
      | nil => rw [e] at le; simp [D, p] at le; omega
      | cons => rfl
    exact ⟨b :: z, by simp [b, hz], by simp [chosen, b, he, ne],
      List.forall_mem_cons.mpr ⟨Or.inr rfl, hx⟩⟩

theorem selected_formula (hm : 1 ≤ m) (l : List (Move m))
    (h : ∀ a ∈ l, Extreme a) (f : Vec) :
    moves l f = ((chosen l).length : Int) * (T (D m) f - fill m f) -
      evalTags (chosen l) (adjusted m f) := by
  induction l with
  | nil => simp [chosen, moves, evalTags]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.forall_mem_cons.mp h
    have step : moves (a :: l) f = gain a f + moves l f := s_cons _ _ _
    rw [step, ih hl, chosen]
    rcases ha with u | v
    · simp [gain, u, T]
    · have len := moved_len hm a
      simp [v] at len
      have ne : a.moved.isEmpty = false := by
        cases e : a.moved with
        | nil => rw [e] at len; simp [D, p] at len; omega
        | cons => rfl
      have e := s_perm a.legal f
      rw [v, List.append_nil, params_split] at e
      simp only [ne, Bool.false_eq_true, ↓reduceIte, gain, len, e, evalTags, s_cons,
        List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      omega

-- Two invariants of the desired profile: zero change in area and in moment.
theorem target_invariant (I : Instance m) (f : Vec) (c : Int)
    (hp : ∀ t, m+2 ≤ t → t ≤ p m → pair m f t = c)
    (ht : T (D m) f = (p m : Int) * c) : target I f = 0 := by
  have hU : S I.U (adjusted m f) = S I.U (fun _ => 0) := by
    apply s_congr; intro t h; have := I.labels t h
    rw [adjusted,hp t this.1 (Nat.le_of_lt this.2),hp _ (by unfold p; omega) (by omega)]
    omega
  rw [target, ht, fill, hp _ (by unfold p; omega) (by omega), hU, s_const]
  simp

theorem target_one (I : Instance m) : target I one = 0 := by
  apply target_invariant I one 2
  · intros; rfl
  · rw [t_one]; unfold D; omega
theorem target_idx (I : Instance m) : target I idx = 0 := by
  apply target_invariant I idx ((D m : Int)+1)
  · intro t hl hu; unfold pair idx mirror D; omega
  · have e := t_idx (D m)
    unfold tri D at *
    simp only [Int.natCast_mul, show ((2 : Nat) : Int) = 2 from rfl, show ((3 : Nat) : Int) = 3 from rfl] at *
    rw [Int.mul_assoc] at e; omega

theorem moves_one (l : List (Move m)) : moves l one = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change gain a one + moves l one = 0
    rw [ih, gain, t_one]
    unfold one; rw [s_const]; simp

-- Pair a profile with any test vector. This avoids assuming a formula for the
-- sum of the squares or the first moment of the actual change.
-- 把各层的变化重新加权求和。Dual n A 表示 A 完全由前 n 个坐标决定，且按权线性求和。
def Dual (n : Nat) (A : Vec → Int) :=
  ∀ f : Vec, T n (fun i => A (point i) * f i) = A f

theorem dual_sub {A B : Vec → Int} (a : Dual n A) (b : Dual n B) :
    Dual n (fun f => A f - B f) := by
  intro f; simp only [Int.sub_mul, t_sub, a f, b f]
theorem dual_add {A B : Vec → Int} (a : Dual n A) (b : Dual n B) :
    Dual n (fun f => A f + B f) := by
  intro f; simp only [Int.add_mul, t_add, a f, b f]
theorem dual_scale {A : Vec → Int} (c : Int) (a : Dual n A) :
    Dual n (fun f => c * A f) := by
  intro f
  simp only [Int.mul_assoc, t_scale, a f]

theorem dual_eval {j : Nat} (lo : 1 ≤ j) (hi : j ≤ n) :
    Dual n (fun f => f j) := by
  intro f
  induction n with
  | zero => omega
  | succ n ih =>
    rw [T]
    by_cases h : j = n+1
    · subst j
      have z : T n (fun i => point i (n+1) * f i) = T n (fun _ => (0 : Int) * 1) := by
        apply t_congr; intro i _ hi; simp [point, show i ≠ n+1 by omega]
      rw [z, t_scale]; simp [point]
    · rw [ih (by omega)]; simp [point, Ne.symm h]

theorem dual_sum (l : List α) (a : α → Vec → Int)
    (h : ∀ t ∈ l, Dual n (a t)) : Dual n (fun f => S l (fun t => a t f)) := by
  induction l with
  | nil =>
    intro f
    simp only [s_nil]; rw [t_scale]; simp
  | cons x l ih =>
    simp only [s_cons]
    exact dual_add (h x (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem dual_T {r : Nat} (h : r ≤ n) : Dual n (T r) := by
  induction r with
  | zero => intro f; simp only [T]; rw [t_scale]; simp
  | succ r ih => exact dual_add (ih (by omega)) (dual_eval (by omega : 1 ≤ r+1) h)

theorem dual_moves (hm : 1 ≤ m) (l : List (Move m)) : Dual (D m) (moves l) := by
  apply dual_sum l gain; intro a _
  apply dual_sub (dual_T (show a.moved.length ≤ D m by have := moved_len hm a; omega))
  apply dual_sum a.moved (fun t f => f t)
  intro t ht
  have b := params_ok a.row (a.legal.mem_iff.mp (List.mem_append_left a.kept ht))
  exact dual_eval (by omega) (by unfold D p; omega)

theorem dual_pair {t : Nat} (lo : 1 ≤ t) (hi : t ≤ p m) :
    Dual (D m) (fun f => pair m f t) := by
  apply dual_add (dual_eval lo (by unfold D; omega))
  apply dual_eval <;> unfold mirror D <;> omega

theorem dual_target (I : Instance m) : Dual (D m) (target I) := by
  unfold target fill
  apply dual_sub
  · apply dual_scale; apply dual_sub (dual_T (by omega))
    exact dual_scale _ (dual_pair (by unfold p; omega) (by omega))
  · apply dual_sum I.U (fun t f => adjusted m f t)
    intro t ht; have h := I.labels t ht; unfold label at h
    exact dual_sub (dual_pair (by omega) (by omega)) (dual_pair (by unfold p; omega) (by omega))

-- Read back the number of sets from row 1, then read each element from its
-- own low label. The mirrored labels and the filler do not interfere.
def restrictTag (m : Nat) (g : Vec) : Vec :=
  fun i => if m+2 ≤ i ∧ i < p m then g i else 0

theorem tag_pair (g : Vec) {t : Nat} (ht : label m t) :
    adjusted m (restrictTag m g) t = g t := by
  have h : ¬ (m+2 ≤ mirror m t ∧ mirror m t < p m) := by
    unfold label at ht; unfold mirror D; omega
  unfold label at ht
  have h' : ¬ (m+2 ≤ mirror m (p m) ∧ mirror m (p m) < p m) := by unfold mirror D; omega
  simp [adjusted, pair, restrictTag, ht, h, h']
theorem tag_one {t : Nat} (lo : m+2 ≤ t) (hi : t ≤ p m) : pair m (point 1) t = 0 := by
  have h : 1 ≠ mirror m t := by unfold mirror D p at *; omega
  simp [pair, point, h, show 1 ≠ t by omega]
theorem read_count (I : Instance m) (r : List (Row m))
    (h : ∀ f, (r.length : Int) * (T (D m) f - fill m f) -
      evalTags r (adjusted m f) = target I f) : r.length = I.q := by
  have zero : ∀ l : List Nat, (∀ t ∈ l, label m t) → S l (adjusted m (point 1)) = 0 := by
    intro l hl
    have e : S l (adjusted m (point 1)) = S l (fun _ => 0) := by
      apply s_congr; intro t ht
      rw [adjusted, tag_one (hl t ht).1 (Nat.le_of_lt (hl t ht).2), tag_one (by unfold p; omega) (by omega)]; rfl
    rw [e, s_const]; simp
  have e : evalTags r (adjusted m (point 1)) = 0 := by
    unfold evalTags
    rw [s_congr (g := fun _ => 0) (fun a _ => zero a.tags a.ok), s_const]; simp
  have u := h (point 1)
  have hd : 1 ≤ D m := by unfold D p; omega
  rw [target, t_point, if_pos ⟨by omega, hd⟩, e, zero I.U I.labels,
      fill, tag_one (by unfold p; omega) (by omega)] at u
  simp at u; omega

theorem read_tags (I : Instance m) (r : List (Row m))
    (h : ∀ f, (r.length : Int) * (T (D m) f - fill m f) -
      evalTags r (adjusted m f) = target I f) : ∀ g, evalTags r g = S I.U g := by
  intro g
  have e := h (restrictTag m g)
  rw [target, read_count I r h] at e
  have e₁ : evalTags r (adjusted m (restrictTag m g)) = evalTags r g := by
    apply s_congr; intro a _; apply s_congr; intro t ht; exact tag_pair g (a.ok t ht)
  have e₂ : S I.U (adjusted m (restrictTag m g)) = S I.U g :=
    s_congr (fun t ht => tag_pair g (I.labels t ht))
  rw [e₁, e₂] at e; omega

-- cost2 is twice the MSVC contribution of the variable layers. The upper
-- layers of the fixed root are the same constant on both sides.
def cost2 (n : Nat) (x : Vec) := T n (fun i => x i * x i + x i)
def line (A M : Int) : Vec := fun i => A - M * (i : Int)
def actual (I : Instance m) (l : List (Move m)) (A M : Int) : Vec :=
  fun i => line A M i + (moves l (point i) - target I (point i))

theorem sum_squares (r : Nat) (z : Vec) :
    0 ≤ T r (fun i => z i * z i) ∧
    (T r (fun i => z i * z i) = 0 → ∀ i, 1 ≤ i → i ≤ r → z i = 0) := by
  induction r with
  | zero => simp [T]; intros; omega
  | succ r ih =>
    rw [T]
    have nn : 0 ≤ z (r+1) * z (r+1) := by
      by_cases hy : 0 ≤ z (r+1)
      · exact Int.mul_nonneg hy hy
      · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    constructor
    · omega
    · intro e i lo hi
      by_cases h : i = r+1
      · subst i; have e' : z (r+1) * z (r+1) = 0 := by omega
        exact (Int.mul_eq_zero.mp e').elim id id
      · exact ih.2 (by omega) i lo (by omega)

theorem scalar_identity (a b i z : Int) :
    (a-b*i+z)*(a-b*i+z)+(a-b*i+z) - ((a-b*i)*(a-b*i)+(a-b*i)) =
    z*z + ((a+a+1)*(z*1) - (b+b)*(z*i)) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul,
    Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
  omega

-- 整个归约的配方恒等式。左侧是两倍代价之差，右侧是平方误差减去 2M 倍的 W 变化。
theorem gap (I : Instance m) (l : List (Move m)) (A M : Int) :
    cost2 (D m) (actual I l A M) - cost2 (D m) (line A M) =
    T (D m) (fun i => (moves l (point i) - target I (point i)) *
                      (moves l (point i) - target I (point i))) -
    (M+M) * moves l idx := by
  let z : Vec := fun i => moves l (point i) - target I (point i)
  have area : T (D m) (fun i => z i * 1) = 0 := by
    have h := dual_sub (dual_moves I.pos l) (dual_target I) one
    simp only [moves_one, target_one] at h
    exact h
  have mom : T (D m) (fun i => z i * (i : Int)) = moves l idx := by
    have h := dual_sub (dual_moves I.pos l) (dual_target I) idx
    simp only [target_idx, Int.sub_zero] at h; exact h
  unfold cost2
  rw [← t_sub]
  have e := t_congr (n := D m) (fun i _ _ => scalar_identity A M (i : Int) (z i))
  unfold actual line
  change T (D m) _ = _
  rw [e, t_add, t_sub, t_scale, t_scale, area, mom]
  simp [z, Int.sub_eq_add_neg]

theorem tight (I : Instance m) (l : List (Move m)) (A M : Int) (hm : 0 < M)
    (hc : cost2 (D m) (actual I l A M) ≤ cost2 (D m) (line A M)) :
    (∀ a ∈ l, Extreme a) ∧ ∀ f, moves l f = target I f := by
  let z : Vec := fun i => moves l (point i) - target I (point i)
  have h := gap I l A M
  have sq := sum_squares (D m) z
  have w := all_extreme I.pos l
  have neg : (M+M) * moves l idx ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (by omega) w.1
  unfold z at sq
  have eq : moves l idx = 0 := by
    have e : (M+M) * moves l idx = 0 := by omega
    rcases Int.mul_eq_zero.mp e with e | e <;> omega
  refine ⟨w.2.mp eq, ?_⟩
  have zero := sq.2 (by omega)
  intro f
  rw [← dual_moves I.pos l f, ← dual_target I f]
  apply t_congr; intro i hi hj; rw [show moves l (point i) = target I (point i) by
    have := zero i hi hj; omega]

-- Main equivalence. I and the marked rows are independent of the orientation.
-- 第一层结论。若目标分布为等差数列，取到目标上界当且仅当原实例存在精确覆盖。
theorem reduction (I : Instance m) (A M : Int) (hm : 0 < M) :
    Cover I ↔ ∃ l : List (Move m), l.map Move.row = I.rows ∧
      cost2 (D m) (actual I l A M) ≤ cost2 (D m) (line A M) := by
  constructor
  · rintro ⟨r, sub, len, count⟩
    obtain ⟨l, rows, ch, ext⟩ := realize sub I.pos
    refine ⟨l, rows, ?_⟩
    have h : actual I l A M = line A M := by
      funext i
      rw [actual, selected_formula I.pos l ext, ch, len, count, target]
      omega
    rw [h]; exact Int.le_refl _
  · rintro ⟨l, rows, bound⟩
    obtain ⟨ext, e⟩ := tight I l A M hm bound
    have h := fun f => (selected_formula I.pos l ext f).symm.trans (e f)
    exact ⟨chosen l, rows ▸ sub_chosen l, read_count I _ h, read_tags I _ h⟩

end MSVC
#print axioms MSVC.reduction


namespace MSVC
variable {m n : Nat}

-- The i-th layer counts the vertices with indegree at least i.
def layers (ds : List Nat) (i : Nat) := S ds (fun d => T d (point i))
def Bounded (n : Nat) (ds : List Nat) := ∀ d ∈ ds, d ≤ n
-- ranked 每次把剩余入度都加一遍，等价于 1*d₁ + 2*d₂ + ... 。weighted 直接按排名计算。
def ranked : List Nat → Int
  | [] => 0
  | d :: ds => S (d :: ds) idx + ranked ds

-- An explicit specification of ranked, starting at weight k.
def weighted : Nat → List Nat → Int
  | _, [] => 0
  | k, d :: ds => (k : Int) * d + weighted (k+1) ds

theorem weighted_formula (ds : List Nat) (k : Nat) :
    weighted k ds = ranked ds + ((k : Int)-1) * S ds idx := by
  induction ds generalizing k with
  | nil => simp [weighted, ranked]
  | cons d ds ih =>
    rw [weighted, ih, ranked, s_cons]
    simp only [idx, Int.natCast_add, Int.natCast_one, Int.sub_mul, Int.mul_add,
      Int.add_mul, Int.one_mul]; omega

theorem t_le {f g : Vec} (h : ∀ i, 1 ≤ i → i ≤ n → f i ≤ g i) : T n f ≤ T n g := by
  induction n with
  | zero => exact Int.le_refl _
  | succ k ih =>
    rw [T,T]
    exact Int.add_le_add (ih (fun i lo hi => h i lo (by omega))) (h _ (by omega) (by omega))
theorem layers_area (ds : List Nat) (b : Bounded n ds) : T n (layers ds) = S ds idx := by
  have h := dual_sum (n := n) ds T (fun d hd => dual_T (b d hd)) one
  simp only [one, Int.mul_one] at h
  exact h.trans (s_congr (fun t _ => t_one t))
theorem layers_nonneg (ds : List Nat) (i : Nat) : 0 ≤ layers ds i := by
  have e : S ds (fun _ => 0) = 0 := by rw [s_const]; simp
  rw [← e]; apply s_le; intro a _; rw [t_point]; split <;> omega
theorem layers_above (ds : List Nat) (b : Bounded n ds) {i : Nat} (hi : n < i) :
    layers ds i = 0 := by
  have e : layers ds i = S ds (fun _ => 0) := by
    apply s_congr; intro a ha; have := b a ha; rw [t_point, if_neg (by omega)]
  rw [e,s_const]; simp

def inc (d : Nat) (ds : List Nat) (i : Nat) :=
  let a := T d (point i)
  let b := layers ds i
  (a+b)*(a+b) + (a+b) - (b*b+b)
theorem inc_id (d : Nat) (ds : List Nat) :
    cost2 n (layers (d::ds)) - cost2 n (layers ds) = T n (inc d ds) := by
  unfold cost2; rw [← t_sub]; apply t_congr; intro i _ _
  simp only [inc, layers, s_cons]

theorem rank_bound (ds : List Nat) (b : Bounded n ds) :
    cost2 n (layers ds) ≤ 2 * ranked ds ∧
    (ds.Pairwise (fun a b => b ≤ a) → cost2 n (layers ds) = 2 * ranked ds) := by
  induction ds with
  | nil =>
    have z : cost2 n (layers []) = 0 := by
      unfold cost2 layers; simp only [s_nil, Int.zero_mul, Int.zero_add]
      have eq := t_scale n 0 one
      simp only [Int.zero_mul] at eq; exact eq
    simp [z, ranked]
  | cons d ds ih =>
    obtain ⟨bd, bt⟩ := List.forall_mem_cons.mp b
    have ih' := ih bt
    have mass : T n (fun i => 2 * layers (d::ds) i) = 2 * S (d::ds) idx := by
      rw [t_scale, layers_area _ b]
    have e := inc_id (n := n) d ds
    rw [ranked]
    constructor
    · have le : T n (inc d ds) ≤ T n (fun i => 2 * layers (d::ds) i) := by
        apply t_le; intro i lo hi
        have nn := layers_nonneg ds i
        change inc d ds i ≤ 2 * (T d (point i) + layers ds i)
        simp only [inc, t_point]; split <;>
          simp only [Int.mul_add, Int.add_mul, Int.one_mul, Int.mul_one,
            Int.zero_mul, Int.mul_zero] <;> omega
      omega
    · intro hs
      obtain ⟨lt, st⟩ := List.pairwise_cons.mp hs
      have eq : T n (inc d ds) = T n (fun i => 2 * layers (d::ds) i) := by
        apply t_congr; intro i lo hi
        change inc d ds i = 2 * (T d (point i) + layers ds i)
        by_cases h : i ≤ d
        · simp only [inc, t_point, if_pos (show 1 ≤ i ∧ i ≤ d from ⟨lo,h⟩), Int.add_mul, Int.mul_add, Int.one_mul,
            Int.mul_one]; omega
        · simp [inc, t_point, h, layers_above ds (n := d) lt (show d < i by omega)]
      have := ih'.2 st; omega

-- 给定入度多重集，任意排列都有横向计数下界。归并排序后的降序排列达到它。
theorem best_permutation (ds : List Nat) (b : Bounded n ds) (k : Int) :
    (∃ ys : List Nat, ys.Perm ds ∧ 2 * weighted 1 ys ≤ k) ↔ cost2 n (layers ds) ≤ k := by
  have aux : ∀ ys : List Nat, ys.Perm ds →
      cost2 n (layers ds) ≤ 2 * weighted 1 ys ∧
      (ys.Pairwise (fun a b => b ≤ a) → cost2 n (layers ds) = 2 * weighted 1 ys) := by
    intro ys hp
    have eq : layers ds = layers ys := funext (fun _ => s_perm hp.symm _)
    rw [eq, weighted_formula]
    simpa using rank_bound ys (n := n) (fun a ha => b a (hp.mem_iff.mp ha))
  constructor
  · rintro ⟨ys,hp,hk⟩; exact Int.le_trans (aux ys hp).1 hk
  · intro h
    let cmp := fun a b : Nat => decide (b ≤ a)
    have hp := List.mergeSort_perm ds cmp
    have hs : (ds.mergeSort cmp).Pairwise (fun a b => b ≤ a) := by
      have hh := List.sorted_mergeSort (le := cmp)
        (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) ds
      simpa [cmp] using hh
    exact ⟨_,hp,by rw [← (aux _ hp).2 hs]; exact h⟩

end MSVC
#print axioms MSVC.best_permutation


namespace MSVC
variable {m n : Nat}

-- Concrete star multiplicities. A positive drop at level i is the number of
-- additional stars with i leaves. A single M dominates every virtual drop.
-- 补点用的公差 M 取所有相邻差和 1 的最大值。差为负时也能得到合法的补点数。
def slope : Nat → Vec → Nat
  | 0, _ => 1
  | k+1, v => max (slope k v) (v (k+1) - v (k+1+1)).toNat

def pad (v : Vec) (M : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => List.replicate ((M : Int) - (v (k+1) - v (k+1+1))).toNat (k+1) ++ pad v M k

theorem slope_ok (n : Nat) (v : Vec) :
    0 < slope n v ∧ ∀ i, 1 ≤ i → i ≤ n → v i - v (i+1) ≤ (slope n v : Int) := by
  induction n with
  | zero => simp [slope]; intros; omega
  | succ k ih =>
    rw [slope]
    constructor
    · omega
    · intro i lo hi
      by_cases h : i = k+1
      · subst i; omega
      · have := ih.2 i lo (by omega); omega

theorem pad_bounded (n M : Nat) (v : Vec) : Bounded n (pad v M n) := by
  induction n with
  | zero => simp [pad, Bounded]
  | succ k ih =>
    intro t ht; rw [pad] at ht
    rcases List.mem_append.mp ht with a|b
    · rw [(List.mem_replicate.mp a).2]; omega
    · have := ih t b; omega

theorem pad_eq (n M : Nat) (v : Vec)
    (h : ∀ i, 1 ≤ i → i ≤ n → v i - v (i+1) ≤ (M : Int))
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ n) :
    layers (pad v M n) i + v i = (M : Int) * ((n : Int) + 1 - i) + v (n+1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    have w := h (k+1) (by omega) (by omega)
    unfold layers
    rw [pad, s_append, s_repl, t_point, if_pos ⟨lo,hi⟩, Int.mul_one,
        Int.toNat_of_nonneg (by omega)]
    by_cases h' : i = k+1
    · subst i
      have e := layers_above _ (pad_bounded k M v) (Nat.lt_succ_self k)
      unfold layers at e
      rw [e, show ((k+1 : Nat) : Int) + 1 - ((k+1 : Nat) : Int) = 1 by omega, Int.mul_one]
      omega
    · have e := ih (fun j a b => h j a (by omega)) (by omega)
      unfold layers at e
      rw [show ((k+1 : Nat) : Int) + 1 - i = ((k : Int) + 1 - i) + 1 by omega,
        Int.mul_add, Int.mul_one]
      omega

-- A normalized gadget has one centre of degree r, a decreased degree for
-- every moved satellite, and the original degree for every kept satellite.
-- gadget 明列中心和所有儿子的入度。根、补点和零入度叶子由 degrees 加入。
def gadget (a : Move m) : List Nat :=
  a.moved.length :: (a.moved.map (fun t => t-1) ++ a.kept)
def base (I : Instance m) := I.rows.flatMap params
def virtualProfile (I : Instance m) : Vec :=
  fun i => if i ≤ D m then layers (base I) i + target I (point i) else 0
def width (I : Instance m) := slope (D m) (virtualProfile I)
def stars (I : Instance m) := pad (virtualProfile I) (width I) (D m)
def height (I : Instance m) := D m + 2 + I.rows.length + (stars I).length
def intercept (I : Instance m) : Int := 1 + (width I : Int) * ((D m : Int)+1)
def body (I : Instance m) (l : List (Move m)) := stars I ++ l.flatMap gadget
-- z zero-degree leaves are retained explicitly; the theorem works for any z.
def degrees (I : Instance m) (l : List (Move m)) (z : Nat) :=
  height I :: (body I l ++ List.replicate z 0)

theorem gadget_profile (a : Move m) (i : Nat) :
    layers (gadget a) i = layers (params a.row) i + gain a (point i) := by
  have h : layers (a.moved.map (fun t => t-1)) i =
      layers a.moved i - S a.moved (point i) := by
    unfold layers; rw [← s_sub]
    have e : ∀ l : List Nat, S (l.map (fun t => t-1)) (fun d => T d (point i)) =
        S l (fun t => T (t-1) (point i)) := by
      intro l; simp [S, Function.comp_def]
    rw [e]; apply s_congr; intro t ht
    have b := params_ok a.row (a.legal.mem_iff.mp (List.mem_append_left a.kept ht))
    cases t with
    | zero => omega
    | succ k => simp [T]
  unfold layers at *
  rw [gadget, s_cons, s_append, h, ← s_perm a.legal, s_append, gain]
  omega

theorem forest_profile (l : List (Move m)) (i : Nat) :
    layers (l.flatMap gadget) i = layers ((l.map Move.row).flatMap params) i + moves l (point i) := by
  induction l with
  | nil => simp [layers, moves]
  | cons a l ih =>
    have e := gadget_profile a i
    unfold layers moves at *; simp only [List.flatMap_cons, List.map_cons, s_append, s_cons]
    omega

theorem body_bound (I : Instance m) (l : List (Move m)) (z : Nat) :
    Bounded (D m) (body I l ++ List.replicate z 0) := by
  intro t ht
  rcases List.mem_append.mp ht with h|h
  · rcases List.mem_append.mp h with hp|hg
    · exact pad_bounded _ _ _ _ hp
    · obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hg
      rcases List.mem_cons.mp ha with e|he
      · have := moved_len I.pos a; omega
      · rcases List.mem_append.mp he with hm|hk
        · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
          have := params_ok a.row (a.legal.mem_iff.mp (List.mem_append_left a.kept hu))
          unfold D p; omega
        · have := params_ok a.row (a.legal.mem_iff.mp (List.mem_append_right a.moved hk))
          unfold D p; omega
  · rw [(List.mem_replicate.mp h).2]; omega

-- 用实际的入度列表计算每一层，证明结果与前面配方中的 actual 逐层相同。
theorem concrete_profile (I : Instance m) (l : List (Move m)) (z : Nat)
    (rows : l.map Move.row = I.rows) {i : Nat} (lo : 1 ≤ i) (hi : i ≤ D m) :
    layers (degrees I l z) i = actual I l (intercept I) (width I) i := by
  have e := pad_eq (D m) (width I) (virtualProfile I)
    (slope_ok _ _).2 i lo hi
  have h := forest_profile l i
  rw [rows] at h
  have he : i ≤ height I := by unfold height; omega
  change layers (stars I) i + _ = _ at e
  simp only [virtualProfile, if_pos hi, if_neg (show ¬ D m + 1 ≤ D m by omega),
    Int.mul_sub] at e
  unfold actual line intercept
  unfold layers base at *
  rw [degrees, body, s_cons, s_append, s_append, s_repl, T, Int.mul_zero,
    t_point, if_pos ⟨lo,he⟩]
  omega

end MSVC


namespace MSVC
variable {m n : Nat}

theorem root_tail (l : List Nat) (b : Bounded n l) (H : Nat) (le : n ≤ H) :
    cost2 H (layers (H::l)) =
    cost2 n (layers (H::l)) + 2*((H : Int)-n) := by
  suffices ∀ k : Nat, n ≤ k → k ≤ H →
      cost2 k (layers (H::l)) = cost2 n (layers (H::l)) + 2*((k : Int)-n) from
    this H le (by omega)
  intro k
  induction k with
  | zero => intro h _; have e : n = 0 := by omega
            subst n; simp
  | succ k ih =>
    intro hn hk
    by_cases h : n = k+1
    · subst n; simp
    · have a := ih (by omega) (by omega)
      have e : layers (H::l) (k+1) = 1 := by
        change T H (point (k+1)) + layers l (k+1) = 1
        rw [t_point, if_pos ⟨by omega,hk⟩, layers_above _ b (by omega)]; rfl
      unfold cost2 at *
      rw [T, e]; omega

def limit2 (I : Instance m) : Int :=
  cost2 (D m) (line (intercept I) (width I)) + 2*((height I : Int)-D m)

theorem concrete_cost (I : Instance m) (l : List (Move m)) (z : Nat)
    (rows : l.map Move.row = I.rows) :
    (∃ ys : List Nat, ys.Perm (degrees I l z) ∧ 2 * weighted 1 ys ≤ limit2 I) ↔
    cost2 (D m) (actual I l (intercept I) (width I)) ≤ cost2 (D m) (line (intercept I) (width I)) := by
  have h : D m ≤ height I := by unfold height; omega
  have b := body_bound I l z
  have b' : Bounded (height I) (degrees I l z) := by
    intro d hd
    rcases List.mem_cons.mp hd with e|e
    · omega
    · have := b d e; omega
  have e : cost2 (D m) (layers (degrees I l z)) =
      cost2 (D m) (actual I l (intercept I) (width I)) := by
    apply t_congr; intro i lo hi; rw [concrete_profile I l z rows lo hi]
  have rt := root_tail _ b _ h
  rw [best_permutation _ b', limit2]
  unfold degrees at *
  rw [rt,e]; omega

-- The exact number of leaf vertices in the described tree, including the
-- D+2 private leaves of the common root. Each layer uses literal lists.
def leafCount (I : Instance m) : Nat :=
  D m + 2 + (stars I).sum + ((base I).map (fun t => t-1)).sum

def NormalizedYes (I : Instance m) : Prop :=
  ∃ l : List (Move m), l.map Move.row = I.rows ∧
    ∃ ys : List Nat, ys.Perm (degrees I l (leafCount I)) ∧
      2 * weighted 1 ys ≤ limit2 I

-- 主定理之一。两边分别是精确覆盖与规范定向的入度排列问题，无需 Realizes 前提。
theorem normalized_iff (I : Instance m) : Cover I ↔ NormalizedYes I := by
  have pos : 0 < (width I : Int) := by
    have := (slope_ok (D m) (virtualProfile I)).1
    unfold width; omega
  rw [reduction I (intercept I) (width I) pos]
  constructor
  · rintro ⟨l,h,e⟩; exact ⟨l,h,(concrete_cost I l _ h).mpr e⟩
  · rintro ⟨l,h,e⟩; exact ⟨l,h,(concrete_cost I l _ h).mp e⟩

end MSVC
#print axioms MSVC.normalized_iff


namespace MSVC

-- Graph side, independent of the gadgets. Vertices are distinct Nat identifiers.
abbrev Edge := Nat × Nat
def graphScore (order : List Nat) (es : List Edge) : Int :=
  S es (fun e => min ((order.idxOf e.1 : Int)+1) ((order.idxOf e.2 : Int)+1))
def Valid (vs : List Nat) (es : List Edge) :=
  vs.Nodup ∧ ∀ e ∈ es, e.1 ∈ vs ∧ e.2 ∈ vs
def GraphYes (vs : List Nat) (es : List Edge) (K : Int) :=
  ∃ order : List Nat, order.Perm vs ∧ 2 * graphScore order es ≤ K

-- The heads list records exactly one endpoint per edge in edge order.
inductive Heads : List Edge → List Nat → Prop where
  | nil : Heads [] []
  | step {e : Edge} {es : List Edge} {u : Nat} {us : List Nat} :
      (u = e.1 ∨ u = e.2) → Heads es us → Heads (e::es) (u::us)

def indegrees (vs us : List Nat) := vs.map (fun v => us.count v)
def pay (vs us : List Nat) := S us (fun v => (vs.idxOf v : Int)+1)

theorem choose_heads (vs : List Nat) (es : List Edge) :
    ∃ us, Heads es us ∧ pay vs us = graphScore vs es := by
  induction es with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons e es ih =>
    obtain ⟨us,hu,he⟩ := ih
    unfold pay graphScore at *
    by_cases h : (vs.idxOf e.1 : Int)+1 ≤ (vs.idxOf e.2 : Int)+1
    · exact ⟨e.1::us, .step (Or.inl rfl) hu, by rw [s_cons, s_cons, he, Int.min_eq_left h]⟩
    · exact ⟨e.2::us, .step (Or.inr rfl) hu, by rw [s_cons, s_cons, he, Int.min_eq_right (by omega : (vs.idxOf e.2 : Int)+1 ≤ (vs.idxOf e.1 : Int)+1)]⟩

theorem heads_bound {es : List Edge} {us vs : List Nat} (h : Heads es us)
    (hv : Valid vs es) : graphScore vs es ≤ pay vs us ∧ ∀ u ∈ us, u ∈ vs := by
  induction h with
  | nil => simp [graphScore, pay]
  | @step e es u us hu h ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp hv.2
    obtain ⟨le,mem⟩ := ih ⟨hv.1,b⟩
    unfold graphScore pay at *
    rw [s_cons,s_cons,List.forall_mem_cons]
    rcases hu with rfl|rfl
    · exact ⟨Int.add_le_add (Int.min_le_left _ _) le,a.1,mem⟩
    · exact ⟨Int.add_le_add (Int.min_le_right _ _) le,a.2,mem⟩

theorem add_head (vs us : List Nat) (u k : Nat) (nd : vs.Nodup) :
    weighted k (indegrees vs (u::us)) = weighted k (indegrees vs us) +
      (if u ∈ vs then (k : Int) + vs.idxOf u else 0) := by
  induction vs generalizing k with
  | nil => simp [indegrees, weighted]
  | cons v vs ih =>
    obtain ⟨ne,nt⟩ := List.nodup_cons.mp nd
    have h := ih (k+1) nt
    unfold indegrees at *
    rw [List.map_cons, List.map_cons, weighted, weighted, h]
    by_cases e : v = u
    · subst v; simp [List.count_cons, ne, Int.mul_add]; omega
    · have h' : (v == u) = false := by simp [e]
      by_cases hmem : u ∈ vs <;>
        simp [List.count_cons, List.idxOf_cons, h', e, Ne.symm e, hmem] <;> omega

theorem weighted_heads (vs us : List Nat) (nd : vs.Nodup) (mem : ∀ u ∈ us, u ∈ vs) :
    weighted 1 (indegrees vs us) = pay vs us := by
  induction us with
  | nil =>
    have e : ∀ k, weighted k (indegrees vs []) = 0 := by
      clear mem nd
      induction vs with
      | nil => intro k; rfl
      | cons v vs ih => intro k; unfold indegrees at *; rw [List.map_cons, weighted, ih]; simp
    exact e 1
  | cons u us ih =>
    obtain ⟨hu,hr⟩ := List.forall_mem_cons.mp mem
    rw [add_head _ _ _ _ nd, if_pos hu, ih hr]
    unfold pay; rw [s_cons]; omega

theorem lift_perm {f : Nat → Nat} {ds vs : List Nat} (hp : ds.Perm (vs.map f)) :
    ∃ order, List.Perm order vs ∧ order.map f = ds := by
  induction ds generalizing vs with
  | nil =>
    have h := hp.length_eq; simp at h
    exact ⟨[], by rw [List.length_eq_zero_iff.mp h.symm], rfl⟩
  | cons d ds ih =>
    have mem := hp.mem_iff.mp List.mem_cons_self
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    have pv := List.perm_cons_erase hv
    have e := hp.trans (pv.map f)
    rw [List.map_cons] at e
    obtain ⟨order,ho,eq⟩ := ih e.cons_inv
    exact ⟨v::order, (ho.cons v).trans pv.symm, by rw [List.map_cons, eq]⟩

theorem valid_perm {vs ws : List Nat} {es : List Edge} (hv : Valid vs es)
    (hp : ws.Perm vs) : Valid ws es := by
  refine ⟨hp.nodup_iff.mpr hv.1, ?_⟩
  intro e he; have h := hv.2 e he
  exact ⟨hp.mem_iff.mpr h.1, hp.mem_iff.mpr h.2⟩

-- 原图等价式。对每条边选一个端点计费，再任意排列入度，恰好等价于原来的 min 目标。
theorem graph_iff {vs : List Nat} {es : List Edge} (hv : Valid vs es) (K : Int) :
    GraphYes vs es K ↔ ∃ us, Heads es us ∧ ∃ ds : List Nat,
      ds.Perm (indegrees vs us) ∧ 2 * weighted 1 ds ≤ K := by
  constructor
  · rintro ⟨ws,hp,hc⟩
    obtain ⟨us,h,e⟩ := choose_heads ws es
    have valid := valid_perm hv hp
    refine ⟨us,h,indegrees ws us,hp.map _,?_⟩
    rw [weighted_heads _ _ valid.1 (heads_bound h valid).2, e]; exact hc
  · rintro ⟨us,h,ds,hp,hc⟩
    obtain ⟨ws,pw,e⟩ := lift_perm (f := fun v => us.count v) hp
    have valid := valid_perm hv pw
    obtain ⟨le,mem⟩ := heads_bound h valid
    change indegrees ws us = ds at e
    rw [← e, weighted_heads _ _ valid.1 mem] at hc
    exact ⟨ws,pw,by omega⟩

end MSVC
#print axioms MSVC.graph_iff


namespace MSVC
variable {m n : Nat}

-- Moving one unit from a+1 to b, with a ≤ b, never increases the optimum.
-- This covers a leaf whose parent has indegree zero as well (a = b = 0).
theorem cell (a : Nat) (ds : List Nat) (h : a+1 ≤ n) :
    cost2 n (layers ((a+1)::ds)) - cost2 n (layers (a::ds)) =
    2 * layers (a::ds) (a+1) + 2 := by
  let w : Vec := fun i => 2 * layers (a::ds) i + 2
  have eq : cost2 n (layers ((a+1)::ds)) - cost2 n (layers (a::ds)) =
      T n (fun i => point i (a+1) * w i) := by
    unfold cost2; rw [← t_sub]
    apply t_congr; intro i lo hi
    have e : layers ((a+1)::ds) i = layers (a::ds) i + point i (a+1) := by
      unfold layers; rw [s_cons,s_cons,T]; omega
    rw [e]; unfold w point; split <;>
      simp only [Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_one,Int.zero_mul,Int.mul_zero] <;>
      omega
  rw [eq]; exact dual_eval (by omega : 1 ≤ a+1) h w

theorem layer_mono (ds : List Nat) {a b : Nat} (lo : 1 ≤ a) (h : a ≤ b) :
    layers ds b ≤ layers ds a := by
  apply s_le; intro d _; rw [t_point,t_point]; split <;> split <;> omega

theorem shift_cost (a b : Nat) (ds : List Nat) (le : a ≤ b) (h : b+1 ≤ n) :
    cost2 n (layers (a::(b+1)::ds)) ≤ cost2 n (layers ((a+1)::b::ds)) := by
  have x := cell (n := n) a (b::ds) (by omega)
  have y := cell (n := n) b (a::ds) h
  have swap : ∀ i j : Nat, layers (i::j::ds) = layers (j::i::ds) :=
    fun i j => funext (fun _ => s_perm (List.Perm.swap _ _ _) _)
  rw [swap (b+1) a, swap b a] at y
  have := layer_mono (a::b::ds) (a := a+1) (b := b+1) (by omega) (by omega)
  omega

def Feasible (ds : List Nat) (K : Int) :=
  ∃ ys : List Nat, ys.Perm ds ∧ 2 * weighted 1 ys ≤ K

theorem feasible_perm {xs ys : List Nat} (hp : xs.Perm ys) {K : Int} :
    Feasible xs K → Feasible ys K := by
  rintro ⟨l,p,e⟩; exact ⟨l,p.trans hp,e⟩

-- 允许重排和把一个单位从 a+1 移到 b，其中 a ≤ b。对任意有限次调整证明可行性保持。
inductive Normalize : List Nat → List Nat → Prop where
  | perm {xs ys} : List.Perm xs ys → Normalize xs ys
  | shift (a b : Nat) (ds : List Nat) : a ≤ b → Normalize ((a+1)::b::ds) (a::(b+1)::ds)
  | chain {xs ys zs} : Normalize xs ys → Normalize ys zs → Normalize xs zs

theorem normalize_safe {xs ys : List Nat} (h : Normalize xs ys) (K : Int) :
    Feasible xs K → Feasible ys K := by
  induction h with
  | perm hp => exact feasible_perm hp
  | chain _ _ a b => exact fun e => b (a e)
  | shift a b ds le =>
    let B := ds.foldr Nat.max 0
    have hb : Bounded B ds := by
      unfold B; clear B
      induction ds with
      | nil => simp [Bounded]
      | cons x l ih =>
        intro t ht; rw [List.foldr_cons]
        rcases List.mem_cons.mp ht with e|e
        · rw [e]; exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih t e) (Nat.le_max_right _ _)
    let N := B + b + 1
    have bx : Bounded N ((a+1)::b::ds) := by
      intro t ht; simp only [List.mem_cons] at ht; unfold N
      rcases ht with h|h|h <;> first | omega | (have := hb t h; omega)
    have by' : Bounded N (a::(b+1)::ds) := by
      intro t ht; simp only [List.mem_cons] at ht; unfold N
      rcases ht with h|h|h <;> first | omega | (have := hb t h; omega)
    unfold Feasible
    rw [best_permutation _ bx, best_permutation _ by']
    exact Int.le_trans (shift_cost a b ds le (by unfold N; omega))

-- Explicit interface left to the combinatorial tree construction. These fields
-- concern orientations and multisets ONLY. Neither mentions the target cost,
-- an optimal permutation, nor the presence of an exact cover.
-- 由 Gadget.lean 的 realizes_tree 实现的图论接口。valid 管编号，encode 管实现，normalize 管任意定向的规范化。
structure Realizes (I : Instance m) (vs : List Nat) (es : List Edge) : Prop where
  valid : Valid vs es
  encode : ∀ l : List (Move m), l.map Move.row = I.rows →
    ∃ us, Heads es us ∧ (degrees I l (leafCount I)).Perm (indegrees vs us)
  normalize : ∀ us, Heads es us → ∃ l : List (Move m), l.map Move.row = I.rows ∧
    Normalize (indegrees vs us) (degrees I l (leafCount I))

-- 条件定理。给定一份 Realizes 证明，就能将规范定向结论传回具体边表。
theorem graph_reduction (I : Instance m) (vs : List Nat) (es : List Edge)
    (h : Realizes I vs es) : Cover I ↔ GraphYes vs es (limit2 I) := by
  rw [normalized_iff, graph_iff h.valid]
  constructor
  · rintro ⟨l,hl,feas⟩
    obtain ⟨us,heads,perm⟩ := h.encode l hl
    exact ⟨us,heads,feasible_perm perm feas⟩
  · rintro ⟨us,heads,feas⟩
    obtain ⟨l,hl,norm⟩ := h.normalize us heads
    exact ⟨l,hl,normalize_safe norm _ feas⟩

end MSVC
#print axioms MSVC.normalize_safe
#print axioms MSVC.graph_reduction


-- Two concrete instances. Tags 8,...,13 represent elements 1,...,6.
-- The last row is the only difference. No exhaustive search is used.
-- 对应全集 1..6。前三个字母代表 1,2,3。无解例的每个集合都有元素 1，故选两个必重复。
namespace MSVC.Demo
def abc : Row 6 := ⟨[8,9,10], by decide, by simp [label,p]⟩
def ade : Row 6 := ⟨[8,11,12], by decide, by simp [label,p]⟩
def abf : Row 6 := ⟨[8,9,13], by decide, by simp [label,p]⟩
def defRow : Row 6 := ⟨[11,12,13], by decide, by simp [label,p]⟩
def sample (last : Row 6) : Instance 6 :=
  ⟨by decide, 2, [8,9,10,11,12,13], by simp [label,p],
   [abc,ade,last]⟩

theorem yes : NormalizedYes (sample defRow) := by
  apply (normalized_iff _).mp
  refine ⟨[abc,defRow], ?_, rfl, ?_⟩
  · exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.Sublist.refl _))
  · intro f; simp [sample, abc, defRow, evalTags]; omega

theorem no : ¬ NormalizedYes (sample abf) := by
  intro h
  obtain ⟨l, sub, len, count⟩ := (normalized_iff _).mpr h
  have e : evalTags l (point 8) = S l (fun _ => 1) := by
    apply s_congr; intro a ha
    have mem := sub.subset ha
    simp only [sample,List.mem_cons,List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl <;> rfl
  have c := count (point 8)
  rw [e, s_const, len] at c
  simp [sample, point] at c

-- (width, root degree, number of vertices, twice the MSVC threshold)
def stats (I : Instance 6) :=
  (width I, height I, 1 + (stars I).length + I.rows.length +
    (base I).length + leafCount I, limit2 I)
#eval stats (sample defRow)
#eval stats (sample abf)
end MSVC.Demo
#print axioms MSVC.Demo.yes
#print axioms MSVC.Demo.no
