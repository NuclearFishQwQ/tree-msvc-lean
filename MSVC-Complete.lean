/-
  树上 Minimum Sum Vertex Cover 归约
  单文件版 · Lean 4.19.0 · 只依赖 Std
  检查方式   lean -t 0 -DwarningAsError=true MSVC-Complete.lean

  快速定位
    tree_msvc_np_hard     主定理，在本文件采用的一致 NAND 验证电路定义下
    explicit_reduction    展开后的计费和输出长度界，以及对任意输入的树结构保证
    original_x3c          直接从三元集合精确覆盖出发的等价性
    smallTree             直径、连通性、割边、无重边和顶点合法性
    realizes_tree         对具体构造消去 Realizes 前提
    gap                   目标函数的配方恒等式
    NP、Fast、Run、Op      审阅复杂性模型时请核对这些定义

  源文件按依赖顺序拼接，不依赖本地 olean 文件或 Mathlib。
-/
import Std

/- ===================== 01  Proof.lean ===================== -/
/-
  树上 MSVC 归约的核心证明  |  Lean 4.19.0  |  仅依赖标准库

  阅读建议
  1. 先看文件末尾的 Demo.yes 和 Demo.no。用它们观察输入如何改变答案。
  2. 回到 normalized_iff。这条定理没有假设任何图上的最优性结论。
  3. 看 gap 和 strict_partial。前者负责配方，后者迫使每一组全选或全不选。
  4. 最后看 graph_reduction。它的 Realizes 前提由 Gadget.lean 的 realizes_tree 证明。

  单文件检查命令  lean -t 0 -DwarningAsError=true MSVC-Complete.lean
  Lean 4.19.0, standard library only.
  A machine-checked reduction at the level of normalized degree profiles.
  The graph construction and complexity results are in the subsequent modules.
-/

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
-- Proof.lean prints the two example sizes when checked separately.

end MSVC.Demo
#print axioms MSVC.Demo.yes
#print axioms MSVC.Demo.no

/- ===================== 02  Branch.lean ===================== -/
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

/- ===================== 03  Compose.lean ===================== -/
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

/- ===================== 04  Gadget.lean ===================== -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.B
def down (xs : L) := xs.map (fun t => t-1)
def leaves (ts : L) := (down ts).sum
def shape (u v ts : L) := down u ++ v ++ Z (leaves ts)
def Sat (ts : L) : Desc := fun a x =>
  ∃ u v : L, (u++v).Perm ts ∧ a = u.length ∧ x = shape u v ts
def cluster : L → B
  | [] => tip
  | t::ts => join (cluster ts) (star (t-1))

theorem group (u v ts : L) (t d : Nat) :
    (shape u v ts ++ d::Z (t-1)).Perm (d::(down u ++ v ++ Z (leaves (t::ts)))) := by
  apply (moveFront _ _ d).trans
  apply List.Perm.cons
  have le : leaves (t::ts) = leaves ts + (t-1) := by simp [leaves, down,Nat.add_comm]
  simp only [le,shape,Z,repadd,List.append_assoc]
  exact .refl _

theorem part {t : Nat} {ts u v : L} (h : (u++v).Perm (t::ts)) :
    (∃ w, u.Perm (t::w) ∧ (w++v).Perm ts) ∨
    (∃ w, v.Perm (t::w) ∧ (u++w).Perm ts) := by
  have mem := h.mem_iff.mpr List.mem_cons_self
  rcases List.mem_append.mp mem with hu|hv
  · have p := List.perm_cons_erase hu
    exact .inl ⟨_,p,((p.append_right v).symm.trans h).cons_inv⟩
  · have p := List.perm_cons_erase hv
    exact .inr ⟨_,p,(((p.append_left u).trans List.perm_middle).symm.trans h).cons_inv⟩

theorem good_cluster (ts : L) (pos : ∀ t ∈ ts, 1 ≤ t) : Good (cluster ts) (Sat ts) := by
  induction ts with
  | nil =>
    apply convert good_tip
    · rintro _ _ ⟨rfl,rfl⟩; exact ⟨[],⟨[],[],.refl _,rfl,rfl⟩,.refl _⟩
    · rintro _ _ ⟨u,v,h,rfl,rfl⟩
      have := h.length_eq; simp at this
      obtain ⟨rfl,rfl⟩ := this
      exact ⟨[],⟨rfl,rfl⟩,.refl _⟩
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp pos
    apply convert (joinGood false (ih hs) (good_star (t-1)) (by simp))
    · rintro _ _ ⟨a,b,x,y,k,⟨u,v,h,rfl,rfl⟩,⟨rfl,rfl⟩,hk,_,rfl,rfl⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · refine ⟨_,⟨u,t::v,List.perm_middle.trans (h.cons t),rfl,rfl⟩,?_⟩
        rw [show t-1+(1-0) = t by omega]
        apply (group u v ts t t).trans
        unfold shape
        exact (List.perm_middle (l₁ := down u) (l₂ := v) (a := t) |>.append_right _).symm
      · exact ⟨_,⟨t::u,v,h.cons t,rfl,rfl⟩,group u v ts t (t-1)⟩
    · rintro _ _ ⟨u,v,h,rfl,rfl⟩
      rcases part h with ⟨w,pu,ph⟩|⟨w,pv,ph⟩
      · refine ⟨_,⟨w.length,t-1,shape w v ts,Z (t-1),1,⟨w,v,ph,rfl,rfl⟩,
          ⟨rfl,rfl⟩,by decide,by simp,pu.length_eq,rfl⟩,?_⟩
        apply (group w v ts t (t-1)).trans
        exact ((pu.symm.map (fun t => t-1)).append_right v).append_right _
      · refine ⟨_,⟨u.length,t-1,shape u w ts,Z (t-1),0,⟨u,w,ph,rfl,rfl⟩,
          ⟨rfl,rfl⟩,by decide,by simp,rfl,rfl⟩,?_⟩
        rw [show t-1+(1-0) = t by omega]
        apply (group u w ts t t).trans
        exact ((List.perm_middle (l₁ := down u) (l₂ := w) (a := t)).symm.trans
          (pv.symm.append_left _)).append_right _

variable {m : Nat}
def rowsTree (m : Nat) : List (Row m) → B
  | [] => star (D m + 2)
  | a::as => join (rowsTree m as) (cluster (params a))
def baseLeaves (rs : List (Row m)) := D m + 2 + leaves (rs.flatMap params)
def RowsP (rs : List (Row m)) : Desc := fun a x =>
  ∃ l : List (Move m), l.map Move.row = rs ∧ a = D m + 2 + rs.length ∧
    x = l.flatMap gadget ++ Z (baseLeaves rs)

theorem row_perm (r : Row m) (rs : List (Row m)) (u v x : L) :
    ((x ++ Z (baseLeaves rs)) ++ u.length::shape u v (params r)).Perm
      ((u.length::(down u ++ v)) ++ x ++ Z (baseLeaves (r::rs))) := by
  have e : baseLeaves (r::rs) = leaves (params r) + baseLeaves rs := by
    simp only [baseLeaves, leaves, down, List.flatMap_cons, List.map_append, sumapp]; omega
  rw [e]; unfold Z; rw [repadd]
  apply List.perm_append_comm.trans
  change (((u.length::(down u ++ v)) ++ Z (leaves (params r))) ++
    (x ++ Z (baseLeaves rs))).Perm _
  exact flip4 _ _ _ _

theorem good_rows (hm : 1 ≤ m) (rs : List (Row m)) : Good (rowsTree m rs) (RowsP rs) := by
  induction rs with
  | nil =>
    apply convert (good_star (D m+2))
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨_,⟨[],rfl,rfl,rfl⟩,.refl _⟩
    · rintro _ _ ⟨l,h,rfl,rfl⟩
      simp at h; subst l; exact ⟨_,⟨rfl,rfl⟩,.refl _⟩
  | cons r rs ih =>
    have hc := good_cluster (params r) (by
      intro t ht; have := params_ok r ht; omega)
    apply convert (joinGood true ih hc (by
      rintro _ a x b y ⟨l,hl,rfl,rfl⟩ ⟨u,v,h,rfl,rfl⟩
      have e := h.length_eq; rw [List.length_append, params_len hm] at e; omega))
    · rintro _ _ ⟨a,b,x,y,k,⟨l,hl,rfl,rfl⟩,⟨u,v,h,rfl,rfl⟩,_,hk,rfl,rfl⟩
      rw [hk rfl]
      let mv : Move m := ⟨r,u,v,h⟩
      refine ⟨_,⟨mv::l,by rw [List.map_cons,hl],by simp [Nat.add_assoc],rfl⟩,?_⟩
      rw [List.flatMap_cons]
      exact row_perm r rs u v _
    · rintro _ _ ⟨l,hl,rfl,rfl⟩
      cases l with
      | nil => simp at hl
      | cons mv l =>
        obtain ⟨e,htail⟩ := List.cons.inj hl
        subst r
        refine ⟨_,⟨_,_,_,_,1,⟨l,htail,rfl,rfl⟩,⟨mv.moved,mv.kept,mv.legal,rfl,rfl⟩,
          by decide,by simp,by simp [Nat.add_assoc],rfl⟩,?_⟩
        rw [List.flatMap_cons]
        exact row_perm mv.row rs mv.moved mv.kept _
end MSVC.B

namespace MSVC
variable {m : Nat}
namespace B
def packed (rs : List (Row m)) : L → B
  | [] => rowsTree m rs
  | t::ts => join (packed rs ts) (star t)

def FullP (rs : List (Row m)) (ts : L) : Desc := fun a x =>
  ∃ l : List (Move m), l.map Move.row = rs ∧ a = D m + 2 + rs.length + ts.length ∧
    x = ts ++ l.flatMap gadget ++ Z (D m + 2 + ts.sum + leaves (rs.flatMap params))

theorem pad_perm (rs : List (Row m)) (ts x : L) (t : Nat) :
    ((ts ++ x ++ Z (D m + 2 + ts.sum + leaves (rs.flatMap params))) ++ t::Z t).Perm
    ((t::ts) ++ x ++ Z (D m + 2 + (t::ts).sum + leaves (rs.flatMap params))) := by
  have e : D m + 2 + (t::ts).sum + leaves (rs.flatMap params) =
      D m + 2 + ts.sum + leaves (rs.flatMap params) + t := by rw [List.sum_cons]; omega
  rw [e]
  apply List.perm_middle.trans
  unfold Z; rw [repadd (D m + 2 + ts.sum + leaves (rs.flatMap params)) t]
  simp only [List.cons_append,List.append_assoc]; exact .refl _

theorem good_packed (hm : 1 ≤ m) (rs : List (Row m)) (ts : L) (b : Bounded (D m) ts) :
    Good (packed rs ts) (FullP rs ts) := by
  induction ts with
  | nil => exact good_rows hm rs
  | cons t ts ih =>
    obtain ⟨ht,hb⟩ := List.forall_mem_cons.mp b
    apply convert (joinGood true (ih hb) (good_star t) (by
      rintro _ _ _ _ _ ⟨l,hl,rfl,rfl⟩ ⟨rfl,rfl⟩; omega))
    · rintro _ _ ⟨a,b,x,y,k,⟨l,hl,rfl,rfl⟩,⟨hbq,hy⟩,_,h,rfl,rfl⟩
      subst b; subst y; rw [h rfl]
      exact ⟨_,⟨l,hl,by simp [Nat.add_assoc],rfl⟩,pad_perm rs ts _ t⟩
    · rintro _ _ ⟨l,hl,rfl,rfl⟩
      exact ⟨_,⟨_,_,_,_,1,⟨l,hl,rfl,rfl⟩,⟨rfl,rfl⟩,by decide,by simp,
        by simp [Nat.add_assoc],rfl⟩,pad_perm rs ts _ t⟩

theorem dep_star (k : Nat) : (star k).dep ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h => rw [star,dep,dep]; omega
theorem dep_cluster (ts : L) : (cluster ts).dep ≤ 2 := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts h => have := dep_star (t-1); rw [cluster,dep]; omega
theorem dep_rows (rs : List (Row m)) : (rowsTree m rs).dep ≤ 3 := by
  induction rs with
  | nil => rw [rowsTree]; have := dep_star (D m+2); omega
  | cons a rs h => have := dep_cluster (params a); rw [rowsTree,dep]; omega
theorem dep_packed (rs : List (Row m)) (ts : L) : (packed rs ts).dep ≤ 3 := by
  induction ts with
  | nil => exact dep_rows rs
  | cons t ts h => have := dep_star t; rw [packed,dep]; omega
end B

def tree (I : Instance m) := B.packed I.rows (stars I)
def vertices (I : Instance m) := (tree I).vs 0
def edges (I : Instance m) := (tree I).es 0

theorem realizes_tree (I : Instance m) : Realizes I (vertices I) (edges I) := by
  have cert : (tree I).Good (B.FullP I.rows (stars I)) :=
    B.good_packed I.pos _ _ (pad_bounded _ _ _)
  constructor
  · exact (tree I).valid 0
  · intro l hl
    obtain ⟨ys,ho,hp⟩ := cert.make _ _ ⟨l,hl,rfl,rfl⟩
    obtain ⟨us,hu,eq⟩ := B.encode ho 0
    refine ⟨us,hu,?_⟩
    unfold vertices; rw [eq]; exact hp.symm.cons _
  · intro us hu
    obtain ⟨a,xs,ho,eq⟩ := B.decode (tree I) 0 hu
    obtain ⟨b,ys,⟨l,hl,rfl,rfl⟩,norm⟩ := cert.fix a xs ho 0
    exact ⟨l,hl,by unfold vertices; rw [eq]; exact norm⟩

theorem tree_iff (I : Instance m) :
    Cover I ↔ GraphYes (vertices I) (edges I) (limit2 I) :=
  graph_reduction I _ _ (realizes_tree I)
theorem tree_structure (I : Instance m) :
    ∃ h ≤ 3, B.Rooted (vertices I) (edges I) 0 h :=
  ⟨_, B.dep_packed I.rows (stars I), (tree I).rooted 0⟩
end MSVC
#print axioms MSVC.realizes_tree
#print axioms MSVC.tree_iff

/- ===================== 05  Formula.lean ===================== -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.SAT

-- 按变量存放正、负文字出现的子句编号。编号范围为 [0,c)。
-- 每个变量选真或假，命中的子句拼接成一个列表，重复命中也保留。
abbrev Choices := List (L × L)
def occ (x : Choices) := x.flatMap (fun b => b.1 ++ b.2)
inductive Pick : Choices → L → Prop where
  | nil : Pick [] []
  | yes {a b : L} {l : Choices} {r : L} : Pick l r → Pick ((a,b)::l) (a++r)
  | no  {a b : L} {l : Choices} {r : L} : Pick l r → Pick ((a,b)::l) (b++r)

structure Formula where
  c : Nat
  vars : Choices

def Sat (F : Formula) := ∃ t, Pick F.vars t ∧ ∀ j, j < F.c → j ∈ t
def Bag (x y : L) := ∀ f : Vec, S x f = S y f
def Match (x : Choices) (y : L) := ∃ r, Pick x r ∧ Bag r y
def slack (w : L) : Choices := w.map fun a => ([a],[])
def options (F : Formula) : Choices :=
  (List.range F.c,List.range F.c)::(F.vars ++ slack (occ F.vars))

variable {x y : Choices} {t u r : L}

theorem opposite (ht : Pick x t) :
    ∃ u, Pick x u ∧ t.Sublist (occ x) ∧ ∀ f : Vec, S t f + S u f = S (occ x) f := by
  induction ht with
  | nil => exact ⟨[],.nil,.slnil,fun _ => rfl⟩
  | @yes a b l r h ih =>
    obtain ⟨u,g,s,e⟩ := ih
    refine ⟨b++u,.no g,?_,?_⟩
    · rw [occ,List.flatMap_cons,List.append_assoc]
      exact (s.trans (List.sublist_append_right b _)).append_left a
    · intro f; have := e f; unfold occ at *; simp only [List.flatMap_cons,s_append]; omega
  | @no a b l r h ih =>
    obtain ⟨u,g,s,e⟩ := ih
    refine ⟨a++u,.yes g,?_,?_⟩
    · rw [occ,List.flatMap_cons,List.append_assoc]
      exact (s.append_left b).trans (List.sublist_append_right _ _)
    · intro f; have := e f; unfold occ at *; simp only [List.flatMap_cons,s_append]; omega

theorem join_pick (h : Pick x t) (g : Pick y u) : Pick (x++y) (t++u) := by
  induction h with
  | nil => exact g
  | yes _ ih => rw [List.append_assoc]; exact .yes ih
  | no _ ih => rw [List.append_assoc]; exact .no ih

theorem cut_pick (h : Pick (x++y) t) :
    ∃ a b, Pick x a ∧ Pick y b ∧ t = a++b := by
  induction x generalizing t with
  | nil => exact ⟨[],t,.nil,h,rfl⟩
  | cons p l ih =>
    rw [List.cons_append] at h
    cases h with
    | yes g =>
      obtain ⟨a,b,pa,pb,rfl⟩ := ih g
      exact ⟨_,b,.yes pa,pb,(List.append_assoc ..).symm⟩
    | no g =>
      obtain ⟨a,b,pa,pb,rfl⟩ := ih g
      exact ⟨_,b,.no pa,pb,(List.append_assoc ..).symm⟩

theorem slack_pick (h : r.Sublist t) : Pick (slack t) r := by
  induction h with
  | slnil => exact .nil
  | @cons _ _ a _ ih => exact .no (a := [a]) (b := []) ih
  | @cons₂ _ _ a _ ih => exact .yes (a := [a]) (b := []) ih

theorem take_once (d : r.Nodup) (h : ∀ a ∈ r, a ∈ t) :
    ∃ z : L, z.Sublist t ∧ t.Perm (r++z) := by
  induction r generalizing t with
  | nil => exact ⟨t,.refl _,.refl _⟩
  | cons a r ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp d
    have p := List.perm_cons_erase (h a (by simp))
    have inc : ∀ b ∈ r, b ∈ t.erase a := by
      intro b hb
      have := p.mem_iff.mp (h b (by simp [hb]))
      rcases List.mem_cons.mp this with e|e
      · subst b; contradiction
      · exact e
    obtain ⟨z,hz,eq⟩ := ih nd inc
    exact ⟨z,hz.trans (List.erase_sublist ..),p.trans (eq.cons _)⟩

theorem pt_mem (i : Nat) (l : L) : S l (point i) = (l.count i : Int) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [s_cons,ih,List.count_cons]
    by_cases e : i=a
    · subst a; simp [point]; omega
    · simp [point,e,Ne.symm e]

theorem formula_iff (F : Formula) : Sat F ↔ Match (options F) (occ F.vars) := by
  constructor
  · rintro ⟨t,ht,cov⟩
    obtain ⟨u,hu,sub,e⟩ := opposite ht
    obtain ⟨z,hz,perm⟩ := take_once (t := t) List.nodup_range
      (fun a ha => cov a (List.mem_range.mp ha))
    refine ⟨_,.yes (join_pick hu (slack_pick (hz.trans sub))),?_⟩
    intro f; have a := s_perm perm f; have b := e f
    simp only [s_append] at *; omega
  · rintro ⟨r,h,eq⟩
    have split : ∃ w, Pick (F.vars ++ slack (occ F.vars)) w ∧ r = List.range F.c ++ w := by
      unfold options at h; cases h <;> exact ⟨_,by assumption,rfl⟩
    obtain ⟨w,hw,rfl⟩ := split
    obtain ⟨u,z,hu,_,rfl⟩ := cut_pick hw
    obtain ⟨t,ht,_,e⟩ := opposite hu
    refine ⟨t,ht,?_⟩
    intro i hi
    have hx := eq (point i); have hy := e (point i)
    have hp := List.count_pos_iff.mpr (List.mem_range.mpr hi)
    simp only [s_append,pt_mem] at hx hy
    apply List.count_pos_iff.mp; omega
end MSVC.SAT

namespace MSVC.SAT
abbrev Table := List L
def mark (k : Nat) := 2*k+1
def dataTag (k : Nat) := 2*k
def tagged (k : Nat) (l : L) := mark k :: l.map dataTag
def pairs : Choices → Table
  | [] => []
  | (a,b)::l => tagged l.length a :: tagged l.length b :: pairs l
def goal (x : Choices) (u : L) := (List.range x.length).map mark ++ u.map dataTag

def Selected (rows : Table) (u : L) (q : Nat) :=
  ∃ r : Table, r.Sublist rows ∧ r.length = q ∧ Bag r.flatten u

variable {x : Choices} {t u : L} {r : Table}
theorem map_s {α β : Type} (l : List α) (g : α → β) (f : β → Int) :
    S (l.map g) f = S l (fun i => f (g i)) := by simp [S,Function.comp_def]
theorem tagged_s (k : Nat) (a : L) (r : Table) (f : Vec) :
    S ((tagged k a)::r).flatten f =
    f (mark k) + S a (fun i => f (dataTag i)) + S r.flatten f := by
  rw [List.flatten_cons,s_append, tagged,s_cons,map_s]
theorem goal_s (x : Choices) (u : L) (f : Vec) :
    S (goal x u) f = S (List.range x.length) (fun i => f (mark i)) +
      S u (fun i => f (dataTag i)) := by rw [goal,s_append,map_s,map_s]

def Decomp (x : Choices) (t : L) (r : Table) :=
  r.Sublist (pairs x) ∧ r.length = x.length ∧ Bag r.flatten (goal x t)
theorem extend {a b c : L} (h : Decomp x t r) (hc : c = a ∨ c = b) :
    Decomp ((a,b)::x) (c++t) (tagged x.length c::r) := by
  obtain ⟨hs,hl,he⟩ := h
  refine ⟨?_,by simp [hl],?_⟩
  · rw [pairs]; rcases hc with rfl|rfl
    · exact (hs.cons _).cons₂ _
    · exact (hs.cons₂ _).cons _
  · intro f; rw [tagged_s,he,goal_s,goal_s,List.length_cons,List.range_succ,
      s_append,s_append,s_cons,s_nil]; omega

theorem choose_pair (h : Pick x t) : ∃ r, Decomp x t r := by
  induction h with
  | nil => exact ⟨[],.slnil,rfl,fun _ => rfl⟩
  | yes _ ih =>
    obtain ⟨r,hr⟩ := ih; exact ⟨_,extend hr (Or.inl rfl)⟩
  | no _ ih =>
    obtain ⟨r,hr⟩ := ih; exact ⟨_,extend hr (Or.inr rfl)⟩

theorem tagged_point (k i : Nat) (a : L) (r : Table) :
    S ((tagged k a)::r).flatten (point (mark i)) =
    (if i=k then 1 else 0) + S r.flatten (point (mark i)) := by
  have e : (fun j => point (mark i) (dataTag j)) = (fun _ => (0 : Int)) := by
    funext j; unfold point mark dataTag; split <;> omega
  rw [tagged_s,e,s_const,Int.mul_zero,Int.add_zero]
  unfold point mark; split <;> split <;> omega

theorem no_mark (h : r.Sublist (pairs x)) (i : Nat) (hi : x.length ≤ i) :
    S r.flatten (point (mark i)) = 0 := by
  induction x generalizing r with
  | nil => rw [pairs] at h; cases h; rfl
  | cons p l ih =>
    rcases p with ⟨a,b⟩; rw [pairs] at h; rw [List.length_cons] at hi
    have ne : i ≠ l.length := by omega
    rcases List.sublist_cons_iff.mp h with g|⟨z,rfl,g⟩
    · rcases List.sublist_cons_iff.mp g with ht|⟨v,rfl,ht⟩
      · exact ih ht (by omega)
      · rw [tagged_point,if_neg ne,ih ht (by omega)]; rfl
    · rw [tagged_point,if_neg ne,Int.zero_add]
      rcases List.sublist_cons_iff.mp g with ht|⟨v,rfl,ht⟩
      · exact ih ht (by omega)
      · rw [tagged_point,if_neg ne,ih ht (by omega)]; rfl

theorem extract (h : r.Sublist (pairs x))
    (counts : ∀ i, i < x.length → S r.flatten (point (mark i)) = 1) :
    ∃ t, Pick x t ∧ Bag r.flatten (goal x t) := by
  induction x generalizing r with
  | nil => rw [pairs] at h; cases h; exact ⟨_,.nil,fun _ => rfl⟩
  | cons p l ih =>
    rcases p with ⟨a,b⟩; rw [pairs] at h
    have top := counts l.length (by simp)
    have key : ∃ c z, (c = a ∨ c = b) ∧ z.Sublist (pairs l) ∧ r = tagged l.length c::z := by
      rcases List.sublist_cons_iff.mp h with g|⟨z,rfl,g⟩
      · rcases List.sublist_cons_iff.mp g with ht|⟨v,rfl,ht⟩
        · rw [no_mark ht _ (by omega)] at top; contradiction
        · exact ⟨_,_,Or.inr rfl,ht,rfl⟩
      · rcases List.sublist_cons_iff.mp g with ht|⟨v,rfl,ht⟩
        · exact ⟨_,_,Or.inl rfl,ht,rfl⟩
        · rw [tagged_point,tagged_point,no_mark ht _ (by omega)] at top; simp at top
    obtain ⟨c,z,hc,hz,rfl⟩ := key
    have smaller : ∀ i, i < l.length → S z.flatten (point (mark i)) = 1 := by
      intro i hi
      have e := counts i (by simp; omega)
      rw [tagged_point, if_neg (by omega), Int.zero_add] at e; exact e
    obtain ⟨t,ht,he⟩ := ih hz smaller
    refine ⟨c++t,?_,?_⟩
    · rcases hc with rfl|rfl
      · exact .yes ht
      · exact .no ht
    · intro f; rw [tagged_s,he,goal_s,goal_s,List.length_cons,List.range_succ,
        s_append,s_append,s_cons,s_nil]; omega

theorem count_one {l : L} {i : Nat} (h : l.Nodup) (g : i ∈ l) : l.count i = 1 := by
  induction l with
  | nil => simp at g
  | cons a l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rw [List.count_cons]
    rcases List.mem_cons.mp g with e|e
    · subst i; simp [List.count_eq_zero.mpr ne]
    · have hne : a ≠ i := by intro hh; subst i; contradiction
      simp [hne,ih nd e]

theorem match_iff (x : Choices) (u : L) :
    Match x u ↔ Selected (pairs x) (goal x u) x.length := by
  constructor
  · rintro ⟨t,h,e⟩
    obtain ⟨r,s,l,b⟩ := choose_pair h
    exact ⟨r,s,l,fun f => by rw [b,goal_s,goal_s,e]⟩
  · rintro ⟨r,s,_,b⟩
    have cnt : ∀ i, i < x.length → S r.flatten (point (mark i)) = 1 := by
      intro i hi
      rw [b,goal_s]
      have e : (fun j => point (mark i) (dataTag j)) = (fun _ => (0 : Int)) := by
        funext j; unfold point mark dataTag; split <;> omega
      have a : (fun j => point (mark i) (mark j)) = point i := by
        funext j; unfold point mark; split <;> split <;> omega
      rw [e,a,s_const,pt_mem,count_one List.nodup_range (List.mem_range.mpr hi)]
      simp
    obtain ⟨t,h,e⟩ := extract s cnt
    refine ⟨t,h,?_⟩
    intro f
    let g : Vec := fun j => f (j/2)
    have eq : (fun j => g (dataTag j)) = f := by
      funext j; unfold g dataTag; rw [show 2*j/2 = j by omega]
    have hx := (e g).symm.trans (b g)
    rw [goal_s,goal_s,eq] at hx; omega
end MSVC.SAT

namespace MSVC.SAT
structure Raw where
  rows : Table
  goal : L
  q : Nat

def Raw.scale (r : Raw) := 1 + (r.goal ++ r.rows.flatten).sum + r.rows.flatten.length
def shift (m t : Nat) := m+2+t
theorem le_sum {i : Nat} {l : L} (h : i ∈ l) : i ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with e|e
    · omega
    · have := ih e; omega

theorem Raw.labels (R : Raw) {i : Nat} (h : i ∈ R.goal ++ R.rows.flatten) :
    label R.scale (shift R.scale i) := by
  have := le_sum h; unfold label shift p scale; omega

theorem flatlen {x : L} {l : Table} (h : x ∈ l) : x.length ≤ l.flatten.length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.flatten_cons,List.length_append]
    rcases List.mem_cons.mp h with e|e
    · subst x; omega
    · have := ih e; omega

def Raw.row (R : Raw) (x : {x // x ∈ R.rows}) : Row R.scale :=
  ⟨x.val.map (shift R.scale), by
    have h := flatlen x.property
    rw [List.length_map]; unfold p scale; omega,
   by
    intro i h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact R.labels (List.mem_append_right _ (List.mem_flatten.mpr ⟨x.val,x.property,ht⟩))⟩

def Raw.inst (R : Raw) : Instance R.scale :=
  ⟨by unfold scale; omega, R.q, R.goal.map (shift R.scale), by
    intro i h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact R.labels (List.mem_append_left _ ht), R.rows.attach.map R.row⟩

theorem row_tags (R : Raw) :
    R.inst.rows.map Row.tags = R.rows.map (fun l => l.map (shift R.scale)) := by
  change (R.rows.attach.map R.row).map Row.tags = _
  rw [List.map_map]
  exact List.attach_map_val (f := fun l : L => l.map (shift R.scale))

theorem eval_flat {m : Nat} (r : List (Row m)) (f : Vec) :
    evalTags r f = S (r.map Row.tags).flatten f := by
  unfold evalTags
  induction r with
  | nil => rfl
  | cons a r ih => rw [List.map_cons,List.flatten_cons,s_append,s_cons,ih]

theorem shift_eval {r : Table} {m : Nat} (f : Vec) :
    S (r.map (fun l => l.map (shift m))).flatten f =
    S r.flatten (fun t => f (shift m t)) := by
  induction r with
  | nil => rfl
  | cons a r ih => rw [List.map_cons,List.flatten_cons,List.flatten_cons,s_append,s_append,ih,map_s]

theorem raw_iff (R : Raw) : Selected R.rows R.goal R.q ↔ Cover R.inst := by
  constructor
  · rintro ⟨r,s,l,h⟩
    have hs := s.map (fun z => z.map (shift R.scale))
    rw [← row_tags R] at hs
    obtain ⟨w,hw,e⟩ := List.sublist_map_iff.mp hs
    have len := congrArg List.length e
    simp only [List.length_map] at len
    refine ⟨w,hw,len.symm.trans l,?_⟩
    intro f; rw [eval_flat,← e,shift_eval,h]
    exact (map_s R.goal (shift R.scale) f).symm
  · rintro ⟨w,s,l,h⟩
    have hs := s.map Row.tags
    rw [row_tags R] at hs
    obtain ⟨r,hr,e⟩ := List.sublist_map_iff.mp hs
    have len := congrArg List.length e
    simp only [List.length_map] at len
    refine ⟨r,hr,len.symm.trans l,?_⟩
    intro f
    let g : Vec := fun i => f (i - (R.scale+2))
    have eq : (fun t => g (shift R.scale t)) = f := by
      funext t; unfold g shift; rw [show R.scale+2+t-(R.scale+2)=t by omega]
    have he := h g
    rw [eval_flat,e,shift_eval,eq] at he
    exact he.trans ((map_s R.goal (shift R.scale) g).trans (by rw [eq]))

def build (F : Formula) : Raw :=
  ⟨pairs (options F),goal (options F) (occ F.vars),(options F).length⟩
theorem sat_tree (F : Formula) :
    Sat F ↔ GraphYes (vertices (build F).inst) (edges (build F).inst) (limit2 (build F).inst) :=
  (formula_iff F).trans ((match_iff _ _).trans ((raw_iff (build F)).trans (tree_iff _)))
end MSVC.SAT
#print axioms MSVC.SAT.sat_tree

/- ===================== 06  Machine.lean ===================== -/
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

/- ===================== 07  Primitives.lean ===================== -/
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

/- ===================== 08  Time.lean ===================== -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace MSVC.Cost
open SAT
-- Compile the dependent mathematical construction through plain lists.
variable {A X : Type} [Space A] [Plain A] [Space X] [Plain X]
theorem Fast.congr {f g : A → X} (h : Fast f) (eq : ∀ x, f x = g x) : Fast g :=
  (funext eq) ▸ h

def desc (n : Nat) := (indexed (List.replicate n false)).map (fun y => y.1+1)
theorem desc_succ (n : Nat) : desc (n+1) = (n+1)::desc n := by
  simp [desc, List.replicate_succ, indexed]
theorem Fast.descend {n : A → Nat} (hn : Fast n) : Fast (fun x => desc (n x)) :=
  (hn.dup (.lit false)).enum.map' (Fast.same.left.plus (.lit 1))
theorem t_sum (n : Nat) (f : Vec) : T n f = S (desc n) f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [T,ih,desc_succ,s_cons,Int.add_comm]
theorem drop_sum (n : Nat) (f : Vec) :
    slope n f = ((desc n).map (fun i => (f i - f (i+1)).toNat)).foldr Nat.max 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [slope,ih,desc_succ,List.map_cons,List.foldr_cons]
    exact Nat.max_comm ..
theorem pad_map (n : Nat) (v : Vec) (M : Nat) : pad v M n =
    ((desc n).map (fun i => List.replicate ((M : Int) - (v i - v (i+1))).toNat i)).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pad,ih,desc_succ,List.map_cons,List.flatten_cons]

def rowParams (m : Nat) (ts : L) :=
  let u := ts ++ List.replicate (p m-ts.length) (p m)
  u ++ u.map (mirror m)

theorem Fast.pp {n : A → Nat} (a : Fast n) : Fast (fun x => p (n x)) :=
  ((Fast.lit 2).times a).plus (.lit 2)
theorem Fast.dd {n : A → Nat} (a : Fast n) : Fast (fun x => D (n x)) :=
  (Fast.lit 2).times a.pp
theorem Fast.mirror' {n t : A → Nat} (a : Fast n) (b : Fast t) :
    Fast (fun x => mirror (n x) (t x)) := (a.dd.plus (.lit 1)).minus b
theorem Fast.rp {n : A → Nat} {l : A → L} (a : Fast n) (b : Fast l) :
    Fast (fun x => rowParams (n x) (l x)) := by
  have h := b.app ((a.pp.minus b.len).dup a.pp)
  exact h.app (h.map ((Fast.same.left.seq a).mirror' Fast.same.right))

variable {m : A → Nat} {I : (x : A) → Instance (m x)}
structure Ready (m : A → Nat) (I : (x : A) → Instance (m x)) : Prop where
  mfast : Fast m
  q : Fast (fun x => (I x).q)
  univList : Fast (fun x => (I x).U)
  rows : Fast (fun x => (I x).rows.map Row.tags)

theorem Ready.pull {Y : Type} [Space Y] [Plain Y] (h : Ready m I)
    {g : Y → A} (e : Fast g) : Ready (fun y => m (g y)) (fun y => I (g y)) :=
  ⟨e.seq h.mfast,e.seq h.q,e.seq h.univList,e.seq h.rows⟩

theorem Ready.mat (h : Ready m I) : Fast (fun x => (I x).rows.map params) := by
  have a := h.rows.map (k := fun x z => rowParams (m x) z)
    ((Fast.same.left.seq h.mfast).rp Fast.same.right)
  apply a.congr; intro x; rw [List.map_map]; rfl

theorem Ready.base' (h : Ready m I) : Fast (fun x => base (I x)) := by
  apply h.mat.flat.congr; intro x; rw [base,List.flatMap_def]

theorem Fast.pt {i t : A → Nat} (a : Fast i) (b : Fast t) :
    Fast (fun x => point (i x) (t x)) := a.condEq b (.lit 1) (.lit 0)
theorem Fast.tpt {i t : A → Nat} (a : Fast i) (b : Fast t) :
    Fast (fun x => T (t x) (point (i x))) := by
  have h := (Fast.lit 1).condLE a (a.condLE b (.lit (1 : Int)) (.lit 0)) (.lit 0)
  apply h.congr; intro x; rw [t_point]; split <;> simp_all
theorem Fast.pair' {i t : A → Nat} (d : Fast m) (a : Fast i) (b : Fast t) :
    Fast (fun x => pair (m x) (point (i x)) (t x)) :=
  (a.pt b).iadd (a.pt (d.mirror' b))

theorem Ready.vp (h : Ready m I) {i : A → Nat} (a : Fast i) :
    Fast (fun x => virtualProfile (I x) (i x)) := by
  have d := h.mfast
  have lay : Fast (fun x => layers (base (I x)) (i x)) := by
    unfold layers S; apply Fast.isum; apply Fast.map h.base'
    exact (Fast.same.left.seq a).tpt Fast.same.right
  have fill' := d.pp.int.imul (d.pair' a d.pp)
  have su : Fast (fun x => S (I x).U (adjusted (m x) (point (i x)))) := by
    unfold S; apply Fast.isum; apply Fast.map h.univList
    have e : Fast (fun x : A × Nat => m x.1) := Fast.same.left.seq d
    have j : Fast (fun x : A × Nat => i x.1) := Fast.same.left.seq a
    exact (e.pair' j Fast.same.right).isub (e.pair' j e.pp)
  exact a.condLE d.dd (lay.iadd ((h.q.int.imul ((a.tpt d.dd).isub fill')).isub su)) (.lit 0)

theorem Ready.w (h : Ready m I) : Fast (fun x => width (I x)) := by
  have e := h.pull (Fast.same (A := A × Nat)).left
  have i := (Fast.same (A := A × Nat)).right
  have g := h.mfast.dd.descend.map
    (k := fun x j => (virtualProfile (I x) j - virtualProfile (I x) (j+1)).toNat)
    (((e.vp i).isub (e.vp (i.plus (.lit 1)))).nat)
  exact g.mx.congr (fun x => (drop_sum _ _).symm)
theorem Ready.st (h : Ready m I) : Fast (fun x => stars (I x)) := by
  have e := h.pull (Fast.same (A := A × Nat)).left
  have i := (Fast.same (A := A × Nat)).right
  have g := h.mfast.dd.descend.map
    (k := fun x j => List.replicate ((width (I x) : Int) -
      (virtualProfile (I x) j - virtualProfile (I x) (j+1))).toNat j)
    (((e.w.int.isub ((e.vp i).isub (e.vp (i.plus (.lit 1))))).nat).dup i)
  exact g.flat.congr (fun x => (pad_map _ _ _).symm)
end MSVC.Cost

namespace MSVC.Cost
open SAT
variable {A : Type} [Space A] [Plain A]
variable {m : A → Nat} {I : (x : A) → Instance (m x)}
theorem Ready.limit (h : Ready m I) : Fast (fun x => limit2 (I x)) := by
  have d := h.mfast.dd
  have n : Fast (fun x => (I x).rows.length) := h.rows.len.congr (fun _ => List.length_map _)
  have ht : Fast (fun x => height (I x)) :=
    ((d.plus (.lit 2)).plus n).plus h.st.len
  have a : Fast (fun x => intercept (I x)) :=
    (Fast.lit 1).iadd (h.w.int.imul (d.int.iadd (.lit 1)))
  have c : Fast (fun x => cost2 (D (m x)) (line (intercept (I x)) (width (I x)))) := by
    let z := fun (x : A) (i : Nat) => line (intercept (I x)) (width (I x)) i
    have l : Fast (fun x : A × Nat => z x.1 x.2) :=
      (Fast.same.left.seq a).isub ((Fast.same.left.seq h.w.int).imul Fast.same.right.int)
    have b := d.descend.map (k := fun x i => z x i * z x i + z x i) ((l.imul l).iadd l)
    exact b.isum.congr (fun x => (t_sum _ _).symm)
  exact c.iadd ((Fast.lit 2).imul (ht.int.isub d.int))

theorem chain_star (n : Nat) : chain .tip (List.replicate n .tip) = B.star n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold chain at *; rw [List.replicate_succ,List.foldr_cons,ih,B.star]
theorem chain_cluster (ts : L) :
    chain .tip (ts.map (fun t => B.star (t-1))) = B.cluster ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => unfold chain at *; rw [List.map_cons,List.foldr_cons,ih,B.cluster]
theorem chain_rows {k : Nat} (rs : List (Row k)) :
    chain (B.star (D k+2)) ((rs.map params).map B.cluster) = B.rowsTree k rs := by
  induction rs with
  | nil => rfl
  | cons t ts ih => unfold chain at *; rw [List.map_cons,List.map_cons,List.foldr_cons,ih,B.rowsTree]
theorem chain_pack {k : Nat} (rs : List (Row k)) (ts : L) :
    chain (B.rowsTree k rs) (ts.map B.star) = B.packed rs ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => unfold chain at *; rw [List.map_cons,List.foldr_cons,ih,B.packed]
theorem Fast.star {n : A → Nat} (h : Fast n) : Fast (fun x => B.star (n x)) :=
  ((Fast.lit B.tip).joins (h.dup (.lit B.tip))).congr (fun _ => chain_star _)
theorem Ready.grow (h : Ready m I) : Fast (fun x => tree (I x)) := by
  have c : Fast B.cluster :=
    ((Fast.lit B.tip).joins (Fast.same.map' ((Fast.same.minus (.lit 1)).star))).congr chain_cluster
  have r := ((h.mfast.dd.plus (.lit 2)).star.joins (h.mat.map' c)).congr
    (g := fun x => B.rowsTree (m x) (I x).rows) (fun x => chain_rows _)
  exact (r.joins (h.st.map' (Fast.same.star))).congr (fun x => chain_pack _ _)

abbrev Output := L × List Edge × Int
def emit {k : Nat} (J : Instance k) : Output := (vertices J,edges J,limit2 J)
theorem Ready.output (h : Ready m I) : Fast (fun x => emit (I x)) := by
  have hv : Fast (fun x => vertices (I x)) := by
    apply h.grow.width.range.congr; intro x
    rw [vertices,B.interval]; exact List.range_eq_range'
  exact hv.fork (h.grow.trace.fork h.limit)

-- Dependent fields are proofs only. The machine works on the raw lists.
theorem raw_ready {r : A → Raw} (a : Fast (fun x => (r x).rows))
    (b : Fast (fun x => (r x).goal)) (c : Fast (fun x => (r x).q)) :
    Ready (fun x => (r x).scale) (fun x => (r x).inst) := by
  have m : Fast (fun x => (r x).scale) :=
    ((Fast.lit 1).plus (b.app a.flat).ns).plus a.flat.len
  refine ⟨m,c,?_,?_⟩
  · exact b.map (k := fun x j => shift (r x).scale j)
      (((Fast.same.left.seq m).plus (.lit 2)).plus Fast.same.right)
  · have g := a.map (k := fun x l => l.map (shift (r x).scale))
      (Fast.same.right.map (k := fun z j => shift (r z.1).scale j)
        (((Fast.same.left.left.seq m).plus (.lit 2)).plus Fast.same.right))
    exact g.congr (fun x => (row_tags _).symm)

abbrev Input := Nat × Choices
def formula (x : Input) : Formula := ⟨x.1,x.2⟩
def instanceOf (x : Input) := (build (formula x)).inst
def compile (x : Input) := emit (instanceOf x)
theorem table_eq (l : Choices) :
    ((indexed l).map (fun z => [tagged z.1 z.2.1,tagged z.1 z.2.2])).flatten = pairs l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a
    rw [indexed,List.map_cons,List.flatten_cons,ih,pairs]; rfl
theorem Fast.pairs' {l : A → Choices} (h : Fast l) : Fast (fun a => pairs (l a)) := by
  have d : Fast dataTag := (Fast.lit 2).times Fast.same
  have e : Fast mark := d.plus (.lit 1)
  have u : Fast (fun z : Nat × L × L => tagged z.1 z.2.1) :=
    (Fast.same.left.seq e).cons (Fast.same.right.left.map' d)
  have v : Fast (fun z : Nat × L × L => tagged z.1 z.2.2) :=
    (Fast.same.left.seq e).cons (Fast.same.right.right.map' d)
  exact (h.enum.map' (u.cons v.single)).flat.congr (fun x => table_eq _)

theorem compile_fast : Fast compile := by
  have f := (Fast.same (A := Input))
  have w : Fast (fun x : Input => occ x.2) := by
    have a := (f.right.map' (k := fun z => z.1 ++ z.2) (Fast.same.left.app Fast.same.right)).flat
    exact a.congr (fun x => List.flatMap_def.symm)
  have s : Fast (fun x : Input => slack (occ x.2)) :=
    w.map' (Fast.same.single.fork (.lit []))
  have c : Fast (fun x => options (formula x)) :=
    (f.left.range.fork f.left.range).cons (f.right.app s)
  have g : Fast (fun x => goal (options (formula x)) (occ x.2)) :=
    (c.len.range.map' (k := mark) (((Fast.lit 2).times Fast.same).plus (.lit 1))).app
      (w.map' (k := dataTag) ((Fast.lit 2).times Fast.same))
  exact (raw_ready (r := fun x => build (formula x)) c.pairs' g c.len).output
end MSVC.Cost
#print axioms MSVC.Cost.compile_fast

/- ===================== 09  Verifier.lean ===================== -/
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

/- ===================== 10  Triples.lean ===================== -/
set_option autoImplicit false
namespace MSVC.Cost
open SAT
-- Independent route for the original exact cover by three-sets problem.
-- Universe = {0,...,3q-1}. Rows are sets; invalid inputs are excluded by Valid3.
abbrev Three := Nat × Table
def Valid3 (x : Three) :=
  ∀ r ∈ x.2, r.length = 3 ∧ r.Nodup ∧ ∀ i ∈ r, i < 3*x.1
def X3C (x : Three) :=
  ∃ rs : Table, rs.Sublist x.2 ∧ ∀ i, i < 3*x.1 → rs.flatten.count i = 1
def asRaw (x : Three) : Raw := ⟨x.2,List.range (3*x.1),x.1⟩
def triples (x : Three) := emit (asRaw x).inst

theorem triple_length (rs : Table) (h : ∀ r ∈ rs, r.length = 3) :
    rs.flatten.length = 3*rs.length := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    rw [List.flatten_cons,List.length_append,ha,ih ht,List.length_cons,Nat.mul_succ];omega

theorem triple_embed (x : Three) (v : Valid3 x) :
    X3C x ↔ Selected x.2 (List.range (3*x.1)) x.1 := by
  constructor
  · rintro ⟨rs,s,h⟩
    have len := triple_length rs (fun r hr => (v r (s.subset hr)).1)
    obtain ⟨z,sub,e⟩ := take_once (t := rs.flatten) (r := List.range (3*x.1))
      List.nodup_range (fun i hi => List.count_pos_iff.mp (by rw [h i (List.mem_range.mp hi)];decide))
    have empty : z = [] := by
      cases z with
      | nil => rfl
      | cons i z =>
        obtain ⟨r,hr,hi⟩ := List.mem_flatten.mp (sub.subset List.mem_cons_self)
        have mem := (v _ (s.subset hr)).2.2 _ hi
        have eq := s_perm e (point i)
        rw [s_append,pt_mem,pt_mem,pt_mem,h i mem,count_one List.nodup_range (List.mem_range.mpr mem),
          List.count_cons] at eq
        simp at eq; omega
    subst z; rw [List.append_nil] at e
    have hl := e.length_eq; rw [List.length_range] at hl
    exact ⟨rs,s,by omega,s_perm e⟩
  · rintro ⟨rs,s,_,h⟩
    refine ⟨rs,s,?_⟩
    intro i hi; have e := h (point i)
    rw [pt_mem,pt_mem,count_one List.nodup_range (List.mem_range.mpr hi)] at e; omega

theorem triples_correct (x : Three) (h : Valid3 x) :
    X3C x ↔ GraphYes (triples x).1 (triples x).2.1 (triples x).2.2 := by
  exact (triple_embed x h).trans ((raw_iff (asRaw x)).trans (tree_iff (asRaw x).inst))

theorem triples_fast : Fast triples := by
  have x := Fast.same (A := Three)
  exact (raw_ready (r := asRaw) x.right (((Fast.lit 3).times x.left).range) x.left).output

-- Arbitrary deterministic polynomially many iterations on a bounded
-- register are allowed by the cost model. The cap and iteration count
-- are unary and are charged as part of the input.
theorem Fast.bounded_loop {A : Type} [Space A] {f : A → A} (h : Fast f) :
    Fast (fun x : (Nat × Nat) × A => (repeatBound f x.1.2 x.1.1 x.2).1) := by
  obtain ⟨c,p,rc,hp,hc⟩ := h
  have b := (hp.add .var).add (.const 1)
  refine ⟨_,_,.loop rc,((Poly.var.add (.const 1)).add (.mul .var b)).add .var,?_⟩
  rintro ⟨⟨n,k⟩,x⟩
  let N := n + k + wt x
  have sz : ∀ i, wt (repeatBound f k i x).1 ≤ N := by
    intro i
    induction i with
    | zero => change wt x ≤ N; unfold N; omega
    | succ i ih =>
      rw [repeatBound]; simp only; split
      · unfold N; omega
      · exact ih
  have run : ∀ i, loopCost f c k i x ≤ N+1+i*(p N+N+1) := by
    intro i; induction i with
    | zero => rw [loopCost]; unfold N; omega
    | succ i ih =>
      have e := hc (repeatBound f k i x).1; have m := hp.mono (sz i)
      have bk : k ≤ N := by unfold N; omega
      rw [loopCost,Nat.succ_mul]; omega
  have le := Nat.mul_le_mul_right (p N+N+1) (show n ≤ N by unfold N; omega)
  exact Nat.add_le_add (Nat.le_trans (run n) (Nat.add_le_add_left le _)) (sz n)

end MSVC.Cost
#print axioms MSVC.Cost.triples_correct
#print axioms MSVC.Cost.triples_fast

/- ===================== 11  Main.lean ===================== -/
/- 树上 Minimum Sum Vertex Cover 的最终结论。
   先看 explicit_reduction 的类型，再从 tree_msvc_np_hard 逆向阅读。
   NP 用多项式时间一致生成的 NAND 验证器定义。代价模型见 Machine.lean。
   两条独立路线分别从任意一致验证器以及标准三元集合精确覆盖出发。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC
-- Existence of an undirected walk with the indicated length.
inductive Walk (e : List Edge) : Nat → Nat → Nat → Prop where
  | here (v) : Walk e v v 0
  | edge {v w} : (v,w) ∈ e → Walk e v w 1
  | rev {v w k} : Walk e v w k → Walk e w v k
  | cat {u v w k j} : Walk e u v k → Walk e v w j → Walk e u w (k+j)

theorem Walk.lift {e f : List Edge} {v w k : Nat} (p : Walk e v w k)
    (h : ∀ x ∈ e, x ∈ f) : Walk f v w k := by
  induction p with
  | here => exact .here _
  | edge he => exact .edge (h _ he)
  | rev _ ih => exact .rev ih
  | cat _ _ a b => exact .cat a b

namespace B
variable {e : List Edge} {v : L} {i k : Nat}
theorem Rooted.count (h : Rooted v e i k) : e.length + 1 = v.length := by
  induction h with
  | leaf => rfl
  | bridge _ _ _ a b => rw [List.length_cons,List.length_append,List.length_append]; omega

theorem Rooted.near (h : Rooted v e i k) (x : Nat) (hx : x ∈ v) :
    ∃ d ≤ k, Walk e i x d := by
  induction h with
  | leaf v => simp at hx; subst x; exact ⟨0,by decide,.here _⟩
  | @bridge v w e f i j a b h1 h2 _ l r =>
    rcases List.mem_append.mp hx with hv|hw
    · obtain ⟨d,le,p⟩ := l hv
      exact ⟨d,by omega,p.lift (fun z hz => by simp [hz])⟩
    · obtain ⟨d,le,p⟩ := r hw
      refine ⟨1+d,by omega,Walk.cat (v := j) (.edge List.mem_cons_self) ?_⟩
      exact p.lift (fun z hz => by simp [hz])

-- Every edge is a cut edge. Its deletion admits a two-colouring that
-- separates its endpoints and is constant on every remaining edge.
def Cuts (e : List Edge) : Prop :=
  ∀ u w, (u,w) ∈ e → ∃ c : Nat → Bool, c u ≠ c w ∧
    ∀ a b, (a,b) ∈ e → (a,b) ≠ (u,w) → c a = c b

theorem rooted_cuts (t : B) (i : Nat) : Cuts (t.es i) := by
  induction t generalizing i with
  | tip => simp [es,Cuts]
  | join l r hl hr =>
    let j := i+l.size
    have left : ∀ a b, (a,b) ∈ l.es i → a < j ∧ b < j := by
      intro a b h
      have hh := (l.valid i).2 _ h
      simp only [mem] at hh; exact ⟨hh.1.2,hh.2.2⟩
    have right : ∀ a b, (a,b) ∈ r.es j → ¬a < j ∧ ¬b < j := by
      intro a b h
      have hh := (r.valid j).2 _ h
      simp only [mem] at hh; omega
    have ij : i < j := by unfold j; have := l.pos; omega
    change Cuts ((i,j)::(l.es i ++ r.es j))
    intro u w h
    rcases List.mem_cons.mp h with eq|h
    · cases eq
      refine ⟨fun z => decide (z < j),by simp [ij],?_⟩
      intro a b hab ne
      rcases List.mem_cons.mp hab with h|h
      · contradiction
      · rcases List.mem_append.mp h with h|h
        · simp [(left _ _ h).1,(left _ _ h).2]
        · simp [(right _ _ h).1,(right _ _ h).2]
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨c,ne,hc⟩ := hl i u w h
        refine ⟨fun z => if z < j then c z else c i,by simp [(left _ _ h).1,(left _ _ h).2,ne],?_⟩
        intro a b hab hn
        rcases List.mem_cons.mp hab with e|e
        · cases e; simp [ij]
        · rcases List.mem_append.mp e with e|e
          · simp [(left _ _ e).1,(left _ _ e).2,hc _ _ e hn]
          · simp [(right _ _ e).1,(right _ _ e).2]
      · obtain ⟨c,ne,hc⟩ := hr j u w h
        refine ⟨fun z => if z < j then c j else c z,by simp [(right _ _ h).1,(right _ _ h).2,ne],?_⟩
        intro a b hab hn
        rcases List.mem_cons.mp hab with e|e
        · cases e; simp [ij]
        · rcases List.mem_append.mp e with e|e
          · simp [(left _ _ e).1,(left _ _ e).2]
          · simp [(right _ _ e).1,(right _ _ e).2,hc _ _ e hn]

theorem simple (t : B) (i : Nat) : (t.es i).Nodup ∧
    ∀ e ∈ t.es i, e.1 < e.2 := by
  induction t generalizing i with
  | tip => simp [es]
  | join l r a b =>
    obtain ⟨al,bl⟩ := a i
    obtain ⟨ar,br⟩ := b (i+l.size)
    have sep : ∀ e ∈ l.es i, e.2 < i+l.size := by
      intro e h; exact ((l.mem _ _).mp ((l.valid i).2 e h).2).2
    have gt : ∀ e ∈ r.es (i+l.size), i+l.size ≤ e.1 := by
      intro e h; exact ((r.mem _ _).mp ((r.valid _).2 e h).1).1
    have := l.pos
    rw [es,List.nodup_cons,List.forall_mem_cons]
    refine ⟨⟨?_,List.pairwise_append.mpr ⟨al,ar,?_⟩⟩,by simp [this],?_⟩
    · intro h; rcases List.mem_append.mp h with h|h
      · have := sep _ h; simp at this
      · have := gt _ h; simp at this; omega
    · intro x hx y hy e; subst y; have := sep _ hx
      have := gt _ hy; have := bl _ hx; omega
    · intro e he; rcases List.mem_append.mp he with h|h
      · exact bl e h
      · exact br e h
end B

def Tree6 (vs : L) (es : List Edge) : Prop :=
  Valid vs es ∧ vs ≠ [] ∧ es.Nodup ∧ (∀ e ∈ es, e.1 < e.2) ∧
  es.length+1 = vs.length ∧ B.Cuts es ∧
  ∀ u ∈ vs, ∀ v ∈ vs, ∃ k ≤ 6, Walk es u v k

theorem smallTree {m : Nat} (I : Instance m) : Tree6 (vertices I) (edges I) := by
  obtain ⟨k,hk,h⟩ := tree_structure I
  obtain ⟨nd,ord⟩ := (tree I).simple 0
  refine ⟨(realizes_tree I).valid,?_,nd,ord,h.count,(tree I).rooted_cuts 0,?_⟩
  · have := h.count; intro e; rw [e,List.length_nil] at this; omega
  · intro u hu v hv
    obtain ⟨a,ha,wu⟩ := h.near _ hu
    obtain ⟨b,hb,wv⟩ := h.near _ hv
    exact ⟨a+b,by omega,wu.rev.cat wv⟩

namespace Cost
open SAT
-- K is a doubled budget. GraphYes compares 2 * sum min(rank u,rank v) with K.
def TreeMSVC (o : Output) : Prop := Tree6 o.1 o.2.1 ∧ GraphYes o.1 o.2.1 o.2.2
theorem ordinary_budget (o : Output) :
    TreeMSVC o ↔ Tree6 o.1 o.2.1 ∧ ∃ order : L,
      order.Perm o.1 ∧ graphScore order o.2.1 ≤ o.2.2 / 2 := by
  unfold TreeMSVC GraphYes
  constructor
  · rintro ⟨t,ws,p,h⟩; exact ⟨t,ws,p,by omega⟩
  · rintro ⟨t,ws,p,h⟩; exact ⟨t,ws,p,by omega⟩

theorem compile_tree (x : Input) : Tree6 (compile x).1 (compile x).2.1 :=
  smallTree (instanceOf x)
theorem compile_iff (x : Input) : Sat (formula x) ↔ TreeMSVC (compile x) := by
  have h := sat_tree (formula x)
  exact ⟨fun e => ⟨compile_tree x,h.mp e⟩,fun e => h.mpr e.2⟩
theorem original_x3c (x : Three) (h : Valid3 x) : X3C x ↔ TreeMSVC (triples x) :=
  ⟨fun e => ⟨smallTree (asRaw x).inst,(triples_correct x h).mp e⟩,fun e => (triples_correct x h).mpr e.2⟩

def Reduces (L : Language) (Q : Output → Prop) :=
  ∃ f : Bits → Output, Fast f ∧ ∀ w, L w ↔ Q (f w)
def NPHard (Q : Output → Prop) := ∀ L : Language, NP L → Reduces L Q

def reduce (G : Nat → Circuit) (w : Bits) := compile (runCircuit G w)
theorem reduce_correct (G : Nat → Circuit) (valid : ∀ n, ValidCircuit n (G n)) (w : Bits) :
    accepts (G w.length) w ↔ TreeMSVC (reduce G w) := by
  have v := tseitin_inside (w := w) (valid w.length)
  exact ((tseitin_iff _ _).trans (cnf_iff v)).trans (compile_iff (runCircuit G w))

theorem tree_msvc_np_hard : NPHard TreeMSVC := by
  rintro L ⟨G,h,v,e⟩
  exact ⟨reduce G,(circuit_fast h).seq compile_fast, fun w => (e w).trans (reduce_correct G v w)⟩

-- Expose the cost and output bounds and the valid promise on NO inputs too.
theorem explicit_reduction (L : Language) (h : NP L) :
    ∃ (f : Bits → Output) (c : Bits → Nat) (p : Nat → Nat),
      Run f c ∧ Poly p ∧ ∀ w, c w + wt (f w) ≤ p w.length ∧
      Tree6 (f w).1 (f w).2.1 ∧ (L w ↔ GraphYes (f w).1 (f w).2.1 (f w).2.2) := by
  obtain ⟨G,hg,v,e⟩ := h
  have speed : Fast (reduce G) := (circuit_fast hg).seq compile_fast
  obtain ⟨c,p,rc,pp,hp⟩ := speed
  refine ⟨reduce G,c,_,rc,pp.comp (Poly.var.add .var),?_⟩
  intro w
  have len : wt w = w.length + w.length := by
    clear hp e
    induction w with
    | nil => rfl
    | cons x l ih =>
      have hw : wt x = 1 := rfl
      rw [wc,List.length_cons,hw]; omega
  have bound := hp w; rw [len] at bound
  have treeOk : Tree6 (reduce G w).1 (reduce G w).2.1 := compile_tree (runCircuit G w)
  have corr := (e w).trans (reduce_correct G v w)
  exact ⟨bound,treeOk,fun h => (corr.mp h).2,fun h => corr.mpr ⟨treeOk,h⟩⟩
end Cost
end MSVC
#print axioms MSVC.smallTree
#print axioms MSVC.Cost.original_x3c
#print axioms MSVC.Cost.ordinary_budget
#check MSVC.Cost.tree_msvc_np_hard
#check MSVC.Cost.explicit_reduction
#print axioms MSVC.Cost.tree_msvc_np_hard
#print axioms MSVC.Cost.explicit_reduction
