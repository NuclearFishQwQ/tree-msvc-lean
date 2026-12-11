import Gadget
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
