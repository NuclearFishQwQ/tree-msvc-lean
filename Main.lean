import Verifier
import Triples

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
