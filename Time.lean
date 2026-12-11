import Formula
import Primitives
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
