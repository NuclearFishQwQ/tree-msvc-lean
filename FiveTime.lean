import FiveScan
import FiveCenter

/- Executable operation counts for a word RAM. A tick is one invocation of
   a bounded straight-line block (tree/list constructor, array cell, or DP
   update). Array initialization is charged per cell. The input tree is
   already in B form. No time for proof evaluation or for printing is charged. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace MSVC.Five
open B

structure Meter (α : Type) where
  out : α
  ticks : Nat
deriving Repr

def measure (op : Nat → Nat → Nat) (base : Nat) : MSVC.B → Meter Nat
  | .tip => ⟨base,1⟩
  | .join l r =>
    let a := measure op base l
    let b := measure op base r
    ⟨op a.out b.out, a.ticks+b.ticks+1⟩

def depth := measure (fun a b => max a (b+1)) 0
def volume := measure (· + ·) 1

theorem measures (t : MSVC.B) :
    (depth t).out = t.dep ∧ (volume t).out = t.size ∧
    (depth t).ticks + 1 = 2*t.size ∧ (volume t).ticks + 1 = 2*t.size := by
  unfold depth volume
  induction t with
  | tip => decide
  | join l r a b =>
    simp only [measure,dep,size]; rw [a.1,b.1,a.2.1,b.2.1]; omega

def peelM : MSVC.B → Meter (MSVC.B × MSVC.B)
  | .tip => ⟨(.tip,.tip),1⟩
  | .join l r =>
    let d := depth r
    if 2 ≤ d.out then ⟨(l,r),d.ticks+1⟩
    else
      let w := peelM l
      ⟨(.join w.out.1 r,w.out.2),d.ticks+w.ticks+1⟩

theorem peel_cost (t : MSVC.B) : (peelM t).out = peel t ∧ (peelM t).ticks ≤ 2*t.size := by
  induction t with
  | tip => exact ⟨rfl,by decide⟩
  | join l r a _ =>
    have d := measures r
    simp only [peelM,peel,d.1,size,a.1]
    split <;> exact ⟨rfl,by dsimp only; omega⟩

def centerM : Nat → MSVC.B → Meter (MSVC.B × MSVC.B)
  | 0, t => ⟨(t,.tip),1⟩
  | _+1, .tip => ⟨(.tip,.tip),1⟩
  | f+1, .join l r =>
    let t := MSVC.B.join l r
    let d := depth t
    if 3 ≤ d.out then
      let z := peelM t
      let e := depth z.out.2
      if 3 ≤ e.out then
        let w := centerM f (.join z.out.2 z.out.1)
        ⟨w.out,d.ticks+z.ticks+e.ticks+w.ticks+1⟩
      else ⟨z.out,d.ticks+z.ticks+e.ticks+1⟩
    else ⟨(l,r),d.ticks+1⟩

theorem center_cost (f : Nat) (t : MSVC.B) :
    (centerM f t).out = center f t ∧ (centerM f t).ticks ≤ (6*f+1)*t.size := by
  induction f generalizing t with
  | zero => simp [centerM,center]; exact t.pos
  | succ f ih =>
    cases t with
    | tip => simp [centerM,center,size]
    | join l r =>
      let t := MSVC.B.join l r
      have d := measures t
      have z := peel_cost t
      have e := measures (peel t).2
      have pos := t.pos
      have non := Nat.zero_le ((6*f+1)*t.size)
      rw [show 6*(f+1)+1 = 6*f+1+6 by omega,Nat.add_mul]
      rw [centerM,center]
      dsimp only
      unfold t at *
      simp only [d.1,z.1,e.1]
      split
      · rename_i big
        have sz := (peeled _ big).size
        split
        · have rec := ih (MSVC.B.join (peel (l.join r)).2 (peel (l.join r)).1)
          have hh := rec.2
          rw [size,Nat.add_comm (peel (l.join r)).2.size,← sz] at hh
          exact ⟨rec.1,by dsimp only; omega⟩
        · exact ⟨rfl,by dsimp only; omega⟩
      · exact ⟨rfl,by dsimp only; omega⟩

def sizesM : MSVC.B → Meter L
  | .tip => ⟨[],1⟩
  | .join l r =>
    let z := sizesM l
    let d := volume r
    ⟨d.out::z.out,z.ticks+d.ticks+1⟩

theorem sizes_cost (t : MSVC.B) : (sizesM t).out = sizes t ∧ (sizesM t).ticks ≤ 2*t.size := by
  induction t with
  | tip => exact ⟨rfl,by decide⟩
  | join l r a _ =>
    have d := measures r
    simp only [sizesM,sizes,d.2.1,a.1,size]
    exact ⟨by simp,by omega⟩

-- Compute both the sum of branch sizes and the number of branches once.
def stats : L → Meter (Nat × Nat)
  | [] => ⟨(0,0),1⟩
  | x::xs =>
    let z := stats xs
    ⟨(z.out.1+x,z.out.2+1),z.ticks+1⟩

theorem stats_spec (A : L) :
    (stats A).out = (A.sum,A.length) ∧ (stats A).ticks = A.length+1 := by
  induction A with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs h => simp [stats,h.1,h.2,Nat.add_comm]

-- The array has a single owner during filling. It is then never mutated.
def fillM (a : Array Nat) : L → Meter (Array Nat)
  | [] => ⟨a,1⟩
  | t::ts =>
    let z := fillM (a.modify t (· + 1)) ts
    ⟨z.out,z.ticks+1⟩

def tableM (n : Nat) (A : L) :=
  let z := fillM (Array.replicate (n+1) 0) A
  Meter.mk z.out (z.ticks + (n+1))

theorem table_spec (n : Nat) (A : L) :
    (tableM n A).out = table n A ∧ (tableM n A).ticks = A.length+n+2 := by
  have aux (ts : L) (a : Array Nat) :
      (fillM a ts).out = fill a ts ∧ (fillM a ts).ticks = ts.length+1 := by
    induction ts generalizing a with
    | nil => exact ⟨rfl,rfl⟩
    | cons t ts h => simp only [fillM,fill,List.length_cons,(h _).1,(h _).2] <;> simp
  simp only [tableM,table,(aux _ _).1,(aux _ _).2]; exact ⟨by simp,by omega⟩

def sweepM (a b : Nat) (ha hb : Array Nat) : Nat → Meter State
  | 0 => ⟨{},1⟩
  | i+1 =>
    let z := sweepM a b ha hb i
    ⟨step a b i (ha.getD (i+1) 0) (hb.getD (i+1) 0) z.out,z.ticks+1⟩

theorem sweep_spec (a b : Nat) (ha hb : Array Nat) (n : Nat) :
    (sweepM a b ha hb n).out = sweep a b ha hb n ∧ (sweepM a b ha hb n).ticks = n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [sweepM,sweep,ih.1,ih.2]

def solveM (A B : L) : Meter (Option Pick) :=
  let x := stats A
  let y := stats B
  let n := x.out.1+y.out.1+1
  let a := tableM n A
  let b := tableM n B
  let l := sweepM x.out.2 y.out.2 a.out b.out n
  let r := sweepM y.out.2 x.out.2 b.out a.out n
  let w := cheaper (total l.out) ((total r.out).map fun p => ⟨p.q,p.p,p.val⟩)
  ⟨w,x.ticks+y.ticks+a.ticks+b.ticks+l.ticks+r.ticks+1⟩

theorem solve_cost (A B : L) (ha : Pos A) (hb : Pos B) :
    (solveM A B).out = solve5 A B ∧ (solveM A B).ticks ≤ 6*bound A B+7 := by
  have := sz ha
  have := sz hb
  simp only [solveM,solve5,bound,(stats_spec _).1,(stats_spec _).2,(table_spec _ _).1,
    (table_spec _ _).2,(sweep_spec _ _ _ _ _).1,(sweep_spec _ _ _ _ _).2]
  exact ⟨by simp,by omega⟩

def run : MSVC.B → Meter (Option Pick)
  | .tip => ⟨some ⟨0,0,0⟩,1⟩
  | .join l r =>
    let z := centerM 6 (.join l r)
    let a := sizesM z.out.1
    let b := sizesM z.out.2
    let w := solveM a.out b.out
    ⟨w.out,z.ticks+a.ticks+b.ticks+w.ticks+1⟩
end MSVC.Five
