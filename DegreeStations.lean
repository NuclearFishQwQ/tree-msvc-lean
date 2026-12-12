import DegreeArithmetic
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace MSVC.Degree
open B

def Label (d : Nat) (j : Option Nat) := ∀ a, j = some a → 1 ≤ a ∧ a ≤ d

def satellites (d r : Nat) (j : Option Nat) : L :=
  match j with
  | none => List.replicate (dimensionCap d-r) (middle d)
  | some a => (middle d-a)::(middle d+a)::List.replicate (dimensionCap d-r-2) (middle d)

def effect (d : Nat) (j : Option Nat) (f : Vec) : Int :=
  match j with | none => 0 | some a => pairDelta d f a

theorem sat_length {d r : Nat} (hr : r ≤ 2) {j : Option Nat} (hj : Label d j) :
    (satellites d r j).length + r = dimensionCap d := by
  cases j with
  | none => simp [satellites,dimensionCap]; omega
  | some a =>
    have ha := hj a rfl
    have hh : r+2 ≤ dimensionCap d := by unfold dimensionCap; omega
    simp only [satellites,List.length_cons,List.length_replicate]
    omega

theorem sat_pos_le {d r t : Nat} {j : Option Nat} (hj : Label d j)
    (ht : t ∈ satellites d r j) : 1 ≤ t ∧ t ≤ dimensionCap d := by
  cases j with
  | none =>
    have eq := (List.mem_replicate.mp ht).2
    subst t; unfold middle dimensionCap; omega
  | some a =>
    have h := hj a rfl
    simp only [satellites,List.mem_cons] at ht
    rcases ht with e | e | e
    · subst t; unfold middle dimensionCap; omega
    · subst t; unfold middle dimensionCap; omega
    · have eq := (List.mem_replicate.mp e).2
      subst t; unfold middle dimensionCap; omega

theorem sat_sum {d r : Nat} {j : Option Nat} (hr : r ≤ 2) (hj : Label d j) (f : Vec) :
    S (satellites d r j) f = ((dimensionCap d-r : Nat) : Int)*f (middle d) + effect d j f := by
  cases j with
  | none => simp [satellites,effect,s_repl]
  | some a =>
    have ha := hj a rfl
    have len : ((dimensionCap d-r:Nat):Int) = ((dimensionCap d-r-2:Nat):Int)+2 := by
      have hh : r+2 ≤ dimensionCap d := by unfold dimensionCap; omega
      omega
    rw [len, Int.add_mul]
    simp only [satellites,s_cons,s_repl,effect,pairDelta,Int.add_assoc,show (2 : Int) = 1+1 by decide,Int.add_mul,Int.one_mul]
    omega

theorem effect_idx {d : Nat} {j : Option Nat} (h : Label d j) : effect d j idx = 0 := by
  cases j with
  | none => rfl
  | some a => exact delta_idx (h a rfl).2

def shortfall (d t : Nat) : Int := (middle d-t : Nat)

theorem satellite_shortfall {d r : Nat} {j : Option Nat} (hj : Label d j) :
    S (satellites d r j) (shortfall d) ≤ (d : Int) := by
  cases j with
  | none => simp [satellites,s_repl,shortfall]
  | some a =>
    have ha := hj a rfl
    simp only [satellites,s_cons,s_repl,shortfall,Nat.sub_self,Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),
      Int.natCast_zero,Int.mul_zero,Int.add_zero]
    unfold middle
    omega

theorem sublist_price {d r : Nat} {j : Option Nat} {u v : L} (hj : Label d j)
    (p : (u++v).Perm (satellites d r j)) :
    (u.length : Int)*middle d - d ≤ S u idx := by
  have le : S u (fun _ => (middle d : Int)) ≤ S u (fun t => idx t + shortfall d t) := by
    apply s_le
    intro t _
    unfold idx shortfall
    omega
  rw [s_const,s_add] at le
  have pos : 0 ≤ S v (shortfall d) := by
    have q := s_le (xs:=v) (f:=fun _ => 0) (g:=shortfall d) (by
      intro t _; change (0:Int) ≤ shortfall d t; unfold shortfall; omega)
    simpa [s_const] using q
  have full := s_perm p (shortfall d)
  rw [s_append] at full
  have cap := satellite_shortfall (r:=r) hj
  omega

def localLoss (d : Nat) (u : L) (b : Nat) :=
  S u idx + (b : Int)*middle d - T (u.length+b) idx

theorem local_loss {d r b : Nat} {j : Option Nat} {u v : L}
    (hr : r ≤ 2) (hb : b ≤ r) (hj : Label d j) (p : (u++v).Perm (satellites d r j)) :
    0 ≤ localLoss d u b ∧
      (localLoss d u b = 0 ↔ u.length+b = 0 ∨ u.length+b = dimensionCap d) := by
  have n := p.length_eq
  have nl := sat_length hr hj
  rw [List.length_append] at n
  have dh : (dimensionCap d : Int)+1 = 2*(middle d : Int) := by
    simp [dimensionCap,middle,Int.add_mul,Int.mul_add]; omega
  have tf := t_idx (dimensionCap d)
  unfold tri at tf
  rw [dh, ← Int.mul_assoc,Int.mul_comm _ (2 : Int),Int.mul_assoc] at tf
  have tf' : T (dimensionCap d) idx = (dimensionCap d : Int)*middle d := by omega
  by_cases h0 : u.length+b=0
  · have e : u=[] := List.length_eq_zero_iff.mp (by omega)
    have b0 : b=0 := by omega
    subst u; subst b
    simp [localLoss,T]
  by_cases hD : u.length+b=dimensionCap d
  · have e : v=[] := List.length_eq_zero_iff.mp (by omega)
    have br : b=r := by omega
    subst v; subst b
    simp only [List.append_nil] at p
    have h := s_perm p idx
    rw [sat_sum hr hj,effect_idx hj,Int.add_zero] at h
    unfold localLoss
    rw [h,hD,tf']
    change 0 ≤ ((dimensionCap d-r:Nat):Int)*middle d + (r:Int)*middle d -
      (dimensionCap d:Int)*middle d ∧ _
    rw [← Int.add_mul]
    have ee : ((dimensionCap d-r:Nat):Int)+(r:Int) = dimensionCap d := by
      unfold dimensionCap; omega
    simp [ee,idx,← Int.add_mul]
  have li := sublist_price hj p
  let s := u.length+b
  have seq : s=u.length+b := rfl
  change s ≠ 0 at h0
  change s ≠ dimensionCap d at hD
  have sv : s+v.length = (satellites d r j).length+b := by omega
  have srange : s < dimensionCap d := by omega
  have ss : (1 : Int) ≤ (s : Int) := by omega
  have sd : (s : Int)+1 ≤ (dimensionCap d : Int) := by omega
  have mul := Int.mul_nonneg (show 0 ≤ (s : Int)-1 by omega)
    (show 0 ≤ (dimensionCap d : Int)-(s : Int)-1 by omega)
  have mul' : (dimensionCap d : Int)-1 ≤ (s : Int)*((dimensionCap d : Int)-s) := by
    simp only [Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one] at mul ⊢
    omega
  have bd : (2 : Int)*d+2 = (dimensionCap d : Int)-1 := by simp [dimensionCap,Int.natCast_add,Int.natCast_mul]; omega
  have rel : (s : Int)*((dimensionCap d : Int)-s) =
      2*((s : Int)*middle d) - (s : Int)*((s : Int)+1) := by
    have h := congrArg (fun x : Int => (s : Int)*x) dh
    simp only [Int.mul_add,Int.mul_sub,Int.mul_one] at h ⊢
    rw [← Int.mul_assoc,Int.mul_comm (s:Int) 2,Int.mul_assoc] at h
    omega
  have ti := t_idx s
  unfold tri at ti
  have bb : (s : Int)*middle d = (u.length : Int)*middle d + (b : Int)*middle d := by
    rw [seq,Int.natCast_add,Int.add_mul]
  have strict : 0 < localLoss d u b := by
    change 0 < S u idx + (b : Int)*middle d - T s idx
    omega
  change _ ∧ (_ ↔ s=0 ∨ s=dimensionCap d)
  exact ⟨by omega,by omega⟩

end MSVC.Degree
