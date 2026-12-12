import DegreeBounds
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MSVC.Degree
open B

theorem int_s_le {A : Type} {xs : List A} {f : A → Int} (m : Int)
    (h : ∀ a ∈ xs, f a ≤ m) : S xs f ≤ (xs.length : Int)*m := by
  rw [← s_const]
  exact s_le h

theorem point_cap (i : Nat) (xs : L) :
    0 ≤ mass xs (point i) ∧ mass xs (point i) ≤ xs.length := by
  constructor
  · exact layers_nonneg _ _
  · have h := int_s_le (xs:=xs) (f:=fun a => T a (point i)) 1
      (fun a _ => by dsimp; rw [t_point]; split <;> omega)
    simpa [mass] using h

theorem part_cap (i a : Nat) (u v ts : L) :
    mass (part u v ts a) (point i) ≤ 1+(u.length:Int)+v.length := by
  rw [part,mass_cons,mass_shape,t_point]
  have u1 := int_s_le (xs:=u) (f:=fun t => T (t-1) (point i)) 1
    (by intro t _; dsimp; rw [t_point]; split <;> omega)
  have v1 := int_s_le (xs:=v) (f:=fun t => T t (point i)) 1
    (by intro t _; dsimp; rw [t_point]; split <;> omega)
  split <;> omega

theorem phase_cap {d l : Nat} {xs : L} (h : Tags d xs) (hl : l≤1) (i : Nat) (on : Bool) :
    mass (phase d l xs on) (point i) ≤ (2*((dimensionCap d:Int)+1))*xs.length := by
  induction xs generalizing l with
  | nil => simp [phase]
  | cons j js ih =>
    have a := sat_length (r:=l+1) (by omega) (label_some (h _ List.mem_cons_self))
    have b := sat_length (r:=flag js+1) (by have := flag_le js; omega) (label_none d)
    change (odd d l j).length+(l+1)=dimensionCap d at a
    change (even d js).length+(flag js+1)=dimensionCap d at b
    have tail := ih (l:=1) (fun j h' => h j (List.mem_cons_of_mem _ h')) (by decide)
    have p := part_cap i 0 [] (odd d l j) (odd d l j)
    have q := part_cap i 0 [] (even d js) (even d js)
    have r := part_cap i (dimensionCap d) (odd d l j) [] (odd d l j)
    have s := part_cap i (dimensionCap d) (even d js) [] (even d js)
    simp only [List.length_nil,Int.natCast_zero,Int.zero_add,Int.add_zero] at p q r s
    rw [Int.mul_add,Int.mul_one] at tail
    cases on <;> simp only [phase,Bool.false_eq_true,if_false,Bool.true_eq,if_true,
      mass_append,station,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one] <;> omega

theorem base_cap {d : Nat} {xs : List L} (ok : ∀ a ∈ xs, Tags d a) (i : Nat) :
    0 ≤ baseMass d xs (point i) ∧ baseMass d xs (point i) ≤
      2*((dimensionCap d : Int)+1)*(units xs:Int) := by
  induction xs with
  | nil => simp [baseMass,units]
  | cons a xs ih =>
    obtain ⟨nn,ub⟩ := ih (fun a h => ok a (List.mem_cons_of_mem _ h))
    have p := phase_cap (l:=0) (ok _ List.mem_cons_self) (by decide) i false
    have q := (point_cap i (phase d 0 a false)).1
    simp only [baseMass,units,s_cons,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at *
    omega

theorem point_range (i j : Nat) : 0 ≤ point i j ∧ point i j ≤ 1 := by
  unfold point; split <;> omega

theorem delta_cap (d i j : Nat) : -2 ≤ pairDelta d (point i) j ∧ pairDelta d (point i) j ≤ 2 := by
  have := point_range i (middle d-j)
  have := point_range i (middle d+j)
  have := point_range i (middle d)
  unfold pairDelta; omega

theorem target_cap (d i : Nat) (ts : L) :
    -(2*(ts.length:Int)) ≤ S ts (pairDelta d (point i)) ∧
    S ts (pairDelta d (point i)) ≤ 2*(ts.length:Int) := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    have := delta_cap d i a
    simp only [s_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add] at *
    omega

def vbound (I : Input) := 2*(dimensionCap I.d+1)*units I.items + 2*I.target.length

theorem virtual_cap (I : Input) (i : Nat) :
    -(vbound I:Int) ≤ virtual I i ∧ virtual I i ≤ vbound I := by
  have b := base_cap (fun a h => (I.item_ok a h).2) (d:=I.d) i
  have t := target_cap I.d i I.target
  unfold vbound virtual want
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one,
    show ((2:Nat):Int)=2 by rfl]
  omega

theorem slope_le (n M : Nat) (v : Vec) (h : 1≤M)
    (hb : ∀ i, v i-v (i+1)≤ (M:Int)) : MSVC.slope n v ≤ M := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [MSVC.slope,Nat.max_le]
    exact ⟨ih,by have := hb (n+1); omega⟩

theorem width_le (I : Input) : width I ≤ 2*vbound I+1 := by
  apply slope_le (v:=virtual I) _ _ (by omega)
  intro i
  have := (virtual_cap I i).2
  have := (virtual_cap I (i+1)).1
  omega

theorem pad_len (I : Input) (n : Nat) :
    (MSVC.pad (virtual I) (width I) n).length ≤ (4*vbound I+1)*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have nn := (virtual_cap I (n+1)).1
    have tt := (virtual_cap I (n+1+1)).2
    have ww := width_le I
    rw [MSVC.pad,List.length_append,List.length_replicate,Nat.mul_add,Nat.mul_one]
    omega

def unarySize (I : Input) := units I.items + I.target.length + 1
def factor (d : Nat) : Nat :=
  (hubDegree d+dimensionCap d+3) * (2+(8*(dimensionCap d+1)+1)*dimensionCap d)
    + 2*stationSize d

theorem item_count (I : Input) : I.items.length ≤ units I.items := by
  have h : ∀ a ∈ I.items, a≠[] := fun a ha => (I.item_ok a ha).1
  generalize I.items = xs at *
  clear I
  induction xs with
  | nil => simp [units]
  | cons a xs ih =>
    have q := h _ List.mem_cons_self
    have t := ih (fun a h' => h a (List.mem_cons_of_mem _ h'))
    have p : 0 < a.length := List.length_pos_iff.mpr q
    simp only [units,List.length_cons,List.map_cons,List.sum_cons] at *
    omega

theorem weights_item (d : Nat) (xs : List L) :
    ((xs.map Piece.item).map (weight d)).sum = (2*stationSize d)*units xs := by
  induction xs with
  | nil => simp [units]
  | cons a xs ih =>
    simp only [units,List.map_cons,List.sum_cons,weight,Nat.mul_add]
    simp only [units] at ih
    rw [ih]

theorem weights_pad (d : Nat) (ps : L) :
    ((ps.map Piece.pad).map (weight d)).sum = (dimensionCap d+1)*ps.length := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.map_cons,List.sum_cons,weight,List.length_cons,Nat.mul_add,Nat.mul_one]
    rw [ih,Nat.add_comm]

theorem size_bound (I : Input) : (tree I).size ≤ factor I.d * unarySize I := by
  have sz := assembly_size I.d true (pieces I) (pieces_ok I)
  rw [pieces,List.map_append,sumapp,weights_item,weights_pad,List.length_append,
    List.length_map,List.length_map] at sz
  have c := item_count I
  have v : vbound I ≤ (2*(dimensionCap I.d+1))*unarySize I := by
    have le := Nat.mul_le_mul_right I.target.length (show 2 ≤ 2*(dimensionCap I.d+1) by
      unfold dimensionCap; omega)
    unfold vbound unarySize
    simp only [Nat.mul_add,Nat.mul_one]
    simp only [Nat.mul_add,Nat.mul_one] at le
    omega
  have p := pad_len I (dimensionCap I.d)
  change (padding I).length≤_ at p
  have m := Nat.mul_le_mul_left 4 v
  have pp := Nat.mul_le_mul_right (dimensionCap I.d) (show 4*vbound I+1 ≤
      (8*(dimensionCap I.d+1)+1)*unarySize I by
    have one_le : 1≤unarySize I := by unfold unarySize; omega
    rw [Nat.add_mul,Nat.one_mul]
    have e : 4*(2*(dimensionCap I.d+1)*unarySize I)=8*(dimensionCap I.d+1)*unarySize I := by
      simp only [← Nat.mul_assoc]
    rw [e] at m; omega)
  have p' : (padding I).length≤(8*(dimensionCap I.d+1)+1)*dimensionCap I.d*unarySize I := by
    rw [Nat.mul_right_comm _ (dimensionCap I.d) (unarySize I)]
    omega
  have cnt : I.items.length+(padding I).length+1 ≤
      (2+(8*(dimensionCap I.d+1)+1)*dimensionCap I.d)*unarySize I := by
    rw [Nat.add_mul,Nat.two_mul]
    unfold unarySize at *
    omega
  have l := Nat.mul_le_mul_right (hubDegree I.d+1) cnt
  have r := Nat.mul_le_mul_right (dimensionCap I.d+1)
    (show (padding I).length≤(2+(8*(dimensionCap I.d+1)+1)*dimensionCap I.d)*unarySize I by omega)
  have w := Nat.mul_le_mul_left (2*stationSize I.d) (show units I.items≤unarySize I by unfold unarySize; omega)
  let B := (2+(8*(dimensionCap I.d+1)+1)*dimensionCap I.d)*unarySize I
  have bp : B*(hubDegree I.d+1) + B*(dimensionCap I.d+1) ≤
      (hubDegree I.d+dimensionCap I.d+3)*B := by
    rw [← Nat.mul_add,Nat.mul_comm (hubDegree I.d+dimensionCap I.d+3) B]
    apply Nat.mul_le_mul_left
    omega
  change _ ≤ B*(hubDegree I.d+1) at l
  change _ ≤ B*(dimensionCap I.d+1) at r
  rw [Nat.mul_comm (dimensionCap I.d+1) (padding I).length] at sz
  change (tree I).size≤_ at sz
  have le : (tree I).size ≤ (hubDegree I.d+dimensionCap I.d+3)*B + 2*stationSize I.d*unarySize I := by
    omega
  simpa only [B,factor,Nat.add_mul,Nat.mul_assoc] using le

end MSVC.Degree
