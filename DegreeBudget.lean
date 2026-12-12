import DegreeTheorem
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.Degree

theorem t_const (n : Nat) (a : Int) : T n (fun _ => a) = (n:Int)*a := by
  induction n with
  | zero => simp [T]
  | succ n ih => rw [T,ih,Int.natCast_add,Int.add_mul,Int.natCast_one,Int.one_mul]

def layerFactor (d : Nat) : Nat :=
  2+(8*(dimensionCap d+1)+1)*dimensionCap d+
    (4*(dimensionCap d+1)+1)*(dimensionCap d+1)

theorem pieces_len_bound (I : Input) :
    (pieces I).length+1 ≤ (2+(8*(dimensionCap I.d+1)+1)*dimensionCap I.d)*unarySize I := by
  have ls := item_count I
  have vl : vbound I ≤ (2*(dimensionCap I.d+1))*unarySize I := by
    have le := Nat.mul_le_mul_right I.target.length (show 2 ≤ 2*(dimensionCap I.d+1) by
      unfold dimensionCap; omega)
    unfold vbound unarySize
    simp only [Nat.mul_add,Nat.mul_one] at le ⊢
    omega
  have m := Nat.mul_le_mul_left 4 vl
  have e : 4*(2*(dimensionCap I.d+1)*unarySize I)=8*(dimensionCap I.d+1)*unarySize I := by
      simp only [← Nat.mul_assoc]
  rw [e] at m
  have ps := pad_len I (dimensionCap I.d)
  change (padding I).length≤_ at ps
  have us : 1≤unarySize I := by unfold unarySize; omega
  have row : 4*vbound I+1 ≤ (8*(dimensionCap I.d+1)+1)*unarySize I := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have rr := Nat.mul_le_mul_right (dimensionCap I.d) row
  rw [Nat.mul_right_comm _ (unarySize I) (dimensionCap I.d)] at rr
  simp only [pieces,List.length_append,List.length_map]
  rw [Nat.add_mul 2,Nat.two_mul]
  unfold unarySize at *
  omega

theorem coefficient_bound (I : Input) : (lineA I) ≤ (layerFactor I.d : Int)*unarySize I := by
  have ls := pieces_len_bound I
  have vl : vbound I ≤ (2*(dimensionCap I.d+1))*unarySize I := by
    have le := Nat.mul_le_mul_right I.target.length (show 2 ≤ 2*(dimensionCap I.d+1) by
      unfold dimensionCap; omega)
    unfold vbound unarySize
    simp only [Nat.mul_add,Nat.mul_one] at le ⊢
    omega
  have m := Nat.mul_le_mul_left 2 vl
  have e : 2*(2*(dimensionCap I.d+1)*unarySize I)=4*(dimensionCap I.d+1)*unarySize I := by
      simp only [← Nat.mul_assoc]
  rw [e] at m
  have ww := width_le I
  have us : 1≤unarySize I := by unfold unarySize; omega
  have row : width I ≤ (4*(dimensionCap I.d+1)+1)*unarySize I := by
    rw [Nat.add_mul,Nat.one_mul]; omega
  have rr := Nat.mul_le_mul_right (dimensionCap I.d+1) row
  rw [Nat.mul_right_comm _ (unarySize I) (dimensionCap I.d+1)] at rr
  have mm := Nat.add_le_add ls rr
  rw [← Nat.add_mul] at mm
  have ll : (((pieces I).length+1+(width I)*(dimensionCap I.d+1):Nat):Int) =
      lineA I := by simp [lineA,Int.natCast_add,Int.natCast_mul]
  rw [← ll,← Int.natCast_mul]
  exact Int.ofNat_le.mpr (by simpa only [layerFactor,Nat.add_assoc] using mm)

theorem quad_nonneg' (x : Int) (h : 0≤x) : 0≤x*x+x :=
  Int.add_nonneg (Int.mul_nonneg h h) h

theorem quad_le' {x y : Int} (h : 0≤x) (le : x≤y) :
    x*x+x ≤ y*y+y := by
  have a := Int.mul_le_mul_of_nonneg_right le h
  have b := Int.mul_le_mul_of_nonneg_left le (show 0≤y by omega)
  omega

theorem budget_bound (I : Input) :
    let q : Int := (layerFactor I.d : Int)*unarySize I
    0 ≤ budget I ∧ budget I ≤ (hubDegree I.d : Int)*(q*q+q) := by
  let q : Int := (layerFactor I.d : Int)*unarySize I
  change 0 ≤ budget I ∧ budget I≤_
  have rpos : 0 ≤ ((pieces I).length:Int)+1 := by omega
  have le := coefficient_bound I
  have M : 0≤(width I:Int) := by omega
  have a : 0≤(lineA I) := by
    have c := Int.mul_nonneg M (show 0≤(dimensionCap I.d:Int)+1 by omega)
    unfold lineA; omega
  have rle : ((pieces I).length:Int)+1 ≤ q := by
    have c := Int.mul_nonneg M (show 0≤(dimensionCap I.d:Int)+1 by omega)
    unfold lineA at le
    change _ ≤ q
    omega
  have line_nn (i : Nat) (hi : i≤dimensionCap I.d) : 0≤line (lineA I) (width I) i := by
    have e : line (lineA I) (width I) i =
        ((pieces I).length:Int)+1+(width I:Int)*((dimensionCap I.d:Int)+1-i) := by
      simp only [line,lineA,Int.mul_sub]
      omega
    rw [e]
    exact Int.add_nonneg rpos (Int.mul_nonneg M (by omega))
  have line_le (i : Nat) : line (lineA I) (width I) i ≤ q := by
    have b := Int.mul_nonneg M (show 0≤(i:Int) by omega)
    unfold line
    change _ ≤ q at le
    omega
  unfold budget cost2
  have h1 := t_le (n:=dimensionCap I.d) (f:=fun _ => 0*1) (g:=fun i =>
    line (lineA I) (width I) i * line (lineA I) (width I) i + line (lineA I) (width I) i)
    (fun i _ h => quad_nonneg' _ (line_nn i h))
  rw [t_scale,Int.zero_mul] at h1
  have h2 := quad_nonneg' _ rpos
  have h3 := t_le (n:=dimensionCap I.d) (g:=fun _ => q*q+q)
    (fun i _ h => quad_le' (line_nn i h) (line_le i))
  rw [t_const] at h3
  have h4 := Int.mul_le_mul_of_nonneg_left (quad_le' rpos rle)
    (show 0≤((hubDegree I.d-dimensionCap I.d:Nat):Int) by omega)
  have h5 := Int.mul_nonneg (show 0≤((hubDegree I.d-dimensionCap I.d:Nat):Int) by omega) h2
  rw [t_const]
  rw [show (hubDegree I.d:Int) = (dimensionCap I.d:Int)+((hubDegree I.d-dimensionCap I.d:Nat):Int) by
    unfold hubDegree; omega,Int.add_mul (dimensionCap I.d : Int)
      ((hubDegree I.d-dimensionCap I.d:Nat):Int) (q*q+q)]
  omega

end MSVC.Degree
