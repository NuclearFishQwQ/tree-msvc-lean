import DiameterFive
set_option autoImplicit false
set_option maxHeartbeats 3000000

/- Additive identities for the degree-parameter reduction. -/
namespace MSVC.Degree

def dimensionCap (d : Nat) := 2*d+3
def middle (d : Nat) := d+2
def hubDegree (d : Nat) := dimensionCap d + 4
def Tags (d : Nat) (xs : L) := ∀ j ∈ xs, 1 ≤ j ∧ j ≤ d
def pairDelta (d : Nat) (f : Vec) (j : Nat) : Int :=
  f (middle d-j) + f (middle d+j) - (f (middle d)+f (middle d))
def test (d : Nat) (g : Vec) : Vec :=
  fun i => if middle d-d ≤ i ∧ i < middle d then g (middle d-i) else 0

theorem delta_one {d j : Nat} : pairDelta d one j = 0 := by simp [pairDelta,one]

theorem delta_idx {d j : Nat} (h : j ≤ d) : pairDelta d idx j = 0 := by
  unfold pairDelta idx middle
  omega

theorem delta_test {d j : Nat} (h : 1 ≤ j ∧ j ≤ d) (g : Vec) :
    pairDelta d (test d g) j = g j := by
  unfold pairDelta test
  rw [if_pos (by unfold middle; omega), if_neg (by omega), if_neg (by omega)]
  rw [show middle d-(middle d-j)=j by unfold middle; omega]
  omega

theorem delta_dual {d j : Nat} (h : 1 ≤ j ∧ j ≤ d) :
    Dual (dimensionCap d) (fun f => pairDelta d f j) := by
  unfold pairDelta
  apply dual_sub
  · apply dual_add <;> apply dual_eval <;> simp only [dimensionCap,middle] <;> omega
  · apply dual_add <;> apply dual_eval <;> simp only [dimensionCap,middle] <;> omega

def mass (xs : L) (f : Vec) : Int := S xs (fun j => T j f)
theorem mass_dual {d : Nat} {xs : L} (b : Bounded d xs) : Dual d (mass xs) :=
  dual_sum _ _ (fun j h => dual_T (b j h))
theorem mass_perm {xs ys : L} (h : xs.Perm ys) (f : Vec) : mass xs f = mass ys f :=
  s_perm h _
@[simp] theorem mass_nil (f : Vec) : mass [] f = 0 := rfl
@[simp] theorem mass_cons (x : Nat) (xs : L) (f : Vec) : mass (x::xs) f = T x f + mass xs f :=
  s_cons _ _ _
@[simp] theorem mass_append (xs ys : L) (f : Vec) : mass (xs++ys) f = mass xs f + mass ys f :=
  s_append _ _ _
@[simp] theorem mass_zeros (n : Nat) (f : Vec) : mass (B.Z n) f = 0 := by simp [mass,s_repl,T]

theorem mass_shape (u v ts : L) (f : Vec) :
    mass (B.shape u v ts) f = S u (fun t => T (t-1) f) + S v (fun t => T t f) := by
  rw [B.shape,mass_append,mass_append,mass_zeros,Int.add_zero]
  simp [B.down,mass,S,List.map_map,Function.comp_def]

theorem satellite_mass {u v ts : L} (p : (u++v).Perm ts) (hp : ∀ t ∈ ts, 1 ≤ t)
    (f : Vec) : mass (B.shape u v ts) f = mass ts f - S u f := by
  rw [mass_shape]
  have h : mass ts f = S u (fun t => T t f) + S v (fun t => T t f) :=
    (mass_perm p f).symm.trans (mass_append u v f)
  have e : S u (fun t => T t f) = S u (fun t => T (t-1) f) + S u f := by
    rw [← s_add]
    apply s_congr
    intro t ht
    have h := hp t (p.mem_iff.mp (List.mem_append_left v ht))
    conv => lhs; rw [show t = (t-1)+1 by omega,T]
    rw [show t-1+1=t by omega]
  omega

theorem affine_gap (r : Nat) (A M : Int) (z : Vec)
    (area : T r (fun i => z i * 1) = 0) :
    cost2 r (fun i => line A M i + z i) - cost2 r (line A M) =
    T r (fun i => z i*z i) - (M+M)*T r (fun i => z i * idx i) := by
  unfold cost2
  rw [← t_sub]
  have e := t_congr (n := r) (fun i _ _ => scalar_identity A M (i : Int) (z i))
  unfold line
  change T r _ = _
  rw [e,t_add,t_sub,t_scale,t_scale,area]
  simp [idx,Int.sub_eq_add_neg]

theorem affine_tight {r : Nat} {A M : Int} {z : Vec}
    (area : T r (fun i => z i * 1) = 0) (neg : T r (fun i => z i * idx i) ≤ 0)
    (pos : 0 < M) (cost : cost2 r (fun i => line A M i + z i) ≤ cost2 r (line A M)) :
    T r (fun i => z i * idx i) = 0 ∧ ∀ i, 1 ≤ i → i ≤ r → z i = 0 := by
  have h := affine_gap r A M z area
  have sq := sum_squares r z
  have zneg := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ M+M by omega) neg
  have eq : (M+M)*T r (fun i => z i * idx i) = 0 := by omega
  have mz : T r (fun i => z i * idx i) = 0 := by
    rcases Int.mul_eq_zero.mp eq with e | e <;> omega
  exact ⟨mz,sq.2 (by omega)⟩

theorem t_split (r j : Nat) (f : Vec) :
    T (r+j) f = T r f + T j (fun i => f (r+i)) := by
  induction j with
  | zero => simp [T]
  | succ j ih =>
    rw [show r+(j+1)=r+j+1 by omega,T,T,ih]
    rw [Nat.add_assoc,Int.add_assoc]

/-- An arbitrary list of unary vectors, encoded as repeated coordinate labels. -/
structure Input where
  d : Nat
  items : List L
  target : L
  item_ok : ∀ a ∈ items, a ≠ [] ∧ Tags d a
  target_ok : Tags d target

def Solvable (I : Input) : Prop :=
  ∃ picked : List L, picked.Sublist I.items ∧ ∀ g : Vec,
    S picked (fun a => S a g) = S I.target g

end MSVC.Degree
