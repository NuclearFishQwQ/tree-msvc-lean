import Main

/- A side is a list of positive branch sizes t. A child has t-1 leaves.
   Degrees are charged twice throughout, as in MSVC.GraphYes. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace MSVC.Five
open B
variable {a b c d u v x y A B : L} {p q k t n : Nat} {K : Int}

def Pos (A : L) := ∀ t ∈ A, 1 ≤ t
def tree5 (A B : L) := MSVC.B.join (cluster A) (cluster B)
def side (A u v : L) (k : Nat) := (u.length+k)::shape u v A
def Fits (A B : L) (k : Nat) (K : Int) :=
  ∃ u v x y : L, (u++v).Perm A ∧ (x++y).Perm B ∧
    Feasible (side A u v k ++ side B x y (1-k)) K

theorem flip (hk : k ≤ 1) (h : Fits A B k K) : Fits B A (1-k) K := by
  obtain ⟨u,v,x,y,l,r,f⟩ := h
  exact ⟨x,y,u,v,r,l,by rw [show 1-(1-k)=k by omega]; exact feasible_perm List.perm_append_comm f⟩

def yes (s : MSVC.B) (K : Int) := GraphYes (s.vs 0) (s.es 0) K

theorem orient_iff (s : MSVC.B) :
    yes s K ↔ ∃ p z, Orient s p z ∧ Feasible (p::z) K := by
  unfold yes
  rw [graph_iff (s.valid 0)]
  constructor
  · rintro ⟨us,h,ds,hd,cost⟩
    obtain ⟨p,z,o,e⟩ := decode s 0 h
    rw [e] at hd
    exact ⟨p,z,o,ds,hd,cost⟩
  · rintro ⟨p,z,o,ds,hd,cost⟩
    obtain ⟨us,h,e⟩ := encode o 0
    exact ⟨us,h,ds,by rw [e]; exact hd,cost⟩

theorem fits_iff (ha : Pos A) (hb : Pos B) :
    yes (tree5 A B) K ↔ Fits A B 0 K ∨ Fits B A 0 K := by
  let g := joinGood false (good_cluster A ha) (good_cluster B hb) (by simp)
  rw [orient_iff]
  have mk : ∀ k ≤ 1, Fits A B k K →
      ∃ p z, Orient (tree5 A B) p z ∧ Feasible (p::z) K := by
    rintro k hk ⟨u,v,x,y,l,r,f⟩
    obtain ⟨z,o,hp⟩ := g.make (u.length+k)
      (shape u v A ++ (x.length+(1-k))::shape x y B)
      ⟨_,_,_,_,k,⟨u,v,l,rfl,rfl⟩,⟨x,y,r,rfl,rfl⟩,hk,by simp,rfl,rfl⟩
    exact ⟨_,z,o,feasible_perm (hp.symm.cons _) f⟩
  constructor
  · rintro ⟨p,z,o,f⟩
    obtain ⟨_,_,⟨_,_,_,_,k,⟨u,v,l,rfl,rfl⟩,⟨x,y,r,rfl,rfl⟩,hk,_,rfl,rfl⟩,norm⟩ :=
      g.fix p z o 0
    have h : Fits A B k K := ⟨u,v,x,y,l,r,normalize_safe norm K f⟩
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · exact .inl h
    · exact .inr (flip hk h)
  · rintro (f|f)
    · exact mk _ (by decide) f
    · exact mk 1 (by decide) (flip (by decide) f)

-- Strict exchange, including the tied case. The two endpoints are separate
-- cells of the degree list, so the high layer has strictly fewer entries.
theorem strict_shift (h : p < q) (f : Feasible ((p+1)::q::x) K) :
    Feasible (p::(q+1)::x) (K-1) := by
  let n := x.foldr Nat.max 0 + q + 1
  have bound : Bounded (x.foldr Nat.max 0) x := by
    clear f
    induction x with
    | nil => simp [Bounded]
    | cons z zs ih =>
      intro t ht
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ht with rfl|ht
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih t ht) (Nat.le_max_right _ _)
  have bx : Bounded n ((p+1)::q::x) := by
    intro z hz; unfold n
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    have := bound z hz; omega
  have by' : Bounded n (p::(q+1)::x) := by
    intro z hz; unfold n
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    rcases List.mem_cons.mp hz with rfl|hz
    · omega
    have := bound z hz; omega
  unfold Feasible at *
  rw [best_permutation _ bx] at f
  rw [best_permutation _ by']
  have c1 := cell (n:=n) p (q::x) (by unfold n; omega)
  have c2 := cell (n:=n) q (p::x) (by unfold n; omega)
  have sw (i j : Nat) : layers (i::j::x) = layers (j::i::x) :=
    funext (fun _ => s_perm (List.Perm.swap _ _ _) _)
  rw [sw (q+1) p,sw q p] at c2
  have lt : layers (p::q::x) (q+1) < layers (p::q::x) (p+1) := by
    have m := layer_mono x (a:=p+1) (b:=q+1) (by omega) (by omega)
    unfold layers at *
    simp only [s_cons,t_point] at *
    split <;> split <;> split <;> split <;> omega
  omega

def Regular (u v : L) (p : Nat) :=
  (∀ t ∈ u, t ≤ p) ∧ (∀ t ∈ v, p < t)

theorem front (u v A : L) (k t : Nat) (z : L) :
    (side A (t::u) v k ++ z).Perm
      ((u.length+k+1)::(t-1)::(shape u v A ++ z)) := by
  simp only [side,shape,down,List.map_cons,List.cons_append,List.length_cons]
  rw [Nat.succ_add]

theorem front' (u v A : L) (k t : Nat) (z : L) :
    (side A u (t::v) k ++ z).Perm
      ((u.length+k)::t::(shape u v A ++ z)) := by
  exact (((moveFront (down u) v t).append_right (Z (leaves A))).append_right z).cons _

theorem regular_of_min (ha : Pos A) (l : (u++v).Perm A)
    (f : Feasible (side A u v k ++ x) K)
    (no : ∀ a b : L, (a++b).Perm A → ¬ Feasible (side A a b k ++ x) (K-1)) :
    Regular u v (u.length+k) := by
  constructor
  · intro t ht
    let w := u.erase t
    have pp : u.Perm (t::w) := List.perm_cons_erase ht
    have eq := pp.length_eq
    rw [List.length_cons] at eq
    have h1 : (t::w++v).Perm A := (pp.symm.append_right v).trans l
    apply Classical.byContradiction; intro bad
    have e : (side A u v k ++ x).Perm (side A (t::w) v k ++ x) := by
      unfold side shape down
      rw [pp.length_eq]
      exact ((((pp.map _).append_right _).append_right _).cons _).append_right _
    have ff := feasible_perm (e.trans (front w v A k t x)) f
    have mv := strict_shift (p:=w.length+k) (q:=t-1) (by omega) ff
    rw [show t-1+1=t by omega] at mv
    exact no w (t::v) (List.perm_middle.trans h1)
      (feasible_perm ((front' w v A k t x).symm) mv)
  · intro t ht
    let w := v.erase t
    have pp : v.Perm (t::w) := List.perm_cons_erase ht
    have h1 : (u++t::w).Perm A := (pp.symm.append_left u).trans l
    have pos := ha t (l.mem_iff.mp (List.mem_append.mpr (.inr ht)))
    apply Classical.byContradiction; intro bad
    have e : (side A u v k ++ x).Perm (side A u (t::w) k ++ x) :=
      (((pp.append_left _).append_right _).cons _).append_right _
    have ff := feasible_perm ((e.trans (front' u w A k t x)).trans (.swap _ _ _)) f
    have st : t-1+1=t := by omega
    have mv := strict_shift (p:=t-1) (q:=u.length+k) (by omega)
      (x:=shape u w A ++ x) (K:=K) (by rw [st]; exact ff)
    exact no (t::u) w (List.perm_middle.symm.trans h1)
      (feasible_perm ((List.Perm.swap _ _ _).trans (front u w A k t x).symm) mv)


theorem both (A u v B x y : L) (k j : Nat) :
    (side A u v k ++ side B x y j).Perm
      ((u.length+k)::(x.length+j)::(shape u v A ++ shape x y B)) :=
  (moveFront _ _ _).cons _

def GoodPair (A B : L) (K : Int) :=
  ∃ u v x y : L, (u++v).Perm A ∧ (x++y).Perm B ∧
    Regular u v u.length ∧ Regular x y (x.length+1) ∧ u.length < x.length+1 ∧
    Feasible (side A u v 0 ++ side B x y 1) K

theorem force_pair (ha : Pos A) (hb : Pos B) (f : Fits A B 0 K)
    (no : ¬Fits A B 0 (K-1)) (rev : ¬Fits B A 0 (K-1)) : GoodPair A B K := by
  obtain ⟨u,v,x,y,l,r,fe⟩ := f
  have s := regular_of_min ha l fe (fun c d h g => no ⟨c,d,x,y,h,r,g⟩)
  have sf : Feasible (side B x y 1 ++ side A u v 0) K :=
    feasible_perm List.perm_append_comm fe
  have t := regular_of_min hb r sf
    (fun c d h g => no ⟨u,v,c,d,l,h,feasible_perm List.perm_append_comm g⟩)
  refine ⟨u,v,x,y,l,r,s,t,?_,fe⟩
  apply Classical.byContradiction; intro bad
  have mv := strict_shift (p:=x.length) (q:=u.length) (by omega)
    (feasible_perm ((both A u v B x y 0 1).trans (.swap _ _ _)) fe)
  have flipped : Fits A B 1 (K-1) := ⟨u,v,x,y,l,r,
    feasible_perm ((List.Perm.swap _ _ _).trans (both A u v B x y 1 0).symm) mv⟩
  exact rev (flip (by decide) flipped)

theorem nonneg {z : L} (f : Feasible z K) : 0 ≤ K := by
  obtain ⟨w,_,h⟩ := f
  have aux (r : L) (i : Nat) : 0 ≤ weighted i r := by
    induction r generalizing i with
    | nil => exact Int.le_refl _
    | cons a t ih =>
      rw [weighted]
      exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (ih _)
  have := aux w 1
  omega

theorem loosen {z : L} {J : Int} (f : Feasible z J) (le : J ≤ K) : Feasible z K := by
  obtain ⟨w,p,h⟩ := f; exact ⟨w,p,by omega⟩

theorem relax {J : Int} (f : GoodPair A B J) (le : J ≤ K) : GoodPair A B K := by
  obtain ⟨u,v,x,y,l,r,s,t,h,g⟩ := f
  exact ⟨u,v,x,y,l,r,s,t,h,loosen g le⟩

theorem good_iff (ha : Pos A) (hb : Pos B) :
    yes (tree5 A B) K ↔ GoodPair A B K ∨ GoodPair B A K := by
  rw [fits_iff ha hb]
  constructor
  · intro f
    suffices ∀ n : Nat, ∀ J : Int, J ≤ n → (Fits A B 0 J ∨ Fits B A 0 J) →
        GoodPair A B J ∨ GoodPair B A J from this K.toNat K (by omega) f
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro J le h
      by_cases e : Fits A B 0 (J-1) ∨ Fits B A 0 (J-1)
      · have pos : 0 ≤ J-1 := by
          rcases e with ⟨_,_,_,_,_,_,g⟩|⟨_,_,_,_,_,_,g⟩ <;> exact nonneg g
        exact (ih (J-1).toNat (by omega) (J-1) (by omega) e).imp
          (fun g => relax g (by omega)) (fun g => relax g (by omega))
      · have l : ¬Fits A B 0 (J-1) := fun g => e (.inl g)
        have r : ¬Fits B A 0 (J-1) := fun g => e (.inr g)
        exact h.imp (fun g => force_pair ha hb g l r) (fun g => force_pair hb ha g r l)
  · rintro (⟨u,v,x,y,l,r,_,_,_,f⟩|⟨u,v,x,y,l,r,_,_,_,f⟩)
    · exact .inl ⟨u,v,x,y,l,r,f⟩
    · exact .inr ⟨u,v,x,y,l,r,f⟩

-- At height h exactly the branches with size ≤ h point to the centre.
def cnt (A : L) (h : Nat) := A.countP (fun t => decide (t ≤ h))
def fixedAt (A : L) (k h : Nat) := h = cnt A h + k

theorem count_fixed (l : (u++v).Perm A) (r : Regular u v p) : cnt A p = u.length := by
  unfold cnt
  rw [← List.Perm.countP_eq _ l,List.countP_append,
    List.countP_eq_length.mpr (by simpa using r.1 : ∀ t ∈ u, decide (t ≤ p) = true),
    List.countP_eq_zero.mpr (by simpa using r.2 : ∀ t ∈ v, ¬decide (t ≤ p) = true)]
  rfl

theorem split_at (A : L) (p : Nat) :
    ∃ u v : L, (u++v).Perm A ∧ Regular u v p ∧ cnt A p = u.length := by
  let f := fun t : Nat => decide (t ≤ p)
  refine ⟨_,_,List.filter_append_perm f A,⟨?_,?_⟩,List.countP_eq_length_filter⟩
  · intro i hi; simpa [f] using (List.mem_filter.mp hi).2
  · intro i hi; simpa [f] using (List.mem_filter.mp hi).2

theorem below_sum (h : t ∈ A) : t ≤ A.sum := by
  induction A with
  | nil => simp at h
  | cons a as ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h; omega

theorem sz (ha : Pos A) : A.length ≤ A.sum := by
  induction A with
  | nil => simp
  | cons a as ih =>
    obtain ⟨l,r⟩ := List.forall_mem_cons.mp ha
    have := ih r
    rw [List.length_cons,List.sum_cons]; omega

theorem side_bound (ha : Pos A) (l : (u++v).Perm A) (hk : k ≤ 1) (hn : A.sum+1 ≤ n) :
    Bounded n (side A u v k) := by
  intro i hi
  have len := l.length_eq
  rw [List.length_append] at len
  have := sz ha
  rcases List.mem_cons.mp hi with rfl|h
  · omega
  unfold shape at h
  rcases List.mem_append.mp h with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      have := below_sum (l.mem_iff.mp (List.mem_append.mpr (.inl hz)))
      omega
    · have := below_sum (l.mem_iff.mp (List.mem_append.mpr (.inr h)))
      omega
  · have := (List.mem_replicate.mp h).2; omega

def col (A : L) (p i : Nat) : Int :=
  if i ≤ p then (A.length : Int) - cnt A i + 1
  else (A.length : Int) - cnt A (i-1)

theorem branch_count (A : L) (j : Nat) :
    S A (fun t => if j < t then 1 else 0) = (A.length : Int) - cnt A j := by
  induction A with
  | nil => simp [cnt]
  | cons t ts ih =>
    unfold cnt at *
    rw [s_cons,ih,List.length_cons,List.countP_cons]
    simp only [decide_eq_true_eq]
    split <;> split <;> omega

theorem col_eq (l : (u++v).Perm A) (reg : Regular u v (u.length+k))
    {i : Nat} (hi : 1 ≤ i) : layers (side A u v k) i = col A (u.length+k) i := by
  have e0 : S (Z (leaves A)) (fun d => T d (point i)) = 0 := by
    rw [s_repl]; simp [T]
  have map : S (down u) (fun d => T d (point i)) =
      S u (fun t => if i < t then 1 else 0) := by
    unfold S down; rw [List.map_map]; apply congrArg List.sum
    apply List.map_congr_left
    intro t _; simp only [Function.comp_apply,t_point]; split <;> split <;> omega
  unfold layers side shape col
  rw [s_cons,s_append,s_append,e0,map,t_point]
  by_cases h : i ≤ u.length+k
  · rw [if_pos (And.intro hi h),if_pos h]
    have e : S v (fun d => T d (point i)) = S v (fun t => if i < t then 1 else 0) := by
      apply s_congr; intro t ht; have := reg.2 t ht
      rw [t_point]; split <;> split <;> omega
    rw [e,← branch_count,← s_perm l,s_append]
    omega
  · rw [if_neg (show ¬ (1 ≤ i ∧ i ≤ u.length+k) by omega),if_neg h]
    have e : S u (fun t => if i < t then 1 else 0) =
        S u (fun t => if i-1 < t then 1 else 0) := by
      apply s_congr; intro t ht; have := reg.1 t ht
      split <;> split <;> omega
    have e' : S v (fun d => T d (point i)) = S v (fun t => if i-1 < t then 1 else 0) := by
      apply s_congr; intro t _; rw [t_point]; split <;> split <;> omega
    rw [e,e',← branch_count,← s_perm l,s_append]
    omega


def bound (A B : L) := A.sum + B.sum + 1
def quad (z : Int) := z*z + z
def early (A B : L) (i : Nat) := quad
  (((A.length : Int) - cnt A i + 1) + ((B.length : Int) - cnt B i + 1))
def mid (A B : L) (i : Nat) := quad
  (((A.length : Int) - cnt A (i-1)) + ((B.length : Int) - cnt B i + 1))
def late (A B : L) (i : Nat) := quad
  (((A.length : Int) - cnt A (i-1)) + ((B.length : Int) - cnt B (i-1)))
def price (A B : L) (n p q : Nat) :=
  (T p (early A B) - T p (mid A B)) + (T q (mid A B) - T q (late A B)) + T n (late A B)

theorem cut_sum (f g : Vec) (h : p ≤ n) :
    T n (fun i => if i ≤ p then f i else g i) = T p f - T p g + T n g := by
  induction n with
  | zero => have : p = 0 := by omega
            subst p; simp [T]
  | succ n ih =>
    by_cases hp : p = n+1
    · subst p
      rw [show T (n+1) (fun i => if i ≤ n+1 then f i else g i) = T (n+1) f from
          t_congr (fun i _ hi => if_pos hi)]
      omega
    · rw [T,if_neg (by omega),ih (by omega),show T (n+1) g = T n g + g (n+1) from rfl]; omega

theorem price_eq (l : (u++v).Perm A) (r : (x++y).Perm B)
    (s : Regular u v u.length) (t : Regular x y (x.length+1))
    (pq : u.length < x.length+1) (qn : x.length+1 ≤ n) :
    cost2 n (layers (side A u v 0 ++ side B x y 1)) =
    price A B n u.length (x.length+1) := by
  let f := fun i => if i ≤ u.length then early A B i else mid A B i
  have eq : cost2 n (layers (side A u v 0 ++ side B x y 1)) =
      T n (fun i => if i ≤ x.length+1 then f i else late A B i) := by
    apply t_congr
    intro i lo _
    have h : layers (side A u v 0 ++ side B x y 1) i =
        col A u.length i + col B (x.length+1) i :=
      by
        have hh := col_eq (k:=0) l s lo
        rw [Nat.add_zero] at hh
        rw [← hh,← col_eq (k:=1) r t lo]; exact s_append _ _ _
    rw [h]
    unfold f col early mid late quad
    split <;> split <;> first | rfl | omega
  rw [eq,cut_sum _ _ qn]
  unfold f price
  rw [cut_sum _ _ (Nat.le_of_lt pq)]
  omega

def Candidate (A B : L) (n : Nat) (K : Int) :=
  ∃ p q, p < q ∧ q ≤ n ∧ fixedAt A 0 p ∧ fixedAt B 1 q ∧ price A B n p q ≤ K

theorem pair_iff (ha : Pos A) (hb : Pos B) (na : A.sum+1 ≤ n) (nb : B.sum+1 ≤ n) :
    GoodPair A B K ↔ Candidate A B n K := by
  have eq (u v x y : L) (l : (u++v).Perm A) (r : (x++y).Perm B)
      (s : Regular u v u.length) (t : Regular x y (x.length+1))
      (pq : u.length < x.length+1) (qn : x.length+1 ≤ n) :
      Feasible (side A u v 0 ++ side B x y 1) K ↔ price A B n u.length (x.length+1) ≤ K := by
    have bd : Bounded n (side A u v 0 ++ side B x y 1) := by
      intro i hi
      exact (List.mem_append.mp hi).elim (side_bound ha l (by decide) na i)
        (side_bound hb r (by decide) nb i)
    unfold Feasible
    rw [best_permutation _ bd,price_eq l r s t pq qn]
  constructor
  · rintro ⟨u,v,x,y,l,r,s,t,pq,f⟩
    have qn : x.length+1 ≤ n := by
      have h := r.length_eq; rw [List.length_append] at h; have := sz hb; omega
    exact ⟨_,_,pq,qn,by unfold fixedAt; rw [count_fixed l s,Nat.add_zero],
      by unfold fixedAt; rw [count_fixed r t],(eq u v x y l r s t pq qn).mp f⟩
  · rintro ⟨p,q,pq,qn,hp,hq,h⟩
    obtain ⟨u,v,l,s,ep⟩ := split_at A p
    obtain ⟨x,y,r,t,eq'⟩ := split_at B q
    unfold fixedAt at hp hq
    have e : p = u.length := by omega
    have e' : q = x.length+1 := by omega
    subst p; subst q
    exact ⟨u,v,x,y,l,r,s,t,pq,(eq u v x y l r s t pq qn).mpr h⟩

theorem candidates (ha : Pos A) (hb : Pos B) :
    yes (tree5 A B) K ↔ Candidate A B (bound A B) K ∨ Candidate B A (bound A B) K := by
  have l : A.sum+1 ≤ bound A B := by unfold bound; omega
  have r : B.sum+1 ≤ bound A B := by unfold bound; omega
  rw [good_iff ha hb,pair_iff ha hb l r,pair_iff hb ha r l]
end MSVC.Five
