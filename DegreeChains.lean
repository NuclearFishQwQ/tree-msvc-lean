import DegreeSpine
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace MSVC.Degree
open B

def flag (xs : L) : Nat := match xs with | [] => 0 | _::_ => 1
theorem flag_le (xs : L) : flag xs ≤ 1 := by cases xs <;> simp [flag]
def odd (d l j : Nat) := satellites d (l+1) (some j)
def even (d : Nat) (xs : L) := satellites d (flag xs+1) none

def part (u v ts : L) (a : Nat) : L := a::shape u v ts
def station (ts : L) (full : Bool) : L :=
  if full then part ts [] ts ts.length else part [] ts ts 0

def phase (d : Nat) : Nat → L → Bool → L
  | _, [], _ => []
  | l, j::js, on =>
    (if on then station (odd d l j) false else
      part (odd d l j) [] (odd d l j) (dimensionCap d)) ++
    (if on then part (even d js) [] (even d js) (dimensionCap d) else
      station (even d js) false) ++ phase d 1 js on

inductive Trace (d : Nat) : L → Nat → Nat → L → Prop where
  | nil (l b : Nat) : Trace d [] l b []
  | cons {j js l b p q u v x y ds} :
      p ≤ 1 → q ≤ flag js → (u++v).Perm (odd d l j) →
      (x++y).Perm (even d js) → Trace d js 1 (flag js-q) ds →
      Trace d (j::js) l b (part u v (odd d l j) (u.length+(b+p)) ++
        part x y (even d js) (x.length+((1-p)+q)) ++ ds)

def ideal (d : Nat) : Nat → L → Int
  | _, [] => 0
  | l, j::js => mass (odd d l j) idx + mass (even d js) idx +
      ((1+flag js : Nat) : Int)*middle d + ideal d 1 js
def area (d : Nat) : Nat → L → Int
  | _, [] => 0
  | l, j::js => mass (odd d l j) one + mass (even d js) one +
      ((1+flag js : Nat) : Int) + area d 1 js

theorem label_some {d j : Nat} (h : 1 ≤ j ∧ j ≤ d) : Label d (some j) :=
  fun _ e => Option.some.inj e ▸ h
theorem label_none (d : Nat) : Label d none := by simp [Label]

theorem trace_data {d l b : Nat} {ts ds : L} (tr : Trace d ts l b ds)
    (ok : Tags d ts) (hl : l ≤ 1) (hb : b ≤ l) (hbn : b ≤ flag ts) :
    Bounded (dimensionCap d) ds ∧
    mass ds one = area d l ts + b ∧
    0 ≤ ideal d l ts + (b : Int)*middle d - mass ds idx ∧
    (ideal d l ts + (b : Int)*middle d = mass ds idx →
      ∃ on : Bool, b = (if on then 0 else l) ∧ ∀ f, mass ds f = mass (phase d l ts on) f) := by
  induction tr with
  | nil l b =>
    have bz : b=0 := by simpa [flag] using hbn
    subst b
    simp [Bounded,area,ideal,phase]
  | @cons j js l b p q u v x y ds hp hq pu px tr ih =>
    have hf := flag_le js
    have hj : 1 ≤ j ∧ j ≤ d := ok _ List.mem_cons_self
    have H1 := label_some hj
    have H2 := label_none d
    have R1 : l+1 ≤ 2 := by omega
    have R2 : flag js+1 ≤ 2 := by omega
    have P1 : ∀ t ∈ odd d l j, 1 ≤ t := fun t ht => (sat_pos_le H1 ht).1
    have P2 : ∀ t ∈ even d js, 1 ≤ t := fun t ht => (sat_pos_le H2 ht).1
    have L1 := sat_length R1 H1
    have L2 := sat_length R2 H2
    change (odd d l j).length+(l+1)=_ at L1
    change (even d js).length+(flag js+1)=_ at L2
    have l1 := pu.length_eq; rw [List.length_append] at l1
    have l2 := px.length_eq; rw [List.length_append] at l2
    have b1 : b+p ≤ l+1 := by omega
    have b2 : 1-p+q ≤ flag js+1 := by omega
    obtain ⟨ihB,ihA,ihN,ihE⟩ := ih (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (by decide) (by omega) (by omega)
    clear ih
    have e (f : Vec) :
        mass (part u v (odd d l j) (u.length+(b+p)) ++
          part x y (even d js) (x.length+((1-p)+q)) ++ ds) f =
          T (u.length+(b+p)) f + (mass (odd d l j) f - S u f) +
          (T (x.length+((1-p)+q)) f + (mass (even d js) f - S x f)) +
          mass ds f := by
      simp only [part,mass_append,mass_cons]
      rw [satellite_mass pu P1,satellite_mass px P2]
    have m1 := local_loss R1 b1 H1 pu
    have m2 := local_loss R2 b2 H2 px
    have M :
        ideal d l (j::js) + (b:Int)*middle d -
          mass (part u v (odd d l j) (u.length+(b+p)) ++
            part x y (even d js) (x.length+((1-p)+q)) ++ ds) idx =
        localLoss d u (b+p) + localLoss d x (1-p+q) +
          (ideal d 1 js + ((flag js-q:Nat):Int)*middle d - mass ds idx) := by
      rw [e,ideal]
      unfold localLoss
      clear ihE
      have cancel :
          (((1+flag js:Nat):Int)+(b:Int)) =
            (((b+p:Nat):Int)+((1-p+q:Nat):Int)+((flag js-q:Nat):Int)) := by
        omega
      have cc := congrArg (· * (middle d:Int)) cancel
      simp only [Int.add_mul] at cc
      omega
    refine ⟨?_,?_,by rw [M]; omega,?_⟩
    · have bs {a c ts : L} {k : Nat} (le : k ≤ dimensionCap d)
          (pp : (a++c).Perm ts) (bt : Bounded (dimensionCap d) ts) :
          Bounded (dimensionCap d) (part a c ts k) := by
        intro t ht
        simp only [part,shape,List.mem_cons,List.mem_append] at ht
        rcases ht with q | ((q | q) | q)
        · exact q ▸ le
        · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp q
          have := bt j (pp.mem_iff.mp (List.mem_append_left _ hj))
          omega
        · exact bt _ (pp.mem_iff.mp (List.mem_append_right _ q))
        · rw [(List.mem_replicate.mp q).2]; omega
      intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (ht|ht)|ht
      · exact bs (by omega) pu (fun _ ht => (sat_pos_le H1 ht).2) _ ht
      · exact bs (by omega) px (fun _ ht => (sat_pos_le H2 ht).2) _ ht
      · exact ihB _ ht
    · rw [e,area,ihA,t_one,t_one]
      change _ + (_ - S u (fun _ => 1)) + (_ + (_ - S x (fun _ => 1))) + _ = _
      rw [s_const,s_const]
      clear ihE
      simp only [Int.mul_one]
      omega
    · intro hm
      have mz : localLoss d u (b+p) + localLoss d x (1-p+q) +
          (ideal d 1 js + ((flag js-q:Nat):Int)*middle d - mass ds idx) = 0 := by
        rw [← M,hm,Int.sub_self]
      have za : localLoss d u (b+p) = 0 := by omega
      have zb : localLoss d x (1-p+q) = 0 := by omega
      obtain ⟨on,bon,hon⟩ := ihE (by omega)
      have U := m1.2.mp za
      have V := m2.2.mp zb
      have eq_empty (f : Vec) {a c ts : L} {n : Nat}
          (h : a.length+n=0) (pp : (a++c).Perm ts) (ps : ∀ t ∈ ts, 1 ≤ t) :
          mass (part a c ts (a.length+n)) f = mass (station ts false) f := by
        have aa : a=[] := List.length_eq_zero_iff.mp (by omega)
        subst a; simp at h pp; subst n
        have e1 : ([]++c).Perm ts := by simpa using pp
        have e2 : ([]++ts).Perm ts := by simp
        simp [part,station,satellite_mass e1 ps,satellite_mass e2 ps,T]
      have eq_full (f : Vec) {a c ts : L} {n : Nat}
          (h : a.length+n=dimensionCap d) (hc : c=[])
          (pp : (a++c).Perm ts) (ps : ∀ t ∈ ts, 1 ≤ t) :
          mass (part a c ts (a.length+n)) f = mass (part ts [] ts (dimensionCap d)) f := by
        subst c; simp at pp
        rw [h]
        have pe : (a++[]).Perm ts := by simpa using pp
        simp only [part,mass_cons,satellite_mass pe ps,
          satellite_mass (by simp : (ts++[]).Perm ts) ps,s_perm pp f]
      have res (f : Vec) :
          mass (part u v (odd d l j) (u.length+(b+p)) ++
              part x y (even d js) (x.length+((1-p)+q)) ++ ds) f =
            mass (part u v (odd d l j) (u.length+(b+p))) f +
              mass (part x y (even d js) (x.length+((1-p)+q))) f + mass ds f := by simp [Int.add_assoc]
      rcases U with U|U <;> rcases V with V|V
      · omega
      · have ep : p=0 := by omega
        have eq : q=flag js := by omega
        have y0 : y=[] := List.length_eq_zero_iff.mp (by omega)
        refine ⟨true,by simp; omega,fun f => ?_⟩
        rw [res,eq_empty f U pu P1,eq_full f V y0 px P2,phase,mass_append,mass_append]
        simp only [Bool.true_eq,if_true]
        by_cases h : flag js=0
        · cases js with
          | nil =>
            have ee := hon f
            simp only [phase,mass_nil] at ee
            simp [ee,phase]
          | cons z zs => contradiction
        · cases on with
          | false => simp [eq] at bon
          | true => rw [hon f]
      · have ep : p=1 := by omega
        have eq : q=0 := by omega
        have v0 : v=[] := List.length_eq_zero_iff.mp (by omega)
        refine ⟨false,by simp; omega,fun f => ?_⟩
        rw [res,eq_full f U v0 pu P1,eq_empty f V px P2,phase,mass_append,mass_append]
        simp only [Bool.false_eq_true,if_false]
        by_cases h : flag js=0
        · cases js with
          | nil =>
            have ee := hon f
            simp only [phase,mass_nil] at ee
            simp [ee,phase]
          | cons z zs => contradiction
        · have ff : flag js=1 := by clear ihE; omega
          cases on with
          | false => rw [hon f]
          | true => simp [eq,ff] at bon
      · omega

theorem phase_trace {d l : Nat} {ts : L} (ht : Tags d ts) (hl : l≤1) (on : Bool) :
    Trace d ts l (if on then 0 else l*flag ts) (phase d l ts on) := by
  induction ts generalizing l with
  | nil => exact .nil _ _
  | cons j js ih =>
    have H1 := label_some (ht _ List.mem_cons_self)
    have H2 := label_none d
    have tail : Tags d js := fun j h => ht j (List.mem_cons_of_mem _ h)
    have R1 : l+1 ≤ 2 := by omega
    have R2 : flag js+1 ≤ 2 := by have := flag_le js; omega
    have a := sat_length R1 H1
    have b := sat_length R2 H2
    change (odd d l j).length+(l+1)=_ at a
    change (even d js).length+(flag js+1)=_ at b
    unfold phase
    cases on
    · simp only [Bool.false_eq_true,if_false,flag,Nat.mul_one]
      have h := Trace.cons (d:=d) (js:=js) (j:=j) (l:=l) (b:=l) (p:=1) (q:=0)
        (u:=odd d l j) (v:=[]) (x:=[]) (y:=even d js)
        (by decide) (Nat.zero_le _) (by simp) (by simp)
        (by simpa only [Bool.false_eq_true,if_false,Nat.one_mul,Nat.sub_zero] using ih tail (l:=1) (by decide))
      simpa only [a,station,Bool.false_eq_true,if_false,List.length_nil,Nat.sub_self,Nat.add_zero,Nat.zero_add] using h
    · simp only [Bool.true_eq,if_true]
      have h := Trace.cons (d:=d) (js:=js) (j:=j) (l:=l) (b:=0) (p:=0) (q:=flag js)
        (u:=[]) (v:=odd d l j) (x:=even d js) (y:=[])
        (by decide) (Nat.le_refl _) (by simp) (by simp)
        (by simpa only [Bool.true_eq,if_true,Nat.sub_self] using ih tail (l:=1) (by decide))
      simpa only [b,station,Bool.false_eq_true,if_false,List.length_nil,Nat.sub_zero,Nat.add_zero,Nat.zero_add,Nat.add_comm 1] using h

theorem phase_diff {d l : Nat} {ts : L} (ht : Tags d ts) (hl : l≤1) (f : Vec) :
    mass (phase d l ts true) f - mass (phase d l ts false) f =
      S ts (pairDelta d f) - ((l*flag ts:Nat):Int)*f (middle d) := by
  induction ts generalizing l with
  | nil => simp [phase,flag]
  | cons j js ih =>
    have H1 := label_some (ht _ List.mem_cons_self)
    have H2 := label_none d
    have R1 : l+1 ≤ 2 := by omega
    have R2 : flag js+1 ≤ 2 := by have := flag_le js; omega
    have P1 : ∀ t ∈ odd d l j, 1 ≤ t := fun _ ht => (sat_pos_le H1 ht).1
    have P2 : ∀ t ∈ even d js, 1 ≤ t := fun _ ht => (sat_pos_le H2 ht).1
    have E (ts : L) (p : ∀ t ∈ ts, 1 ≤ t) :
        mass (station ts false) f - mass (part ts [] ts (dimensionCap d)) f =
        S ts f - T (dimensionCap d) f := by
      simp only [station,Bool.false_eq_true,if_false,part,mass_cons,T,satellite_mass
        (by simp : ([]++ts).Perm ts) p,satellite_mass (by simp : (ts++[]).Perm ts) p,
        s_nil,Int.zero_add,Int.sub_zero]
      omega
    have h := ih (l:=1) (fun j h => ht j (List.mem_cons_of_mem _ h)) (by decide)
    rw [Nat.one_mul] at h
    have A : S (odd d l j) f = ((dimensionCap d-(l+1):Nat):Int)*f (middle d) + pairDelta d f j :=
      sat_sum R1 H1 f
    have B : S (even d js) f = ((dimensionCap d-(flag js+1):Nat):Int)*f (middle d) := by
      simpa [effect] using sat_sum R2 H2 f
    have add : ((dimensionCap d-(l+1):Nat):Int) + (l:Int) =
        ((dimensionCap d-(flag js+1):Nat):Int) + (flag js:Int) := by
      unfold dimensionCap; omega
    have mul := congrArg (· * f (middle d)) add
    simp only [Int.add_mul] at mul
    unfold phase
    simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false,mass_append,s_cons,flag,Nat.mul_one]
    have e1 := E (odd d l j) P1
    have e2 := E (even d js) P2
    omega

theorem phase_zero_loss {d l : Nat} {ts : L} (ht : Tags d ts) (hl : l≤1) (on : Bool) :
    mass (phase d l ts on) idx = ideal d l ts +
      (((if on then 0 else l*flag ts):Nat):Int)*middle d := by
  induction ts generalizing l with
  | nil => cases on <;> simp [phase,ideal,flag]
  | cons j js ih =>
    have H1 := label_some (ht _ List.mem_cons_self)
    have H2 := label_none d
    have R1 : l+1≤2 := by omega
    have R2 : flag js+1≤2 := by have := flag_le js; omega
    have P1 : ∀ t ∈ odd d l j, 1≤t := fun _ ht => (sat_pos_le H1 ht).1
    have P2 : ∀ t ∈ even d js, 1≤t := fun _ ht => (sat_pos_le H2 ht).1
    have m1 := sat_sum R1 H1 idx
    have m2 := sat_sum R2 H2 idx
    rw [effect_idx H1,Int.add_zero] at m1
    rw [effect_idx H2,Int.add_zero] at m2
    change S (odd d l j) idx = ((dimensionCap d-(l+1):Nat):Int)*(middle d:Int) at m1
    change S (even d js) idx = ((dimensionCap d-(flag js+1):Nat):Int)*(middle d:Int) at m2
    have ti := t_idx (dimensionCap d)
    have h : (dimensionCap d : Int)+1 = 2*(middle d:Int) := by
      simp [dimensionCap,middle,Int.add_mul,Int.mul_add]; omega
    unfold tri at ti
    rw [h,← Int.mul_assoc,Int.mul_comm _ (2:Int),Int.mul_assoc] at ti
    have tr : T (dimensionCap d) idx = (dimensionCap d:Int)*middle d := by omega
    have tail := ih (l:=1) (fun j h => ht j (List.mem_cons_of_mem _ h)) (by decide)
    have add1 : ((dimensionCap d-(l+1):Nat):Int)+((l+1:Nat):Int) = dimensionCap d := by
      unfold dimensionCap; omega
    have add2 : ((dimensionCap d-(flag js+1):Nat):Int)+((flag js+1:Nat):Int) = dimensionCap d := by
      unfold dimensionCap; have := flag_le js; omega
    have a1 := congrArg (· * (middle d:Int)) add1
    have a2 := congrArg (· * (middle d:Int)) add2
    simp only [Int.add_mul,Int.natCast_add,Int.natCast_one] at a1 a2
    have loop : l*flag (j::js)=l := Nat.mul_one _
    rw [loop]
    cases on <;>
      simp only [phase,ideal,Bool.true_eq,Bool.false_eq_true,if_true,if_false,mass_append,station,
        part,mass_cons,T,satellite_mass (by simp : (odd d l j++[]).Perm (odd d l j)) P1,
        satellite_mass (by simp : ([]++odd d l j).Perm (odd d l j)) P1,
        satellite_mass (by simp : (even d js++[]).Perm (even d js)) P2,
        satellite_mass (by simp : ([]++even d js).Perm (even d js)) P2,
        s_nil,Int.zero_add,Int.sub_zero,tail,tr,m1,m2,Nat.mul_one,Nat.one_mul,
        Int.natCast_zero,Int.zero_mul,Int.add_zero,Int.natCast_add,Int.natCast_one,Int.add_mul] <;>
      omega

end MSVC.Degree
