import DegreeBudget
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MSVC.Degree.Clique

structure Graph where
  n : Nat
  adj : Nat → Nat → Bool
  symmetric : ∀ a b, adj a b = adj b a
  loopless : ∀ a, adj a a = false

def HasClique (G : Graph) (k : Nat) : Prop :=
  ∃ v : Nat → Nat, (∀ i<k, v i < G.n) ∧ (∀ i j, i<j → j<k → G.adj (v i) (v j) = true)

inductive Object where
  | vertex (position number : Nat)
  | edge (left right leftNumber rightNumber : Nat)
deriving DecidableEq

def raw (G : Graph) (k : Nat) : List Object :=
  (List.range k).flatMap (fun i => (List.range G.n).map (.vertex i)) ++
  (List.range k).flatMap (fun i =>
    (List.range k).flatMap (fun j =>
      (List.range G.n).flatMap (fun a =>
        ((List.range G.n).filter (fun b => decide (i<j) && G.adj a b)).map (.edge i j a))))

def unique : List Object → List Object
  | [] => []
  | a::as => if a∈as then unique as else a::unique as

theorem mem_unique {a : Object} {xs : List Object} : a∈unique xs ↔ a∈xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : b∈bs
    · rw [unique,if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr,fun eq => eq.elim (fun e => e ▸ h) id⟩
    · simp [unique,h,ih]

theorem nodup_unique (xs : List Object) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    by_cases h : a∈as
    · simpa [unique,h] using ih
    · rw [unique,if_neg h,List.nodup_cons,mem_unique]
      exact ⟨h,ih⟩

theorem unique_sublist (xs : List Object) : (unique xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a as ih =>
    by_cases h : a∈as
    · simpa [unique,h] using ih.cons a
    · simpa [unique,h] using ih.cons₂ a

def candidates (G : Graph) (k : Nat) := unique (raw G k)

def Good (G : Graph) (k : Nat) : Object → Prop
  | .vertex i a => i<k ∧ a<G.n
  | .edge i j a b => i<j ∧ j<k ∧ a<G.n ∧ b<G.n ∧ G.adj a b = true

theorem good_iff {G : Graph} {k : Nat} {o : Object} :
    o ∈ candidates G k ↔ Good G k o := by
  simp only [candidates,mem_unique]
  cases o with
  | vertex i a =>
    simp only [raw, List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map, Object.vertex.injEq,
      reduceCtorEq, and_false,exists_false,or_false,Good]
    constructor
    · rintro ⟨j,hj,b,hb,rfl,rfl⟩; exact ⟨hj,hb⟩
    · rintro ⟨hi,ha⟩; exact ⟨i,hi,a,ha,rfl,rfl⟩
  | edge i j a b =>
    simp only [raw,List.mem_append,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
      Object.edge.injEq,reduceCtorEq,and_false,exists_false,false_or,Good,
      Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i',_,j',hj',a',ha',b',⟨hb',ij,e⟩,rfl,rfl,rfl,rfl⟩
      exact ⟨ij,hj',ha',hb',e⟩
    · rintro ⟨ij,hj,ha,hb,e⟩
      exact ⟨i,by omega,j,hj,a,ha,b,⟨hb,ij,e⟩,rfl,rfl,rfl,rfl⟩

def atVertex (i : Nat) : Object → Option Nat
  | .vertex j a => if j=i then some a else none
  | .edge .. => none
def atEdge (i : Nat) : Object → Option (Nat×Nat)
  | .vertex .. => none
  | .edge u v a b => if i=u then some (v,a) else if i=v then some (u,b) else none
def vsAt (i : Nat) (xs : List Object) := xs.filterMap (atVertex i)
def esAt (i : Nat) (xs : List Object) := xs.filterMap (atEdge i)

def vc (k N a : Nat) : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => (k-1)*(N-a)
  | _ => (k-1)*(N*N-a*a)
def ec (b : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => b
  | _ => b*b
def tc (k N : Nat) : Nat → Nat
  | 0 => 1
  | 1 => k-1
  | 2 => (k-1)*N
  | _ => (k-1)*(N*N)

def feature (k N : Nat) (o : Object) (i j : Nat) :=
  ((atVertex i o).map (fun a => vc k N a j)).getD 0 +
  ((atEdge i o).map (fun b => ec b.2 j)).getD 0

def tag (i j : Nat) := 4*i+j+1
def encode (k : Nat) (w : Nat → Nat → Nat) : L :=
  (List.range k).flatMap fun i =>
    (List.range 4).flatMap fun j => List.replicate (w i j) (tag i j)

theorem s_flat {A B : Type} (l : List A) (e : A → List B) (f : B → Int) :
    S (l.flatMap e) f = S l (fun a => S (e a) f) := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih]

theorem s_map' {A B : Type} (l : List A) (e : A → B) (f : B → Int) :
    S (l.map e) f = S l (fun a => f (e a)) := by simp [S,List.map_map,Function.comp_def]

theorem s_filterMap' {A B : Type} (xs : List A) (g : A → Option B) (f : B → Int) :
    S (xs.filterMap g) f = S xs (fun x => ((g x).map f).getD 0) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : g a <;> simp [List.filterMap_cons,h,ih]

theorem test_encode (k : Nat) (w : Nat → Nat → Nat) (f : Vec) :
    S (encode k w) f = S (List.range k) (fun i =>
      S (List.range 4) (fun j => (w i j:Int) * f (tag i j))) := by
  rw [encode,s_flat]
  apply s_congr
  intro i _
  rw [s_flat]
  apply s_congr
  intro j _
  exact s_repl _ _ _

theorem tag_uniq {i j p q : Nat} (hj : j<4) (hq : q<4) :
    tag i j = tag p q ↔ i=p ∧ j=q := by unfold tag; omega

theorem s_single {l : L} {i : Nat} (h : l.Nodup) (f : Vec) :
    S l (fun j => if i=j then f j else 0) = if i ∈ l then f i else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [s_cons,ih (List.nodup_cons.mp h).2]
    by_cases eq : i=a
    · subst a; simp [(List.nodup_cons.mp h).1]
    · simp [eq,Ne.symm eq]

theorem coordinate (k : Nat) (w : Nat → Nat → Nat) {i j : Nat} (hi : i<k) (hj : j<4) :
    S (encode k w) (point (tag i j)) = (w i j : Int) := by
  rw [test_encode]
  have e : S (List.range k) (fun p => S (List.range 4)
        (fun q => (w p q:Int)*point (tag i j) (tag p q))) =
      S (List.range k) (fun p => if i=p then w p j else 0) := by
    apply s_congr; intro p _
    by_cases h : i=p
    · subst p; rw [if_pos rfl]
      have e : S (List.range 4) (fun q => (w i q:Int)*point (tag i j) (tag i q)) =
          S (List.range 4) (fun q => if j=q then (w i q:Int) else 0) := by
        apply s_congr; intro q hq
        have u := tag_uniq hj (List.mem_range.mp hq) (i:=i) (p:=i)
        simp [point,u]; split <;> simp
      rw [e,s_single List.nodup_range,if_pos (List.mem_range.mpr hj)]
    · rw [if_neg h]
      have e : S (List.range 4) (fun q => (w p q:Int)*point (tag i j) (tag p q)) =
          S (List.range 4) (fun _ => 0) := by
        apply s_congr; intro q hq
        have u := tag_uniq hj (List.mem_range.mp hq) (i:=i) (p:=p)
        simp [point,u,h]
      rw [e,s_const,Int.mul_zero]
  rw [e,s_single List.nodup_range,if_pos (List.mem_range.mpr hi)]

theorem all_tags (k : Nat) (w : Nat → Nat → Nat) : Tags (4*k) (encode k w) := by
  intro x hx
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
  obtain ⟨j,hj,h⟩ := List.mem_flatMap.mp h
  rw [(List.mem_replicate.mp h).2]
  have := List.mem_range.mp hi
  have := List.mem_range.mp hj
  unfold tag; omega

theorem encode_nonempty {k N : Nat} {o : Object} {G : Graph} (h : Good G k o) :
    encode k (feature k N o) ≠ [] := by
  intro empty
  cases o with
  | vertex i a =>
    have eq := coordinate k (feature k N (.vertex i a)) h.1 (j:=0) (by decide)
    rw [empty,s_nil] at eq
    simp [feature,atVertex,atEdge,vc] at eq
  | edge i j a b =>
    have hi : i<k := by have := h.1; have := h.2.1; omega
    have eq := coordinate k (feature k N (.edge i j a b)) hi (j:=1) (by decide)
    rw [empty,s_nil] at eq
    simp [feature,atVertex,atEdge,ec] at eq

def vectors (G : Graph) (k : Nat) : Input where
  d := 4*k
  items := (candidates G k).map (fun o => encode k (feature k G.n o))
  target := encode k (fun _ => tc k G.n)
  item_ok := by
    intro a ha
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp ha
    exact ⟨encode_nonempty (good_iff.mp ho),all_tags k _⟩
  target_ok := all_tags k (fun _ => tc k G.n)

def Balances (G : Graph) (k : Nat) (xs : List Object) : Prop :=
  ∀ i<k, ∀ j<4,
    S xs (fun o => (feature k G.n o i j : Int)) = (tc k G.n j : Int)

theorem test_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Int) :
    S xs (fun a => S ys (f a)) = S ys (fun b => S xs (fun a => f a b)) := by
  induction xs with
  | nil => simp [s_const]
  | cons a xs ih =>
    rw [s_cons,ih]
    have e : S ys (fun b => S (a::xs) (fun a => f a b)) =
        S ys (fun b => f a b + S xs (fun a => f a b)) := by
      apply s_congr; intro _ _; rw [s_cons]
    rw [e,s_add]

theorem vector_balances (G : Graph) (k : Nat) :
    Solvable (vectors G k) ↔ ∃ xs : List Object, xs.Sublist (candidates G k) ∧ Balances G k xs := by
  constructor
  · rintro ⟨pick,hp,h⟩
    change pick.Sublist ((candidates G k).map (fun o => encode k (feature k G.n o))) at hp
    obtain ⟨xs,sub,rfl⟩ := List.sublist_map_iff.mp hp
    refine ⟨xs,sub,fun i hi j hj => ?_⟩
    have q := h (point (tag i j))
    change S (xs.map _) _ = S (encode k _) _ at q
    rw [s_map',coordinate k _ hi hj] at q
    exact (s_congr (fun o _ => coordinate k (feature k G.n o) hi hj)).symm.trans q
  · rintro ⟨xs,sub,h⟩
    refine ⟨xs.map _,sub.map _,fun f => ?_⟩
    change S (xs.map _) (fun a => S a f) = S (encode k _) f
    rw [s_map',test_encode]
    have e : S xs (fun o => S (encode k (feature k G.n o)) f) =
        S xs (fun o => S (List.range k) (fun i =>
          S (List.range 4) (fun j => (feature k G.n o i j : Int)*f (tag i j)))) :=
      s_congr (fun o _ => test_encode k (feature k G.n o) f)
    rw [e,test_swap]
    apply s_congr; intro i hi
    rw [test_swap]
    apply s_congr; intro j hj
    have mul : S xs (fun o => (feature k G.n o i j:Int)*f (tag i j)) =
        f (tag i j)*S xs (fun o => (feature k G.n o i j:Int)) := by
      rw [← s_scale]; apply s_congr; intro _ _; exact Int.mul_comm _ _
    rw [mul,h i (List.mem_range.mp hi) j (List.mem_range.mp hj),Int.mul_comm]

end MSVC.Degree.Clique
