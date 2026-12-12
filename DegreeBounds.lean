import DegreeReduction
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace MSVC.Degree
open B

theorem counts_join (l r : B) :
    counts (.join l r) =
      ((counts l).1+1,(counts l).2++((counts r).1+1)::(counts r).2) := by
  cases h : counts l <;> cases g : counts r <;> simp only [counts,h,g]

def Off (H : Nat) (t : B) := Bounded H (counts t).2

theorem off_star (H n : Nat) (h : 1≤H) : Off H (star n) := by
  intro i hi
  rw [count_star] at hi
  rw [(List.mem_replicate.mp hi).2]
  exact h

theorem off_cluster {H : Nat} {ts : L} (h : 1≤H) (b : Bounded H ts) :
    Off H (cluster ts) := by
  intro i hi
  rcases (count_cluster ts).2 i hi with rfl|⟨t,ht,rfl⟩
  · exact h
  · have := b t ht; omega

theorem off_join {H : Nat} {l r : B} (h : Off H l) (g : Off H r)
    (r0 : (counts r).1+1≤H) : Off H (.join l r) := by
  intro i hi
  change i ∈ (counts (.join l r)).2 at hi
  rw [counts_join] at hi
  rcases List.mem_append.mp hi with hi|hi
  · exact h i hi
  · rcases List.mem_cons.mp hi with hi|hi
    · exact hi ▸ r0
    · exact g i hi

theorem chain_count {d : Nat} {ts : L} {l : Nat} {r : B} (nz : ts≠[])
    (ht : Tags d ts) (hl : l≤1)
    (r0 : (counts r).1+1≤hubDegree d) (rr : Off (hubDegree d) r) :
    (counts (chainTree d l ts r)).1 ≤ dimensionCap d ∧ Off (hubDegree d) (chainTree d l ts r) := by
  induction ts generalizing l with
  | nil => contradiction
  | cons j js ih =>
    have hj := label_some (ht j List.mem_cons_self)
    have he := label_none d
    have hh : 1≤hubDegree d := by unfold hubDegree dimensionCap; omega
    have ck1 := (count_cluster (odd d l j)).1
    have ck2 := (count_cluster (even d js)).1
    have H1 : l+1≤2 := by omega
    have H2 : flag js+1≤2 := by have := flag_le js; omega
    have L1 := sat_length H1 hj
    have L2 := sat_length H2 he
    change (odd d l j).length+(l+1)=_ at L1
    change (even d js).length+(flag js+1)=_ at L2
    have b1 : Off (hubDegree d) (cluster (odd d l j)) := off_cluster hh (fun a ha => by
      have := (sat_pos_le hj ha).2
      unfold hubDegree; omega)
    have b2 : Off (hubDegree d) (cluster (even d js)) := off_cluster hh (fun a ha => by
      have := (sat_pos_le he ha).2
      unfold hubDegree; omega)
    unfold chainTree
    refine ⟨by rw [counts_join]; change (counts (cluster (odd d l j))).1+1≤_; omega,?_⟩
    apply off_join b1
    · apply off_join b2
      · cases js with
        | nil => exact rr
        | cons i is =>
          exact (ih (l:=1) (by simp) (fun i hi => ht _ (List.mem_cons_of_mem _ hi)) (by decide)).2
      · cases js with
        | nil => exact r0
        | cons i is =>
          have a := (ih (l:=1) (by simp) (fun i hi => ht _ (List.mem_cons_of_mem _ hi)) (by decide)).1
          unfold hubDegree; omega
    · rw [counts_join]
      change (counts (cluster (even d js))).1+1+1≤_
      unfold hubDegree; omega

theorem assembly_count (d : Nat) (ps : List Piece) (b : Bool)
    (h : ∀ p ∈ ps, Piece.ok d p) :
    (counts (assemble d b ps)).1 = hubDegree d-(if b then 0 else 1) ∧
    Off (hubDegree d) (assemble d b ps) := by
  have hb : 1≤hubDegree d := by unfold hubDegree dimensionCap; omega
  induction ps generalizing b with
  | nil =>
    refine ⟨?_,off_star _ _ hb⟩
    simp only [assemble,count_star,hubLeaves,hubDegree,Prod.fst]
    cases b <;> simp <;> omega
  | cons p ps ih =>
    obtain ⟨er,or⟩ := ih false (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have rr : (counts (assemble d false ps)).1+1≤hubDegree d := by
      rw [er]; simp; omega
    have hp := h _ List.mem_cons_self
    have ok : (counts (pieceTree d p (assemble d false ps))).1 ≤ dimensionCap d+1 ∧
        Off (hubDegree d) (pieceTree d p (assemble d false ps)) := by
      cases p with
      | item xs =>
        have w := chain_count hp.1 hp.2 (by decide : 0≤1) rr or
        change (counts (chainTree d 0 xs (assemble d false ps))).1≤_ ∧ _
        exact ⟨by have := w.1; omega,w.2⟩
      | pad i =>
        change i≤dimensionCap d at hp
        refine ⟨?_,off_join (off_star _ _ hb) or rr⟩
        simp [pieceTree,counts_join,count_star,hp]
    unfold assemble
    constructor
    · simp only [counts_join,count_star,hubLeaves,hubDegree,Prod.fst]
      cases b <;> simp <;> omega
    · apply off_join (off_star _ _ hb) ok.2
      unfold hubDegree
      have := ok.1; omega

theorem max_degree (I : Input) :
    (∀ v ∈ (tree I).vs 0, incident ((tree I).es 0) v ≤ hubDegree I.d) ∧
    incident ((tree I).es 0) 0 = hubDegree I.d := by
  obtain ⟨a,b⟩ := assembly_count I.d (pieces I) true (pieces_ok I)
  change (counts (tree I)).1 = _ at a
  simp only [Bool.true_eq,if_true,Nat.sub_zero] at a
  refine ⟨degrees_bounded (fun v hv => ?_),?_⟩
  · rcases List.mem_cons.mp hv with h | h
    · exact h ▸ Nat.le_of_eq a
    · exact b v h
  · have e := counts_spec (tree I) 0
    obtain ⟨x,hx⟩ := (tree I).cons_vs 0
    rw [hx,List.map_cons] at e
    rw [(List.cons.inj e).1,a]

theorem star_size (n : Nat) : (star n).size=n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [star,size,ih]

theorem cluster_size (ts : L) (pos : ∀ i ∈ ts, 1≤i) : (cluster ts).size=1+ts.sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [cluster,size,star_size,ih (fun i hi => pos i (List.mem_cons_of_mem _ hi)),List.sum_cons]
    have := pos t List.mem_cons_self
    omega

theorem list_sum_le {xs : L} {H : Nat} (h : Bounded H xs) : xs.sum ≤ xs.length*H := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    have h1 := h i List.mem_cons_self
    have h2 := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega

def units (xs : List L) : Nat := (xs.map List.length).sum
def stationSize (d : Nat) : Nat := 1+dimensionCap d*dimensionCap d

theorem sat_cluster_size {d r : Nat} {j : Option Nat} (hj : Label d j) (hr : r≤2) :
    (cluster (satellites d r j)).size ≤ stationSize d := by
  rw [cluster_size _ (fun _ h => (sat_pos_le hj h).1)]
  have le := list_sum_le (fun i hi => (sat_pos_le hj hi).2 : Bounded (dimensionCap d) (satellites d r j))
  have ll := sat_length hr hj
  have m := Nat.mul_le_mul_right (dimensionCap d) (show (satellites d r j).length≤dimensionCap d by omega)
  unfold stationSize
  omega

theorem chain_size {d l : Nat} {ts : L} {r : B} (h : Tags d ts) (hl : l≤1) :
    (chainTree d l ts r).size ≤ r.size + (2*stationSize d)*ts.length := by
  induction ts generalizing l with
  | nil => simp [chainTree]
  | cons j js ih =>
    have a := sat_cluster_size (label_some (h _ List.mem_cons_self)) (r:=l+1) (by omega)
    have b := sat_cluster_size (label_none d) (r:=flag js+1) (by have := flag_le js; omega)
    change (cluster (odd d l j)).size ≤ _ at a
    change (cluster (even d js)).size ≤ _ at b
    have c := ih (l:=1) (fun i hi => h i (List.mem_cons_of_mem _ hi)) (by decide)
    dsimp only [chainTree,size,List.length_cons]
    change (cluster (odd d l j)).size + ((cluster (even d js)).size + _) ≤ _
    rw [Nat.mul_add,Nat.mul_one,Nat.two_mul (stationSize d)]
    rw [Nat.two_mul (stationSize d)] at c
    omega

def weight (d : Nat) : Piece → Nat
  | .item ts => (2*stationSize d)*ts.length
  | .pad _ => dimensionCap d+1

theorem assembly_size (d : Nat) (b : Bool) (ps : List Piece)
    (h : ∀ p ∈ ps, Piece.ok d p) :
    (assemble d b ps).size ≤ (ps.length+1)*(hubDegree d+1) + (ps.map (weight d)).sum := by
  have lh (u v : Bool) : hubLeaves d u v ≤ hubDegree d := by
    cases u <;> cases v <;> simp [hubLeaves,hubDegree] <;> omega
  induction ps generalizing b with
  | nil => simpa [assemble,star_size] using lh b true
  | cons p ps ih =>
    have hh := ih false (fun p hi => h p (List.mem_cons_of_mem _ hi))
    have hp := h _ List.mem_cons_self
    have step : (pieceTree d p (assemble d false ps)).size ≤ (assemble d false ps).size + weight d p := by
      cases p with
      | item ts => exact chain_size hp.2 (by decide)
      | pad i =>
        change i ≤ dimensionCap d at hp
        simp only [pieceTree,weight,size,star_size]
        omega
    simp only [assemble,size,star_size,List.length_cons,List.map_cons,List.sum_cons]
    rw [Nat.add_mul,Nat.one_mul]
    have := lh b false
    omega

end MSVC.Degree
