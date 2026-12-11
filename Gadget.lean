import Compose
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace MSVC.B
def down (xs : L) := xs.map (fun t => t-1)
def leaves (ts : L) := (down ts).sum
def shape (u v ts : L) := down u ++ v ++ Z (leaves ts)
def Sat (ts : L) : Desc := fun a x =>
  ∃ u v : L, (u++v).Perm ts ∧ a = u.length ∧ x = shape u v ts
def cluster : L → B
  | [] => tip
  | t::ts => join (cluster ts) (star (t-1))

theorem group (u v ts : L) (t d : Nat) :
    (shape u v ts ++ d::Z (t-1)).Perm (d::(down u ++ v ++ Z (leaves (t::ts)))) := by
  apply (moveFront _ _ d).trans
  apply List.Perm.cons
  have le : leaves (t::ts) = leaves ts + (t-1) := by simp [leaves, down,Nat.add_comm]
  simp only [le,shape,Z,repadd,List.append_assoc]
  exact .refl _

theorem part {t : Nat} {ts u v : L} (h : (u++v).Perm (t::ts)) :
    (∃ w, u.Perm (t::w) ∧ (w++v).Perm ts) ∨
    (∃ w, v.Perm (t::w) ∧ (u++w).Perm ts) := by
  have mem := h.mem_iff.mpr List.mem_cons_self
  rcases List.mem_append.mp mem with hu|hv
  · have p := List.perm_cons_erase hu
    exact .inl ⟨_,p,((p.append_right v).symm.trans h).cons_inv⟩
  · have p := List.perm_cons_erase hv
    exact .inr ⟨_,p,(((p.append_left u).trans List.perm_middle).symm.trans h).cons_inv⟩

theorem good_cluster (ts : L) (pos : ∀ t ∈ ts, 1 ≤ t) : Good (cluster ts) (Sat ts) := by
  induction ts with
  | nil =>
    apply convert good_tip
    · rintro _ _ ⟨rfl,rfl⟩; exact ⟨[],⟨[],[],.refl _,rfl,rfl⟩,.refl _⟩
    · rintro _ _ ⟨u,v,h,rfl,rfl⟩
      have := h.length_eq; simp at this
      obtain ⟨rfl,rfl⟩ := this
      exact ⟨[],⟨rfl,rfl⟩,.refl _⟩
  | cons t ts ih =>
    obtain ⟨ht,hs⟩ := List.forall_mem_cons.mp pos
    apply convert (joinGood false (ih hs) (good_star (t-1)) (by simp))
    · rintro _ _ ⟨a,b,x,y,k,⟨u,v,h,rfl,rfl⟩,⟨rfl,rfl⟩,hk,_,rfl,rfl⟩
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · refine ⟨_,⟨u,t::v,List.perm_middle.trans (h.cons t),rfl,rfl⟩,?_⟩
        rw [show t-1+(1-0) = t by omega]
        apply (group u v ts t t).trans
        unfold shape
        exact (List.perm_middle (l₁ := down u) (l₂ := v) (a := t) |>.append_right _).symm
      · exact ⟨_,⟨t::u,v,h.cons t,rfl,rfl⟩,group u v ts t (t-1)⟩
    · rintro _ _ ⟨u,v,h,rfl,rfl⟩
      rcases part h with ⟨w,pu,ph⟩|⟨w,pv,ph⟩
      · refine ⟨_,⟨w.length,t-1,shape w v ts,Z (t-1),1,⟨w,v,ph,rfl,rfl⟩,
          ⟨rfl,rfl⟩,by decide,by simp,pu.length_eq,rfl⟩,?_⟩
        apply (group w v ts t (t-1)).trans
        exact ((pu.symm.map (fun t => t-1)).append_right v).append_right _
      · refine ⟨_,⟨u.length,t-1,shape u w ts,Z (t-1),0,⟨u,w,ph,rfl,rfl⟩,
          ⟨rfl,rfl⟩,by decide,by simp,rfl,rfl⟩,?_⟩
        rw [show t-1+(1-0) = t by omega]
        apply (group u w ts t t).trans
        exact ((List.perm_middle (l₁ := down u) (l₂ := w) (a := t)).symm.trans
          (pv.symm.append_left _)).append_right _

variable {m : Nat}
def rowsTree (m : Nat) : List (Row m) → B
  | [] => star (D m + 2)
  | a::as => join (rowsTree m as) (cluster (params a))
def baseLeaves (rs : List (Row m)) := D m + 2 + leaves (rs.flatMap params)
def RowsP (rs : List (Row m)) : Desc := fun a x =>
  ∃ l : List (Move m), l.map Move.row = rs ∧ a = D m + 2 + rs.length ∧
    x = l.flatMap gadget ++ Z (baseLeaves rs)

theorem row_perm (r : Row m) (rs : List (Row m)) (u v x : L) :
    ((x ++ Z (baseLeaves rs)) ++ u.length::shape u v (params r)).Perm
      ((u.length::(down u ++ v)) ++ x ++ Z (baseLeaves (r::rs))) := by
  have e : baseLeaves (r::rs) = leaves (params r) + baseLeaves rs := by
    simp only [baseLeaves, leaves, down, List.flatMap_cons, List.map_append, sumapp]; omega
  rw [e]; unfold Z; rw [repadd]
  apply List.perm_append_comm.trans
  change (((u.length::(down u ++ v)) ++ Z (leaves (params r))) ++
    (x ++ Z (baseLeaves rs))).Perm _
  exact flip4 _ _ _ _

theorem good_rows (hm : 1 ≤ m) (rs : List (Row m)) : Good (rowsTree m rs) (RowsP rs) := by
  induction rs with
  | nil =>
    apply convert (good_star (D m+2))
    · rintro _ _ ⟨rfl,rfl⟩
      exact ⟨_,⟨[],rfl,rfl,rfl⟩,.refl _⟩
    · rintro _ _ ⟨l,h,rfl,rfl⟩
      simp at h; subst l; exact ⟨_,⟨rfl,rfl⟩,.refl _⟩
  | cons r rs ih =>
    have hc := good_cluster (params r) (by
      intro t ht; have := params_ok r ht; omega)
    apply convert (joinGood true ih hc (by
      rintro _ a x b y ⟨l,hl,rfl,rfl⟩ ⟨u,v,h,rfl,rfl⟩
      have e := h.length_eq; rw [List.length_append, params_len hm] at e; omega))
    · rintro _ _ ⟨a,b,x,y,k,⟨l,hl,rfl,rfl⟩,⟨u,v,h,rfl,rfl⟩,_,hk,rfl,rfl⟩
      rw [hk rfl]
      let mv : Move m := ⟨r,u,v,h⟩
      refine ⟨_,⟨mv::l,by rw [List.map_cons,hl],by simp [Nat.add_assoc],rfl⟩,?_⟩
      rw [List.flatMap_cons]
      exact row_perm r rs u v _
    · rintro _ _ ⟨l,hl,rfl,rfl⟩
      cases l with
      | nil => simp at hl
      | cons mv l =>
        obtain ⟨e,htail⟩ := List.cons.inj hl
        subst r
        refine ⟨_,⟨_,_,_,_,1,⟨l,htail,rfl,rfl⟩,⟨mv.moved,mv.kept,mv.legal,rfl,rfl⟩,
          by decide,by simp,by simp [Nat.add_assoc],rfl⟩,?_⟩
        rw [List.flatMap_cons]
        exact row_perm mv.row rs mv.moved mv.kept _
end MSVC.B

namespace MSVC
variable {m : Nat}
namespace B
def packed (rs : List (Row m)) : L → B
  | [] => rowsTree m rs
  | t::ts => join (packed rs ts) (star t)

def FullP (rs : List (Row m)) (ts : L) : Desc := fun a x =>
  ∃ l : List (Move m), l.map Move.row = rs ∧ a = D m + 2 + rs.length + ts.length ∧
    x = ts ++ l.flatMap gadget ++ Z (D m + 2 + ts.sum + leaves (rs.flatMap params))

theorem pad_perm (rs : List (Row m)) (ts x : L) (t : Nat) :
    ((ts ++ x ++ Z (D m + 2 + ts.sum + leaves (rs.flatMap params))) ++ t::Z t).Perm
    ((t::ts) ++ x ++ Z (D m + 2 + (t::ts).sum + leaves (rs.flatMap params))) := by
  have e : D m + 2 + (t::ts).sum + leaves (rs.flatMap params) =
      D m + 2 + ts.sum + leaves (rs.flatMap params) + t := by rw [List.sum_cons]; omega
  rw [e]
  apply List.perm_middle.trans
  unfold Z; rw [repadd (D m + 2 + ts.sum + leaves (rs.flatMap params)) t]
  simp only [List.cons_append,List.append_assoc]; exact .refl _

theorem good_packed (hm : 1 ≤ m) (rs : List (Row m)) (ts : L) (b : Bounded (D m) ts) :
    Good (packed rs ts) (FullP rs ts) := by
  induction ts with
  | nil => exact good_rows hm rs
  | cons t ts ih =>
    obtain ⟨ht,hb⟩ := List.forall_mem_cons.mp b
    apply convert (joinGood true (ih hb) (good_star t) (by
      rintro _ _ _ _ _ ⟨l,hl,rfl,rfl⟩ ⟨rfl,rfl⟩; omega))
    · rintro _ _ ⟨a,b,x,y,k,⟨l,hl,rfl,rfl⟩,⟨hbq,hy⟩,_,h,rfl,rfl⟩
      subst b; subst y; rw [h rfl]
      exact ⟨_,⟨l,hl,by simp [Nat.add_assoc],rfl⟩,pad_perm rs ts _ t⟩
    · rintro _ _ ⟨l,hl,rfl,rfl⟩
      exact ⟨_,⟨_,_,_,_,1,⟨l,hl,rfl,rfl⟩,⟨rfl,rfl⟩,by decide,by simp,
        by simp [Nat.add_assoc],rfl⟩,pad_perm rs ts _ t⟩

theorem dep_star (k : Nat) : (star k).dep ≤ 1 := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k h => rw [star,dep,dep]; omega
theorem dep_cluster (ts : L) : (cluster ts).dep ≤ 2 := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts h => have := dep_star (t-1); rw [cluster,dep]; omega
theorem dep_rows (rs : List (Row m)) : (rowsTree m rs).dep ≤ 3 := by
  induction rs with
  | nil => rw [rowsTree]; have := dep_star (D m+2); omega
  | cons a rs h => have := dep_cluster (params a); rw [rowsTree,dep]; omega
theorem dep_packed (rs : List (Row m)) (ts : L) : (packed rs ts).dep ≤ 3 := by
  induction ts with
  | nil => exact dep_rows rs
  | cons t ts h => have := dep_star t; rw [packed,dep]; omega
end B

def tree (I : Instance m) := B.packed I.rows (stars I)
def vertices (I : Instance m) := (tree I).vs 0
def edges (I : Instance m) := (tree I).es 0

theorem realizes_tree (I : Instance m) : Realizes I (vertices I) (edges I) := by
  have cert : (tree I).Good (B.FullP I.rows (stars I)) :=
    B.good_packed I.pos _ _ (pad_bounded _ _ _)
  constructor
  · exact (tree I).valid 0
  · intro l hl
    obtain ⟨ys,ho,hp⟩ := cert.make _ _ ⟨l,hl,rfl,rfl⟩
    obtain ⟨us,hu,eq⟩ := B.encode ho 0
    refine ⟨us,hu,?_⟩
    unfold vertices; rw [eq]; exact hp.symm.cons _
  · intro us hu
    obtain ⟨a,xs,ho,eq⟩ := B.decode (tree I) 0 hu
    obtain ⟨b,ys,⟨l,hl,rfl,rfl⟩,norm⟩ := cert.fix a xs ho 0
    exact ⟨l,hl,by unfold vertices; rw [eq]; exact norm⟩

theorem tree_iff (I : Instance m) :
    Cover I ↔ GraphYes (vertices I) (edges I) (limit2 I) :=
  graph_reduction I _ _ (realizes_tree I)
theorem tree_structure (I : Instance m) :
    ∃ h ≤ 3, B.Rooted (vertices I) (edges I) 0 h :=
  ⟨_, B.dep_packed I.rows (stars I), (tree I).rooted 0⟩
end MSVC
#print axioms MSVC.realizes_tree
#print axioms MSVC.tree_iff
