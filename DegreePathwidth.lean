import DegreeCliqueSize
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace MSVC.Degree
open B

def active (lo hi : Nat → Nat) (k : Nat) (vs : L) :=
  vs.countP (fun v => decide (lo v ≤ k ∧ k ≤ hi v))

/-- A path decomposition given by the nonempty interval of bags for each
    vertex. The last condition counts the vertices in each bag. -/
def Decomposition (t : B) (w : Nat) (keepRoot : Bool) : Prop :=
  ∀ i, ∃ (n : Nat) (lo hi : Nat → Nat),
    lo i=0 ∧ (keepRoot=true → hi i=n) ∧
    (∀ v∈t.vs i, lo v≤hi v ∧ hi v≤n) ∧
    (∀ e∈t.es i, ∃ k, lo e.1≤k ∧ k≤hi e.1 ∧ lo e.2≤k ∧ k≤hi e.2) ∧
    (∀ k≤n, active lo hi k (t.vs i)≤w)

theorem dec_tip : Decomposition .tip 1 true := by
  intro i
  exact ⟨0,fun _ => 0,fun _ => 0, rfl,by simp,by simp [vs],by simp [es],by simp [active,vs]⟩

theorem active_congr (vs : L) {lo hi l h : Nat → Nat} {k j : Nat}
    (e : ∀ v∈vs, (lo v≤k ∧ k≤hi v) ↔ (l v≤j ∧ j≤h v)) :
    active lo hi k vs = active l h j vs := by
  apply List.countP_congr
  intro a ha
  by_cases h1 : lo a≤k ∧ k≤hi a
  · simp [h1,(e a ha).mp h1]
  · have h2 : ¬(l a≤j ∧ j≤h a) := fun y => h1 ((e a ha).mpr y)
    rw [decide_eq_false h1,decide_eq_false h2]

theorem active_empty {vs : L} {lo hi : Nat → Nat} {k : Nat}
    (h : ∀ a∈vs, ¬(lo a≤k ∧ k≤hi a)) : active lo hi k vs=0 := by
  apply List.countP_eq_zero.mpr
  intro a ha
  simp [h a ha]

theorem active_single {t : B} {i k : Nat} {lo hi : Nat → Nat}
    (h : ∀ a∈t.vs i, a≠i → ¬(lo a≤k ∧ k≤hi a)) :
    active lo hi k (t.vs i)≤1 := by
  obtain ⟨z,hz⟩ := t.cons_vs i
  have hn := (t.valid i).1; rw [hz] at hn
  have he : active lo hi k z=0 := active_empty (fun a ha =>
    h a (by rw [hz]; exact List.mem_cons_of_mem _ ha)
      (fun e => (List.nodup_cons.mp hn).1 (e ▸ ha)))
  rw [hz]; unfold active at he ⊢
  rw [List.countP_cons,he]
  split <;> omega

theorem dec_join {l r : B} {a b w : Nat} {keep : Bool}
    (L : Decomposition l a true) (R : Decomposition r b false)
    (ha : a≤w) (hb : b+(if keep then 1 else 0)≤w) (hw : 2≤w) :
    Decomposition (.join l r) w keep := by
  intro i
  let j := i+l.size
  obtain ⟨n,f,g,f0,g0,Lb,Le,Lw⟩ := L i
  obtain ⟨m,u,v,u0,_,Rb,Re,Rw⟩ := R j
  have gg := g0 rfl
  let endTime := n+2+m
  let bridgeEnd := if keep then endTime else n+1
  let lo := fun x => if x<j then f x else if x=j then n+1 else n+2+u x
  let hi := fun x => if x<j then (if x=i then bridgeEnd else g x) else n+2+v x
  have ilt : i<j := by unfold j; have := l.pos; omega
  have splitL : ∀ x∈l.vs i, x<j := fun x hx => ((l.mem _ _).mp hx).2
  have splitR : ∀ x∈r.vs j, ¬x<j := fun x hx => Nat.not_lt.mpr ((r.mem _ _).mp hx).1
  have ext : n≤bridgeEnd ∧ n+1≤bridgeEnd ∧ bridgeEnd≤endTime := by
    unfold bridgeEnd endTime; split <;> omega
  have leftB (x : Nat) (hx : x∈l.vs i) :
      lo x=f x ∧ g x≤hi x ∧ hi x≤endTime := by
    unfold lo hi
    simp only [splitL x hx,if_true]
    have h := Lb x hx
    by_cases e : x=i
    · subst x; simp [ext.1,ext.2.2,gg]
    · simp [e]; unfold endTime; omega
  have rightB (x : Nat) (hx : x∈r.vs j) :
      lo x≤n+2+u x ∧ hi x=n+2+v x ∧ lo x≤hi x ∧ hi x≤endTime := by
    unfold lo hi
    simp only [splitR x hx,if_false]
    have h := Rb x hx
    unfold endTime
    by_cases e : x=j
    · subst x
      simp only [if_true]
      exact ⟨by omega,True.intro,by omega,by omega⟩
    · simp only [if_neg e]
      exact ⟨Nat.le_refl _,True.intro,by omega,by omega⟩
  refine ⟨endTime,lo,hi,by simp [lo,ilt,f0], ?_,?_ ,?_ ,?_⟩
  · intro e; simp [hi,ilt,bridgeEnd,e]
  · intro x hx
    rcases List.mem_append.mp hx with hl|hr
    · have h := leftB x hl
      have b := Lb x hl
      exact ⟨by omega,h.2.2⟩
    · exact ⟨(rightB x hr).2.2.1,(rightB x hr).2.2.2⟩
  · intro e he
    rw [es] at he
    rcases List.mem_cons.mp he with ee|hh
    · cases ee
      refine ⟨n+1,?_,?_,?_,?_⟩
      · simp [lo,ilt,f0]
      · simpa [hi,ilt] using ext.2.1
      · change lo j≤n+1
        simp [lo]
      · change n+1≤hi j
        simp [hi]; omega
    · rcases List.mem_append.mp hh with hl|hr
      · obtain ⟨x,h1,h2,h3,h4⟩ := Le e hl
        have ep := (l.valid i).2 e hl
        have l1 := leftB e.1 ep.1
        have l2 := leftB e.2 ep.2
        exact ⟨x,by omega,by omega,by omega,by omega⟩
      · obtain ⟨x,h1,h2,h3,h4⟩ := Re e hr
        have ep := (r.valid j).2 e hr
        have l1 := rightB e.1 ep.1
        have l2 := rightB e.2 ep.2
        exact ⟨n+2+x,by omega,by omega,by omega,by omega⟩
  · intro x hx
    change x≤endTime at hx
    change active lo hi x (l.vs i ++ r.vs j)≤_
    have add : active lo hi x (l.vs i ++ r.vs j) =
        active lo hi x (l.vs i)+active lo hi x (r.vs j) := by simp [active,List.countP_append]
    rw [add]
    by_cases e : x≤n
    · have eqL : active lo hi x (l.vs i)=active f g x (l.vs i) := by
        apply active_congr; intro p hp
        unfold lo hi
        simp only [splitL p hp,if_true]
        by_cases z : p=i
        · subst p; simp only [if_true]; omega
        · simp [z]
      have eqR : active lo hi x (r.vs j)=0 := by
        apply active_empty; intro p hp
        unfold lo; simp only [splitR p hp,if_false]
        split <;> omega
      rw [eqL,eqR,Nat.add_zero]
      exact Nat.le_trans (Lw _ e) ha
    · have leL : active lo hi x (l.vs i)≤1 := by
        apply active_single; intro p hp hne
        have ff := Lb p hp
        simp only [hi,splitL p hp,if_true,if_neg hne]
        omega
      by_cases eq : x=n+1
      · have leR : active lo hi x (r.vs j)≤1 := by
          apply active_single; intro p hp hne
          simp only [lo,splitR p hp,if_false,if_neg hne]
          omega
        omega
      · have step : n+2≤x := by omega
        have eR : active lo hi x (r.vs j)=active u v (x-(n+2)) (r.vs j) := by
          apply active_congr; intro p hp
          simp only [lo,hi,splitR p hp,if_false]
          by_cases e' : p=j
          · subst p; simp only [if_true,u0]; omega
          · simp only [if_neg e']; omega
        have cap := Rw (x-(n+2)) (by unfold endTime at hx; omega)
        rw [eR]
        cases keep with
        | true => simp at hb; omega
        | false =>
          have eqL : active lo hi x (l.vs i)=0 := by
            apply active_empty; intro p hp
            have ff := Lb p hp
            simp only [hi,splitL p hp,if_true]
            unfold bridgeEnd
            simp only [Bool.false_eq_true,if_false]
            split <;> omega
          simp at hb; omega

theorem dec_relax {t : B} {a b : Nat} {keep : Bool}
    (h : Decomposition t a keep) (le : a≤b) : Decomposition t b false := by
  intro i
  obtain ⟨n,lo,hi,h1,h2,h3,h4,h5⟩ := h i
  exact ⟨n,lo,hi,h1,by simp,h3,h4,fun k hk => Nat.le_trans (h5 k hk) le⟩

theorem dec_star (n : Nat) : Decomposition (star n) 2 true := by
  induction n with
  | zero =>
    intro i; obtain ⟨m,lo,hi,a,b,c,d,e⟩ := dec_tip i
    exact ⟨m,lo,hi,a,b,c,d,fun k h => Nat.le_trans (e k h) (by decide)⟩
  | succ n ih =>
    exact dec_join (keep:=true) ih (dec_relax dec_tip (Nat.le_refl _)) (by decide) (by decide) (by decide)

theorem dec_cluster (xs : L) : Decomposition (cluster xs) 3 true := by
  induction xs with
  | nil =>
    intro i; obtain ⟨m,lo,hi,a,b,c,d,e⟩ := dec_tip i
    exact ⟨m,lo,hi,a,b,c,d,fun k h => Nat.le_trans (e k h) (by decide)⟩
  | cons t ts ih =>
    exact dec_join (keep:=true) ih (dec_relax (dec_star (t-1)) (Nat.le_refl _)) (by decide) (by decide) (by decide)

theorem dec_chain (d l : Nat) (xs : L) {r : B} (h : Decomposition r 3 false) :
    Decomposition (chainTree d l xs r) 3 false := by
  induction xs generalizing l with
  | nil => exact h
  | cons j js ih =>
    exact dec_join (dec_cluster _) (dec_join (keep:=false) (w:=3) (dec_cluster _) (ih 1)
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)

theorem dec_assembly (d : Nat) (b : Bool) (ps : List Piece) :
    Decomposition (assemble d b ps) 3 false := by
  induction ps generalizing b with
  | nil => exact dec_relax (dec_star _) (by decide)
  | cons p ps ih =>
    apply dec_join (a:=2) (b:=3) (dec_star _) ?_ (by decide) (by decide) (by decide)
    cases p with
    | item xs => exact dec_chain d 0 xs (ih false)
    | pad i => exact dec_join (dec_star _) (ih false) (by decide) (by decide) (by decide)

theorem tree_pathwidth_two (I : Input) : Decomposition (tree I) 3 false :=
  dec_assembly I.d true (pieces I)

/- The project owner used Gemini 4 Neon medium for a separate review of
   the mathematical result. Lean checks the declarations below. -/
theorem degree_hardness_reduction (G : Clique.Graph) (k : Nat) :
    let I := Clique.vectors G k
    let (vs,es,K) := output I
    (Clique.HasClique G k ↔ GraphYes vs es K) ∧
    Rooted vs es 0 (tree I).dep ∧ es.Nodup ∧ es.length+1=vs.length ∧
    ShallowSpine (tree I) ∧ Decomposition (tree I) 3 false ∧
    (∀ v ∈ vs, incident es v≤8*k+7) ∧ incident es 0=8*k+7 ∧
    vs.length≤Clique.exponentFactor k * ((G.n+1)*(G.n+1)*((G.n+1)*(G.n+1))) ∧
    let A : Int := (layerFactor (4*k):Int)*unarySize I
    0≤K ∧ K≤(8*k+7:Int)*(A*A+A) := by
  obtain ⟨e,r,p,d,m,s,b⟩ := Clique.clique_to_tree_bound G k
  dsimp only [output] at r ⊢
  exact ⟨e,r,((tree _).simple 0).1,r.count,p,tree_pathwidth_two _,d,m,s,b⟩

end MSVC.Degree

#print axioms MSVC.Degree.tree_pathwidth_two
#print axioms MSVC.Degree.degree_hardness_reduction
