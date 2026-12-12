import DegreeStations
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace MSVC.Degree
open B

inductive Direction where | either | left | right

def Allows (m : Direction) (k : Nat) : Prop :=
  k ≤ 1 ∧ (m = .left → k = 1) ∧ (m = .right → k = 0)

def Merge (m : Direction) (P Q : Desc) : Desc := fun c z =>
  ∃ a b x y k, P a x ∧ Q b y ∧ Allows m k ∧
    c = a+k ∧ z = x ++ (b+(1-k))::y

/-- The root of a suffix may receive one additional unit from the preceding
    spine edge. The predicate itself records only the internal orientation. -/
structure Safe (t : B) (P : Desc) : Prop where
  make : ∀ a x, P a x → ∃ y, Orient t a y ∧ y.Perm x
  fix : ∀ a x, Orient t a x → ∀ k ≤ 1, ∃ b y, P b y ∧ Normalize ((a+k)::x) ((b+k)::y)

theorem safe_good {t : B} {P : Desc} (h : Good t P) : Safe t P :=
  ⟨h.make,fun a x e k _ => h.fix a x e k⟩

theorem safe_convert {t : B} {P Q : Desc} (h : Safe t P)
    (f : ∀ a x, P a x → ∃ y, Q a y ∧ x.Perm y)
    (g : ∀ a x, Q a x → ∃ y, P a y ∧ y.Perm x) : Safe t Q := by
  constructor
  · intro a x hx
    obtain ⟨y,p,e⟩ := g a x hx
    obtain ⟨w,ho,hp⟩ := h.make a y p
    exact ⟨w,ho,hp.trans e⟩
  · intro a x ho k hk
    obtain ⟨b,y,hy,hn⟩ := h.fix a x ho k hk
    obtain ⟨z,hz,eq⟩ := f b y hy
    exact ⟨b,z,hz,.chain hn (.perm (eq.cons _))⟩

theorem prepend {l r : B} {P Q : Desc} (m : Direction) (h : Good l P) (g : Safe r Q)
    (dl : m = .left → ∀ a x b y, P a x → Q b y → b ≤ a)
    (dr : m = .right → ∀ a x b y, P a x → Q b y → a+1 ≤ b) :
    Safe (.join l r) (Merge m P Q) := by
  constructor
  · rintro _ _ ⟨a,b,x,y,k,ha,hb,hk,rfl,rfl⟩
    obtain ⟨xs,ox,px⟩ := h.make a x ha
    obtain ⟨ys,oy,py⟩ := g.make b y hb
    exact ⟨_,.edge k hk.1 ox oy,px.append (py.cons _)⟩
  · intro c z o extra he
    cases o with
    | @edge _ _ u v xs ys k hk ox oy =>
      obtain ⟨a,x,ha,nx⟩ := h.fix u xs ox (k+extra)
      obtain ⟨b,y,hb,ny⟩ := g.fix v ys oy (1-k) (by omega)
      have step : Normalize ((u+k+extra)::(xs ++ (v+(1-k))::ys))
          ((a+k+extra)::(x ++ (b+(1-k))::y)) := by
        rw [Nat.add_assoc, Nat.add_assoc a]
        exact .chain (nr nx _) (nc _ (nl x ny))
      have left : m=.left → k=0 → ∃ c z, Merge m P Q c z ∧
          Normalize ((u+k+extra)::(xs ++ (v+(1-k))::ys)) ((c+extra)::z) := by
        rintro rfl rfl
        have le := dl rfl a x b y ha hb
        refine ⟨a+1, x++b::y, ⟨a,b,x,y,1,ha,hb,by simp [Allows],rfl,rfl⟩,.chain step ?_⟩
        have s := Normalize.shift b (a+extra) (x++y) (by omega)
        rw [show a+1+extra = a+extra+1 by omega]
        exact .chain (.perm (((moveFront x y (b+1)).cons (a+extra)).trans (.swap _ _ _)))
          (.chain s (.perm ((List.Perm.swap _ _ _).trans ((moveFront x y b).symm.cons _))))
      have right : m=.right → k=1 → ∃ c z, Merge m P Q c z ∧
          Normalize ((u+k+extra)::(xs ++ (v+(1-k))::ys)) ((c+extra)::z) := by
        rintro rfl rfl
        have le := dr rfl a x b y ha hb
        refine ⟨a,x++(b+1)::y,⟨a,b,x,y,0,ha,hb,by simp [Allows],by omega,rfl⟩,.chain step ?_⟩
        rw [show a+1+extra=a+extra+1 by omega]
        exact .chain (.perm ((moveFront x y b).cons _))
          (.chain (.shift _ _ _ (by omega)) (.perm ((moveFront x y (b+1)).symm.cons _)))
      by_cases hl : m = .left ∧ k=0
      · exact left hl.1 hl.2
      by_cases hr : m = .right ∧ k=1
      · exact right hr.1 hr.2
      have hL (e : m=.left) : k=1 := by
        have nk : k≠0 := fun ff => hl ⟨e,ff⟩
        omega
      have hR (e : m=.right) : k=0 := by
        have nk : k≠1 := fun ff => hr ⟨e,ff⟩
        omega
      exact ⟨_,_,⟨a,b,x,y,k,ha,hb,⟨hk,hL,hR⟩,rfl,rfl⟩,step⟩

theorem safe_yes {t : B} {P : Desc} (h : Safe t P) (K : Int) :
    Five.yes t K ↔ ∃ a x, P a x ∧ Feasible (a::x) K := by
  rw [Five.orient_iff]
  constructor
  · rintro ⟨a,x,ho,f⟩
    obtain ⟨b,y,hy,norm⟩ := h.fix a x ho 0 (by decide)
    rw [Nat.add_zero,Nat.add_zero] at norm
    exact ⟨b,y,hy,normalize_safe norm K f⟩
  · rintro ⟨a,x,hx,f⟩
    obtain ⟨y,ho,p⟩ := h.make a x hx
    exact ⟨a,y,ho,feasible_perm (p.symm.cons _) f⟩

def counts : B → Nat × L
  | .tip => (0,[])
  | .join l r =>
    let (a,x) := counts l
    let (b,y) := counts r
    (a+1,x++(b+1)::y)

def incident (es : List Edge) (v : Nat) :=
  es.countP (fun e => decide (v=e.1 ∨ v=e.2))

theorem counts_spec (t : B) (i : Nat) :
    (t.vs i).map (incident (t.es i)) = (counts t).1::(counts t).2 := by
  induction t generalizing i with
  | tip => rfl
  | join l r ihl ihr =>
    have mem_l : ∀ v ∈ l.vs i, ∀ e ∈ r.es (i+l.size), v≠e.1 ∧ v≠e.2 := by
      intro v hv e he
      have h := (r.valid _).2 _ he
      exact ⟨fun eq => B.split l r i v hv (eq.symm ▸ h.1),
             fun eq => B.split l r i v hv (eq.symm ▸ h.2)⟩
    have mem_r : ∀ v ∈ r.vs (i+l.size), ∀ e ∈ l.es i, v≠e.1 ∧ v≠e.2 := by
      intro v hv e he
      have h := (l.valid _).2 _ he
      exact ⟨fun eq => B.split l r i _ h.1 (eq ▸ hv),
             fun eq => B.split l r i _ h.2 (eq ▸ hv)⟩
    have I : ∀ v ∈ l.vs i, incident ((.join l r : B).es i) v =
        incident (l.es i) v + if v=i then 1 else 0 := by
      intro v hv
      have hr : incident (r.es (i+l.size)) v = 0 := by
        unfold incident
        apply List.countP_eq_zero.mpr
        intro e he; have h := mem_l v hv e he
        simp [h.1,h.2]
      have neq := (mem_l v hv)
      have vne : v ≠ i+l.size := by intro e; exact B.split l r i v hv (e.symm ▸ r.fst _)
      simp only [es,incident,List.countP_cons,List.countP_append, vne, or_false]
      change _ = _
      unfold incident at hr
      rw [hr,Nat.add_zero]
      by_cases q : v=i <;> simp [q,Nat.add_comm]
    have J : ∀ v ∈ r.vs (i+l.size), incident ((.join l r : B).es i) v =
        incident (r.es (i+l.size)) v + if v=i+l.size then 1 else 0 := by
      intro v hv
      have hl : incident (l.es i) v = 0 := by
        unfold incident
        apply List.countP_eq_zero.mpr
        intro e he; have h := mem_r v hv e he
        simp [h.1,h.2]
      have vne : v ≠ i := by intro e; exact B.split l r i i (l.fst _) (e ▸ hv)
      simp only [es,incident,List.countP_cons,List.countP_append, vne, false_or]
      unfold incident at hl
      rw [hl,Nat.zero_add]
      by_cases q : v=i+l.size <;> simp [q,Nat.add_comm]
    have shift (s : B) (j : Nat) (hn : ∀ v ∈ s.vs j, incident ((.join l r : B).es i) v =
          incident (s.es j) v + if v=j then 1 else 0)
        (eq : (s.vs j).map (incident (s.es j)) = (counts s).1::(counts s).2) :
        (s.vs j).map (incident ((.join l r : B).es i)) = ((counts s).1+1)::(counts s).2 := by
      have nd := (s.valid j).1
      obtain ⟨vs, hv⟩ := s.cons_vs j
      rw [hv] at nd eq hn ⊢
      simp only [List.map_cons,List.cons.injEq] at eq ⊢
      refine ⟨by rw [hn _ (by simp),eq.1,if_pos rfl],?_⟩
      rw [← eq.2]
      apply List.map_congr_left; intro v h
      have ne : v ≠ j := fun e => (List.nodup_cons.mp nd).1 (e ▸ h)
      rw [hn v (by simp [h]),if_neg ne,Nat.add_zero]
    rw [vs,List.map_append,shift l i I (ihl i),shift r _ J (ihr _),counts]
    cases counts l <;> cases counts r <;> rfl

theorem degrees_bounded {t : B} {H : Nat} (h : Bounded H ((counts t).1::(counts t).2)) :
    ∀ v ∈ t.vs 0, incident (t.es 0) v ≤ H := by
  intro v hv
  apply h
  rw [← counts_spec]
  exact List.mem_map.mpr ⟨_,hv,rfl⟩

theorem count_star (n : Nat) : counts (star n) = (n,List.replicate n 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [star,counts,ih]
    change (n+1,List.replicate n 1++[1]) = _
    have hrep (j : Nat) : List.replicate j 1 ++ [1] = List.replicate (j+1) 1 := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [List.replicate_succ,List.cons_append,ih]
    rw [hrep]

theorem count_cluster (ts : L) :
    (counts (cluster ts)).1 = ts.length ∧
    ∀ x ∈ (counts (cluster ts)).2, x = 1 ∨ ∃ t ∈ ts, x = (t-1)+1 := by
  induction ts with
  | nil => simp [cluster,counts]
  | cons t ts ih =>
    rw [cluster,counts,count_star]
    cases h : counts (cluster ts) with
    | mk a z =>
      simp only [h,Prod.fst,Prod.snd] at ih
      simp only [Prod.fst,Prod.snd,List.length_cons,List.mem_append,List.mem_cons]
      refine ⟨congrArg (·+1) ih.1,?_⟩
      intro x hx
      rcases hx with hx | hx | hx
      · rcases ih.2 x hx with e | ⟨u,hu,e⟩
        · exact Or.inl e
        · exact Or.inr ⟨u,Or.inr hu,e⟩
      · exact Or.inr ⟨t,Or.inl rfl,hx⟩
      · exact Or.inl (List.mem_replicate.mp hx).2

end MSVC.Degree
