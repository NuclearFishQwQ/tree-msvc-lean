import DegreeChains
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace MSVC.Degree
open B

def wire (ts : L) : Direction := match ts with | [] => .right | _::_ => .either
def chainTree (d : Nat) : Nat → L → B → B
  | _, [], r => r
  | l, j::js, r => .join (cluster (odd d l j)) (.join (cluster (even d js)) (chainTree d 1 js r))
def chainP (d : Nat) : Nat → L → Desc → Desc
  | _, [], Q => Q
  | l, j::js, Q => Merge .either (Sat (odd d l j))
      (Merge (wire js) (Sat (even d js)) (chainP d 1 js Q))

theorem sat_root {a : Nat} {x ts : L} (p : Sat ts a x) : a ≤ ts.length := by
  obtain ⟨u,v,h,rfl,rfl⟩ := p
  have := h.length_eq; simp only [List.length_append] at this; omega

theorem chain_root {d l a j : Nat} {x js : L} {Q : Desc} (hl : l≤1)
    (ht : Tags d (j::js)) (p : chainP d l (j::js) Q a x) : a ≤ dimensionCap d := by
  obtain ⟨u,v,us,vs,k,hp,_,hk,rfl,_⟩ := p
  have le := sat_root hp
  have len := sat_length (r:=l+1) (by omega) (label_some (ht j List.mem_cons_self))
  change (odd d l j).length+(l+1)=_ at len
  have := hk.1; omega

theorem chain_safe {d : Nat} {rt : B} {Q : Desc}
    (R : Safe rt Q) (root : ∀ a x, Q a x → dimensionCap d+2 ≤ a)
    (ts : L) (ht : Tags d ts) (l : Nat) (hl : l≤1) :
    Safe (chainTree d l ts rt) (chainP d l ts Q) := by
  induction ts generalizing l with
  | nil => exact R
  | cons j js ih =>
    have l1 := label_some (ht j List.mem_cons_self)
    have l2 := label_none d
    have hg := ih (fun j h => ht j (List.mem_cons_of_mem _ h)) 1 (by decide)
    have h1 := good_cluster (odd d l j) (fun _ h => (sat_pos_le l1 h).1)
    have h2 := good_cluster (even d js) (fun _ h => (sat_pos_le l2 h).1)
    unfold chainTree chainP
    apply prepend .either h1
    · apply prepend (wire js) h2 hg
      · cases js <;> simp [wire]
      · intro e a x b y ha hb
        cases js with
        | nil =>
          have cap := sat_length (r:=flag []+1) (by decide) l2
          have le := sat_root ha
          have big := root b y hb
          change (even d []).length+1=dimensionCap d at cap
          omega
        | cons j js => cases e
    · simp
    · simp

theorem chain_out {d l b a : Nat} {j : Nat} {js z : L} {Q : Desc}
    (p : chainP d l (j::js) Q a z) (hb : b≤l) :
    ∃ ds c ys, Q c ys ∧ Trace d (j::js) l b ds ∧
      ∀ f, mass ((a+b)::z) f = mass ds f + mass ((c+1)::ys) f := by
  induction js generalizing l b a j z with
  | nil =>
    obtain ⟨s,w,us,vs,k,⟨u,v,pu,rfl,rfl⟩,g,hk,rfl,rfl⟩ := p
    obtain ⟨x,y,ss,rs,q,⟨u',v',pv,rfl,rfl⟩,hr,hq,rfl,rfl⟩ := g
    have q0 := hq.2.2 rfl
    subst q
    have h := Trace.cons (d:=d) (j:=j) (js:=[]) (l:=l) (b:=b) (p:=k) (q:=0)
      hk.1 (by decide) pu pv (.nil 1 0)
    refine ⟨_,_,_,hr,h,fun f => ?_⟩
    simp only [part,mass_cons,mass_append,mass_nil,Int.add_zero,Nat.add_zero,Nat.sub_zero]
    rw [show u.length+k+b=u.length+(b+k) by omega]
    omega
  | cons i is ih =>
    obtain ⟨s,w,us,vs,k,⟨u,v,pu,rfl,rfl⟩,g,hk,rfl,rfl⟩ := p
    obtain ⟨x,y,ss,rs,q,⟨u',v',pv,rfl,rfl⟩,hr,hq,rfl,rfl⟩ := g
    obtain ⟨ds,c,ys,hc,hd,he⟩ := ih hr (b:=1-q) (Nat.sub_le ..)
    have t := Trace.cons (d:=d) (j:=j) (js:=i::is) (l:=l) (b:=b) (p:=k) (q:=q)
      hk.1 hq.1 pu pv hd
    refine ⟨_,_,_,hc,t,fun f => ?_⟩
    simp only [part,mass_cons,mass_append]
    have eq := he f; simp only [mass_cons] at eq
    rw [show u.length+k+b=u.length+(b+k) by omega,
        show u'.length+q+(1-k)=u'.length+(1-k+q) by omega]
    omega

theorem chain_in {d l b c : Nat} {ts ds ys : L} {Q : Desc}
    (t : Trace d ts l b ds) (h : Q c ys) (nz : ts≠[]) :
    ∃ a z, chainP d l ts Q a z ∧
      ∀ f, mass ((a+b)::z) f = mass ds f + mass ((c+1)::ys) f := by
  induction t with
  | nil => contradiction
  | @cons j js l b p q u v x y ds hp hq pu px tr ih =>
    cases js with
    | nil =>
      have q0 : q=0 := by simp [flag] at hq; exact hq
      subst q
      cases tr
      refine ⟨u.length+p,shape u v (odd d l j) ++
        (x.length+(1-p))::(shape x y (even d []) ++ (c+1)::ys),?_ ,fun f => ?_⟩
      · refine ⟨_,_,_,_,p,⟨u,v,pu,rfl,rfl⟩,?_ ,(by simp [Allows]; exact hp),rfl,rfl⟩
        exact ⟨_,_,_,_,0,⟨x,y,px,rfl,rfl⟩,h,by simp [Allows,wire],by simp,rfl⟩
      · simp only [part,mass_cons,mass_append,mass_nil,Int.add_zero,Nat.add_zero,Nat.sub_zero]
        rw [show u.length+p+b=u.length+(b+p) by omega]
        omega
    | cons i is =>
      obtain ⟨a,z,ha,eq⟩ := ih (by simp)
      refine ⟨u.length+p,shape u v (odd d l j) ++
        (x.length+q+(1-p))::(shape x y (even d (i::is)) ++ (a+(1-q))::z),?_ ,fun f => ?_⟩
      · refine ⟨_,_,_,_,p,⟨u,v,pu,rfl,rfl⟩,?_ ,(by simp [Allows]; exact hp),rfl,rfl⟩
        exact ⟨_,_,_,_,q,⟨x,y,px,rfl,rfl⟩,ha,by simp [Allows,wire]; exact hq,rfl,rfl⟩
      · simp only [part,mass_cons,mass_append]
        rw [show u.length+p+b=u.length+(b+p) by omega,
            show x.length+q+(1-p)=x.length+(1-p+q) by omega]
        have h := eq f
        simp only [flag,mass_cons] at h
        omega

inductive Piece where | item (xs : L) | pad (i : Nat)
def pieceTree (d : Nat) (p : Piece) (r : B) : B :=
  match p with | .item xs => chainTree d 0 xs r | .pad i => .join (star i) r
def pieceP (d : Nat) (p : Piece) (Q : Desc) : Desc :=
  match p with | .item xs => chainP d 0 xs Q | .pad i => Merge .right (fixed i (Z i)) Q
def Piece.ok (d : Nat) : Piece → Prop
  | .item xs => xs ≠ [] ∧ Tags d xs
  | .pad i => i ≤ dimensionCap d

def hubLeaves (d : Nat) (first last : Bool) : Nat :=
  dimensionCap d+2+(if first then 1 else 0)+(if last then 1 else 0)

def assemble (d : Nat) : Bool → List Piece → B
  | b, [] => star (hubLeaves d b true)
  | b, p::ps => .join (star (hubLeaves d b false)) (pieceTree d p (assemble d false ps))
def assembledP (d : Nat) : Bool → List Piece → Desc
  | b, [] => fixed (hubLeaves d b true) (Z (hubLeaves d b true))
  | b, p::ps => Merge .left (fixed (hubLeaves d b false) (Z (hubLeaves d b false)))
      (pieceP d p (assembledP d false ps))

theorem assembled_root {d a : Nat} {x : L} {b : Bool} {ps : List Piece}
    (h : assembledP d b ps a x) :
    a = hubDegree d - (if b then 0 else 1) := by
  cases ps with
  | nil =>
    obtain ⟨rfl,_⟩ := h
    cases b <;> simp [hubLeaves,hubDegree] <;> omega
  | cons p ps =>
    obtain ⟨_,_,_,_,k,⟨rfl,_⟩,_,hk,rfl,_⟩ := h
    rw [hk.2.1 rfl]
    cases b <;> simp [hubLeaves,hubDegree] <;> omega

theorem piece_root {d a : Nat} {x : L} {p : Piece} {Q : Desc}
    (ok : p.ok d) (h : pieceP d p Q a x) : a ≤ dimensionCap d := by
  cases p with
  | item ts =>
    cases ts with
    | nil => exact False.elim (ok.1 rfl)
    | cons j js => exact chain_root (by decide) ok.2 h
  | pad i =>
    obtain ⟨_,_,_,_,k,⟨rfl,_⟩,_,hk,rfl,_⟩ := h
    rw [hk.2.2 rfl,Nat.add_zero]
    exact ok

theorem assembly_safe (d : Nat) (b : Bool) (ps : List Piece)
    (h : ∀ p ∈ ps, Piece.ok d p) : Safe (assemble d b ps) (assembledP d b ps) := by
  induction ps generalizing b with
  | nil => exact safe_good (good_star _)
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have rt := ih false (fun p h' => h p (List.mem_cons_of_mem _ h'))
    have hr (a : Nat) (x : L) (hh : assembledP d false ps a x) : dimensionCap d+2 ≤ a := by
      rw [assembled_root hh]; unfold hubDegree; simp
    have rtp : Safe (pieceTree d p (assemble d false ps)) (pieceP d p (assembledP d false ps)) := by
      cases p with
      | item xs => exact chain_safe rt hr xs hp.2 0 (by decide)
      | pad i =>
        apply prepend .right (good_star i) rt (by simp)
        rintro _ a x c z ⟨ha,_⟩ hh
        have := hr c z hh
        change i ≤ dimensionCap d at hp
        omega
    apply prepend .left (good_star _) rtp
    · rintro _ a x c z ⟨rfl,_⟩ hh
      have := piece_root hp hh
      unfold hubLeaves; omega
    · simp

inductive Profile (d : Nat) : List Piece → L → Prop where
  | nil : Profile d [] []
  | pad {i ps ds} : Profile d ps ds → Profile d (.pad i::ps) (i::ds)
  | item {ts ps ds xs} : Trace d ts 0 0 xs → Profile d ps ds →
      Profile d (.item ts::ps) (xs++ds)

def hubMass (d : Nat) (ps : List Piece) (f : Vec) :=
  ((ps.length+1:Nat):Int)*T (hubDegree d) f

theorem assembly_out {d a : Nat} {b : Bool} {ps : List Piece} {z : L}
    (ok : ∀ p ∈ ps, Piece.ok d p) (h : assembledP d b ps a z) :
    ∃ ds, Profile d ps ds ∧ ∀ f, mass ((a+(if b then 0 else 1))::z) f =
      hubMass d ps f + mass ds f := by
  induction ps generalizing b a z with
  | nil =>
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨[],.nil,fun f => ?_⟩
    have e : hubLeaves d b true+(if b then 0 else 1)=hubDegree d := by
      cases b <;> simp [hubLeaves,hubDegree] <;> omega
    simp [hubMass,e]
  | cons p ps ih =>
    have ha := assembled_root h
    obtain ⟨a,c,x,y,k,⟨rfl,rfl⟩,hc,hk,rfl,rfl⟩ := h
    have e := hk.2.1 rfl
    subst k
    have e' : hubLeaves d b false + 1 + (if b then 0 else 1) = hubDegree d := by
      cases b <;> simp [hubLeaves,hubDegree] <;> omega
    have add (f : Vec) : hubMass d (p::ps) f = T (hubDegree d) f + hubMass d ps f := by
      simp [hubMass,Int.add_mul]; omega
    have ok' := fun p h => ok p (List.mem_cons_of_mem _ h)
    have hp := ok p List.mem_cons_self
    cases p with
    | pad i =>
      obtain ⟨a,c,x,y,k,⟨rfl,rfl⟩,hc,hk,rfl,rfl⟩ := hc
      have e := hk.2.2 rfl
      subst k
      obtain ⟨ds,pf,eq⟩ := ih ok' hc
      refine ⟨_,.pad pf,fun f => ?_⟩
      rw [add]
      have hh := eq f
      simp only [mass_cons,Bool.false_eq_true,if_false] at hh
      simp only [mass_cons,mass_append,mass_zeros,Int.zero_add,Nat.sub_self,Nat.add_zero,
        Nat.sub_zero, e']
      omega
    | item ts =>
      cases ts with
      | nil => exact False.elim (hp.1 rfl)
      | cons j js =>
        obtain ⟨xs,c,z,hc,hx,ex⟩ := chain_out hc (b:=0) (by decide)
        obtain ⟨ds,pf,ed⟩ := ih ok' hc
        refine ⟨_,.item hx pf,fun f => ?_⟩
        have hh := ed f; simp only [Bool.false_eq_true,if_false] at hh
        have ee := ex f
        simp only [mass_cons,Nat.add_zero] at ee
        simp only [mass_cons,mass_append,mass_zeros,Int.zero_add,Nat.sub_self,Nat.add_zero,
          e',add]
        simp only [mass_cons] at hh
        omega

theorem assembly_in {d : Nat} {ps : List Piece} {ds : L} (t : Profile d ps ds)
    (ok : ∀ p ∈ ps, Piece.ok d p) (b : Bool) :
    ∃ a z, assembledP d b ps a z ∧ ∀ f, mass ((a+(if b then 0 else 1))::z) f =
      hubMass d ps f + mass ds f := by
  induction t generalizing b with
  | nil =>
    refine ⟨_,_,⟨rfl,rfl⟩,fun f => ?_⟩
    have e : hubLeaves d b true+(if b then 0 else 1)=hubDegree d := by
      cases b <;> simp [hubLeaves,hubDegree] <;> omega
    simp [hubMass,e]
  | @pad i ps ds tr ih =>
    obtain ⟨a,z,hroot,eq⟩ := ih (fun p h => ok p (List.mem_cons_of_mem _ h)) false
    refine ⟨hubLeaves d b false+1,Z (hubLeaves d b false) ++ i::(Z i ++ (a+1)::z),?_ ,fun f => ?_⟩
    · refine ⟨_,i,_,_,1,⟨rfl,rfl⟩,?_ ,by simp [Allows],rfl,rfl⟩
      exact ⟨_,_,_,_,0,⟨rfl,rfl⟩,hroot,by simp [Allows],by simp,rfl⟩
    · have e : hubLeaves d b false+1+(if b then 0 else 1)=hubDegree d := by
        cases b <;> simp [hubLeaves,hubDegree] <;> omega
      have h := eq f
      simp [hubMass,mass_cons,Int.add_mul] at h
      simp [e,hubMass,Int.add_mul]; omega
  | @item ts ps ds xs hx tr ih =>
    obtain ⟨a,z,hroot,eq⟩ := ih (fun p h => ok p (List.mem_cons_of_mem _ h)) false
    have nz : ts≠[] := (ok _ List.mem_cons_self).1
    obtain ⟨c,w,hc,ec⟩ := chain_in hx hroot nz
    refine ⟨hubLeaves d b false+1,Z (hubLeaves d b false) ++ c::w,?_ ,fun f => ?_⟩
    · exact ⟨_,_,_,_,1,⟨rfl,rfl⟩,hc,by simp [Allows],rfl,rfl⟩
    · have e : hubLeaves d b false+1+(if b then 0 else 1)=hubDegree d := by
        cases b <;> simp [hubLeaves,hubDegree] <;> omega
      have h := eq f
      have g := ec f
      simp [hubMass,mass_cons,Int.add_mul] at h
      simp only [Nat.add_zero,mass_cons] at g
      simp [e,hubMass,Int.add_mul]; omega

end MSVC.Degree
