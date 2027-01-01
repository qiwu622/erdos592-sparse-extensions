import CoordPeak

/-! 固定角色表的确定性判定。保留每一位置的角色并同时最大化所有高度。 -/
namespace Audit592.Coord.Roles

structure Partial (t : List Nat) (xs : List Move) : Prop where
  leg : legal 3 xs = true
  x : Good t 0 1 (tape 0 1 xs)
  y : Good t 0 2 (tape 0 2 xs)
  z : Good t 1 2 (tape 1 2 xs)

theorem Partial.walk (p : Partial t xs) : Walk t (snapshot t xs) xs.length :=
  snapshot_walk _ _ p.leg p.x p.y p.z

theorem front : Partial t ((i,h)::xs) ↔ Partial t xs ∧
    next t (snapshot t xs) i h = some (snapshot t ((i,h)::xs)) := by
  constructor
  · intro p
    obtain ⟨l,g⟩ := legal_front p.leg
    obtain ⟨gx,x⟩ := push_spec _ _ _ _ _ _ p.x
    obtain ⟨gy,y⟩ := push_spec _ _ _ _ _ _ p.y
    obtain ⟨gz,z⟩ := push_spec _ _ _ _ _ _ p.z
    refine ⟨⟨g,gx,gy,gz⟩,?_⟩
    simp only [next,snapshot,l,↓reduceIte,x,y,z]
    rfl
  · rintro ⟨p,e⟩
    obtain ⟨a,b,c,d,-,x,y,z⟩ := next_parts e
    exact ⟨legal_insert p.leg a b c d,push_good p.x x,push_good p.y y,push_good p.z z⟩

theorem extend (p : Partial t xs) (e : next t (snapshot t xs) i h = some s) :
    Partial t ((i,h)::xs) ∧ s = snapshot t ((i,h)::xs) := by
  obtain ⟨a,b,c,d,-,x,y,z⟩ := next_parts e
  have q : Partial t ((i,h)::xs) :=
    ⟨legal_insert p.leg a b c d,push_good p.x x,push_good p.y y,push_good p.z z⟩
  exact ⟨q,Option.some.inj (e.symm.trans (front.mp q).2)⟩

theorem valid_iff (hw : AlphabetOK w) : valid w xs = true ↔
    Partial (pad w) xs ∧ (snapshot (pad w) xs).complete (pad w) = true := by
  constructor
  · intro v
    refine ⟨?_,(valid_walk v).2⟩
    simp only [valid,Bool.and_eq_true] at v
    obtain ⟨⟨⟨⟨-,l⟩,x⟩,y⟩,z⟩ := v
    have get (a b : Nat) (f : fits a b (pad w) (tape a b xs) = true) :=
      (fits_good (pad w) a b 0 (pad w) (tape a b xs) (by simp) (by simp)
        (by simpa [actor] using f)).1
    exact ⟨l,get 0 1 x,get 0 2 y,get 1 2 z⟩
  · rintro ⟨p,d⟩
    simp only [State.complete,snapshot,readC,Bool.and_eq_true,beq_iff_eq] at d
    obtain ⟨⟨⟨⟨⟨lx,ly⟩,lz⟩,dx⟩,dy⟩,dz⟩ := d
    simp only [valid,Bool.and_eq_true,beq_iff_eq]
    exact ⟨⟨⟨⟨⟨hw.1,hw.2⟩,p.leg⟩,full_fits p.x dx (p:=0) lx⟩,
      full_fits p.y dy (p:=0) ly⟩,full_fits p.z dz (p:=0) lz⟩

def compile (t : List Nat) : List Nat → Option (State × List Move)
  | [] => some (start,[])
  | i::is => do
    let (s,xs) ← compile t is
    let h := s.strip.peak t i
    let r ← next t s i h
    return (r,(i,h)::xs)

theorem sound (e : compile t roles = some (s,xs)) :
    Partial t xs ∧ s = snapshot t xs ∧ xs.map Prod.fst = roles := by
  induction roles generalizing s xs with
  | nil =>
    simp only [compile,Option.some.injEq,Prod.mk.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨⟨rfl,trivial,trivial,trivial⟩,rfl,rfl⟩
  | cons i is ih =>
    rw [compile] at e
    cases a : compile t is with
    | none => simp [a] at e
    | some ans =>
      obtain ⟨v,ys⟩ := ans
      obtain ⟨p,rfl,m⟩ := ih a
      cases b : next t (snapshot t ys) i ((snapshot t ys).strip.peak t i) with
      | none => simp [a,b] at e
      | some r =>
        simp [a,b] at e
        obtain ⟨rfl,rfl⟩ := e
        exact ⟨(extend p b).1,(extend p b).2,by simp [m]⟩

inductive Below : List Move → List Move → Prop where
  | nil : Below [] []
  | cons {i h k xs ys} : h ≤ k → Below xs ys → Below ((i,h)::xs) ((i,k)::ys)

theorem Below.roles (d : Below xs ys) : xs.map Prod.fst = ys.map Prod.fst := by
  induction d with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Below.cost_eq (d : Below xs ys) (w : List Nat) : cost w xs = cost w ys := by
  have e := congrArg List.length d.roles
  simp only [List.length_map] at e
  rw [cost,cost,e]

theorem samePeak (d : Dominates s v) : s.peak t i = v.peak t i := by
  simp only [Triple.peak,limit,d.x.1,d.y.1,d.z.1]

theorem maximal (p : Partial t xs) :
    ∃ s ys, compile t (xs.map Prod.fst) = some (s,ys) ∧ Below xs ys ∧
      Dominates (snapshot t xs).strip s.strip := by
  induction xs with
  | nil => exact ⟨start,[],rfl,.nil,⟨rfl,id⟩,⟨rfl,id⟩,⟨rfl,id⟩⟩
  | cons x xs ih =>
    obtain ⟨i,h⟩ := x
    obtain ⟨q,e⟩ := front.mp p
    obtain ⟨s,ys,f,b,d⟩ := ih q
    obtain ⟨u,rfl,-⟩ := sound f
    have a := edge_of_next q.walk e
    obtain ⟨r,j,k⟩ := a.up d
    have lo := a.maximal
    rw [samePeak d] at lo
    refine ⟨⟨r.x,r.y,r.z,i⟩,(i,_)::ys,?_,.cons lo b,k⟩
    simp [compile,f,j.lift u.walk]

def solve (w roles : List Nat) : Option (List Move) := do
  let (s,xs) ← compile (pad w) roles
  if s.complete (pad w) then some xs else none

theorem solve_spec (hw : AlphabetOK w) (e : solve w roles = some ys) :
    valid w ys = true ∧ ys.map Prod.fst = roles ∧
    ∀ xs, valid w xs = true → xs.map Prod.fst = roles → Below xs ys := by
  unfold solve at e
  cases a : compile (pad w) roles with
  | none => simp [a] at e
  | some ans =>
    obtain ⟨s,zs⟩ := ans
    simp [a] at e
    obtain ⟨c,rfl⟩ := e
    obtain ⟨p,rfl,r⟩ := sound a
    refine ⟨(valid_iff hw).mpr ⟨p,c⟩,r,?_⟩
    intro xs v m
    obtain ⟨u,us,f,b,-⟩ := maximal ((valid_iff hw).mp v).1
    rw [m,a] at f
    cases f
    exact b

theorem normal (hw : AlphabetOK w) (v : valid w xs = true) :
    ∃ ys, solve w (xs.map Prod.fst) = some ys ∧ Below xs ys ∧
      cost w xs = cost w ys ∧ solve w (ys.map Prod.fst) = some ys := by
  obtain ⟨p,c⟩ := (valid_iff hw).mp v
  obtain ⟨s,ys,f,b,d⟩ := maximal p
  have done : s.complete (pad w) = true := d.finished (t:=pad w) c
  have h : solve w (xs.map Prod.fst) = some ys := by simp [solve,f,done]
  exact ⟨ys,h,b,b.cost_eq w,by rw [← b.roles,h]⟩

theorem exact_roles (hw : AlphabetOK w) :
    (solve w roles).isSome = true ↔ ∃ xs, valid w xs = true ∧ xs.map Prod.fst = roles := by
  constructor
  · intro e
    cases f : solve w roles with
    | none => simp [f] at e
    | some ys => exact ⟨ys,(solve_spec hw f).1,(solve_spec hw f).2.1⟩
  · rintro ⟨xs,v,rfl⟩
    obtain ⟨ys,h,-⟩ := normal hw v
    rw [h]; rfl

#print axioms solve_spec
#print axioms normal
#print axioms exact_roles
end Audit592.Coord.Roles
