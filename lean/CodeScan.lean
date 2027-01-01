import CodeHistory

/-! 推进三读头。一个真实三角形在任意非终止状态下都能继续，且位置和严格增大。 -/
namespace Audit592.Codes
open Edge

structure State where
  pos : Cursor
  slots : Slots
  hist : List Record
  deriving Repr, DecidableEq

def State.start : State := ⟨Cursor.start,⟨none,none,none⟩,[]⟩

structure State.Sound (t : Template) (d : Events) (z : Nat) (s : State) : Prop where
  frame : Frame t d s.pos z
  pending : s.slots.Sound d s.pos z
  history : SoundHistory d s.hist

def State.step (t : Template) (cs : List Comparison) (s : State) (a : Advance) : Option State :=
  let p := s.pos
  let u := s.slots.update t cs p a
  if p.actor (p.other a.edge) = p.actor a.edge && u.canClose t p a then
    let fresh := u.fresh p a
    let rs := fresh ++ s.hist
    if compatible fresh rs then
      let q := p.advance a
      some ⟨q,u.reset p a,rs.filter (Record.live q)⟩
    else none
  else none

def advances : List Advance := [.one AB,.one AC,.one BC,.both AB,.both AC,.both BC]

theorem in_advances (a : Advance) : a ∈ advances := by
  cases a with
  | one e => cases e <;> decide
  | both e => cases e <;> decide

def State.children (t : Template) (cs : List Comparison) (s : State) : List State :=
  advances.filterMap (s.step t cs)

def State.final (t : Template) (s : State) : Bool := s.pos.ac == t.last && s.pos.bc == t.last

variable {s r : State} {z : Nat} {t : Template} {cs : List Comparison} {d : Events}

theorem State.final_iff : s.final t = true ↔ s.pos.done t := by
  simp only [State.final,Cursor.done,Bool.and_eq_true,beq_iff_eq]

theorem State.initial : State.start.Sound t d 0 := by
  exact ⟨Frame.start,fun _ => .inl (Nat.zero_le _),by simp [SoundHistory,start]⟩

theorem State.Sound.step (b : s.Sound t d z) (h : Tracks t d) (pr : PrioritiesOn d cs)
    {a : Advance} (k : Tick t d s.pos z a) :
    ∃ r, s.step t cs a = some r ∧ r.Sound t d (d.first s.pos+1) ∧ s.pos.sum < r.pos.sum := by
  have up := b.pending.update k h b.frame pr
  have fr := up.fresh k h
  have hist := fr.append b.history
  have touch : s.pos.actor (s.pos.other a.edge) = s.pos.actor a.edge := k.contact
  simp only [State.step,touch,decide_true,up.canClose k h,Bool.and_true,
    fr.compatible hist,↓reduceIte,Option.some.injEq,exists_eq_left']
  exact ⟨⟨k.after,up.reset k h,hist.filter _⟩,s.pos.sum_lt a⟩

theorem State.Sound.child (b : s.Sound t d z) (h : Tracks t d) (pr : PrioritiesOn d cs)
    (go : s.final t = false) :
    ∃ r ∈ s.children t cs, r.Sound t d (d.first s.pos+1) ∧ s.pos.sum < r.pos.sum := by
  obtain ⟨a,k⟩ := b.frame.tick h (by rw [← State.final_iff,go]; decide)
  obtain ⟨r,eq,b',lt⟩ := b.step h pr k
  exact ⟨r,List.mem_filterMap.mpr ⟨a,in_advances a,eq⟩,b',lt⟩

def Closed (t : Template) (cs : List Comparison) (C : State → Prop) :=
  ∀ s, C s → s.final t = false ∧ ∀ r ∈ s.children t cs, C r

theorem Closed.impossible {C : State → Prop} (cert : Closed t cs C) (start : C State.start)
    (h : Tracks t d) (pr : PrioritiesOn d cs) : False := by
  have grow (n : Nat) : ∃ s z, C s ∧ s.Sound t d z ∧ n ≤ s.pos.sum := by
    induction n with
    | zero => exact ⟨_,_,start,State.initial,Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨s,z,mem,sound,b⟩ := ih
      obtain ⟨go,next⟩ := cert _ mem
      obtain ⟨r,m,ok,lt⟩ := sound.child h pr go
      exact ⟨_,_,next _ m,ok,Nat.lt_of_le_of_lt b lt⟩
  obtain ⟨s,z,_,sound,b⟩ := grow (3*t.last+1)
  have x := sound.frame.indices AB
  have y := sound.frame.indices AC
  have w := sound.frame.indices BC
  simp only [Cursor.sum,Cursor.idx] at x y w b
  omega

/-- 逆序构造证明时用这个局部归纳原理，不必相信外部给出的层编号。 -/
def Dead (t : Template) (cs : List Comparison) (s : State) :=
  ∀ d z, Tracks t d → PrioritiesOn d cs → s.Sound t d z → False

theorem Dead.of_children (go : s.final t = false) (next : ∀ r ∈ s.children t cs, Dead t cs r) :
    Dead t cs s := by
  intro d z h pr b
  obtain ⟨r,m,ok,_⟩ := b.child h pr go
  exact next _ m d _ h pr ok

theorem Dead.exclude (start : Dead t cs State.start) (h : Tracks t d) (pr : PrioritiesOn d cs) :
    False := start d 0 h pr State.initial

end Audit592.Codes
#print axioms Audit592.Codes.State.Sound.child
#print axioms Audit592.Codes.Closed.impossible
#print axioms Audit592.Codes.Dead.of_children
