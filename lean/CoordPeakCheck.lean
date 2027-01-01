import CoordPeakBudget

/-! 只信任游标定义和内核计算。每个角色只引用一个覆盖行，允许提高达标位。 -/
namespace Audit592.Coord.PeakTable

structure Row where
  state : Triple
  gap : Nat
  refs : Nat

def key (e : Row) (i : Nat) := (e.refs >>> (20*i)) % 1048576

def stronger (s v : Cursor) : Bool := s.k == v.k && (!s.met || v.met)

def cover (rows : Array Row) (j : Nat) (r : Triple) (d : Nat) : Bool :=
  match rows[j]? with
  | none => false
  | some e => e.gap ≤ d && stronger r.x e.state.x && stronger r.y e.state.y &&
    stronger r.z e.state.z

def action (t : List Nat) (cap : Nat) (rows : Array Row) (e : Row) (i : Nat) : Bool :=
  let s := e.state
  let h := s.peak t i
  match push t 0 1 i h s.x, push t 0 2 i h s.y, push t 1 2 i h s.z with
  | some x, some y, some z =>
    let r : Triple := ⟨x,y,z⟩
    let d := e.gap + toll s r
    h == 0 || r.level ≤ s.level || cap < d || cover rows (key e i) r d
  | _,_,_ => true

def checkRow (t : List Nat) (cap : Nat) (rows : Array Row) (e : Row) : Bool :=
  !e.state.done t && [0,1,2].all (action t cap rows e)

def initial (rows : Array Row) : Bool :=
  match rows[0]? with
  | none => false
  | some e => decide (e.state = start.strip) && e.gap == 0

def closed (t : List Nat) (cap : Nat) (rows : Array Row) : Bool :=
  initial rows && rows.toList.all (checkRow t cap rows)

def Occurs (rows : Array Row) (s : Triple) (d : Nat) : Prop :=
  ∃ e ∈ rows.toList, e.state = s ∧ e.gap = d

theorem stronger_sound (h : stronger s v = true) : Strong s v := by
  simp only [stronger,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true] at h
  exact ⟨h.1,fun m => h.2.resolve_left (by simp [m])⟩

theorem cover_sound {rows : Array Row} {j d : Nat} {r : Triple} (h : cover rows j r d = true) :
    ∃ v k, Occurs rows v k ∧ Dominates r v ∧ k ≤ d := by
  unfold cover at h
  split at h
  · contradiction
  · rename_i e he
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have m : e ∈ rows.toList := List.mem_of_getElem? (by simpa using he : rows.toList[j]? = some e)
    exact ⟨_,_,⟨_,m,rfl,rfl⟩,⟨stronger_sound h.1.1.2,stronger_sound h.1.2,stronger_sound h.2⟩,
      h.1.1.1⟩

theorem sound {rows : Array Row} {cap : Nat} {t : List Nat} (cl : closed t cap rows = true) :
    Barrier t cap (Occurs rows) := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,checkRow] at cl
  constructor
  · have a := cl.1
    unfold initial at a
    split at a
    · contradiction
    · rename_i e he
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at a
      exact ⟨e,List.mem_of_getElem? (by simpa using he : rows.toList[0]? = some e),a⟩
  · rintro _ _ ⟨e,m,rfl,rfl⟩
    intro bad
    have h := (cl.2 e m).1
    simp [bad] at h
  · rintro _ _ r i ⟨e,m,rfl,rfl⟩ f bd
    have role := f.role
    have test := (cl.2 e m).2 i (by simp; omega)
    have nz := Nat.ne_of_gt f.low
    have inc := Nat.not_le_of_gt f.grows
    have good := Nat.not_lt_of_ge bd
    simp only [action,f.x,f.y,f.z,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at test
    exact cover_sound (test.resolve_left (fun a =>
      a.elim (fun b => b.elim nz inc) good))

theorem lower {rows : Array Row} {D : Nat} {w : List Nat}
    (cl : closed (pad w) (D+3) rows = true) {xs} (v : valid w xs = true) :
    D < cost w xs := by
  have hw : AlphabetOK w := by
    have g := v
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at g
    exact g.1.1.1.1
  exact (barrier_cost hw D).mp ⟨_,sound cl⟩ xs v

#print axioms sound
#print axioms lower
end Audit592.Coord.PeakTable
