import CodeContact

/-! 时间扫描。每次处理最早的游程末尾，只推进在该时刻结束的投影。 -/
namespace Audit592.Codes
open Edge Actor

variable {d : Events} {t : Template}

theorem Events.At.index {e : Edge} {i j x y : Nat}
    (a : d.At e i x) (b : d.At e j y) (xy : x ≤ y) : i ≤ j := by
  apply Classical.byContradiction
  intro h
  exact (Nat.not_lt_of_ge (Nat.le_trans xy b.1)) (a.2 j (by omega))

theorem Events.At.unique {e : Edge} {i j x : Nat}
    (a : d.At e i x) (b : d.At e j x) : i = j :=
  Nat.le_antisymm (a.index b (Nat.le_refl _)) (b.index a (Nat.le_refl _))

theorem Events.At.extend {e : Edge} {i x y : Nat}
    (a : d.At e i x) (xy : x ≤ y) (h : y ≤ d.finish e i) : d.At e i y :=
  ⟨h,fun j l => Nat.lt_of_lt_of_le (a.2 j l) xy⟩

theorem Tracks.end_le (h : Tracks t d) {e : Edge} {i j : Nat} (hi : i ≤ j)
    (hj : j ≤ 2*t.size) : d.finish e i ≤ d.finish e j := by
  rcases Nat.eq_or_lt_of_le hi with rfl|lt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (h.rising _ _ _ lt hj)

theorem Tracks.cut (h : Tracks t d) {e : Edge} {i : Nat} (hi : i ≤ 2*t.size) :
    d.At e i (d.finish e i) := ⟨Nat.le_refl _,fun _ lt => h.rising _ _ _ lt hi⟩

theorem Template.le_last_of_odd (pos : 0 < t.size) {j : Nat} (hi : j ≤ 2*t.size)
    (odd : j % 2 ≠ 0) : j ≤ t.last := by
  have eq := Template.tail pos
  omega

/-- C 的两条末尾哨兵同刻结束，B 的末尾哨兵严格更晚。 -/
theorem Tracks.last_times (h : Tracks t d) :
    d.finish AC t.last = d.finish BC t.last ∧ d.finish AC t.last < d.finish AB t.last := by
  have tail := Template.tail h.positive
  have odd := Template.odd h.positive
  have n : t.last ≤ 2*t.size := by omega
  obtain ⟨j,hj,aj,atj⟩ := h.endpoint AC t.last n
  obtain ⟨k,hk,ak,atk⟩ := h.endpoint BC t.last n
  obtain ⟨l,hl,al,atl⟩ := h.endpoint BC (t.last+1) (by omega)
  have ev : (t.last+1) % 2 = 0 := by omega
  simp [Edge.other,Edge.actor,Edge.right,Edge.left,odd,ev] at aj ak al atj atk atl
  have oj : j % 2 ≠ 0 := by intro z; simp [z] at aj
  have ok : k % 2 ≠ 0 := by intro z; simp [z] at ak
  have ol : l % 2 ≠ 0 := by intro z; simp [z] at al
  have a := Nat.le_trans atj.1 (h.end_le (Template.le_last_of_odd h.positive hj oj) n)
  have b := Nat.le_trans atk.1 (h.end_le (Template.le_last_of_odd h.positive hk ok) n)
  have c := Nat.le_trans atl.1 (h.end_le (Template.le_last_of_odd h.positive hl ol) n)
  have lt := h.rising BC t.last (t.last+1) (by omega) (by omega)
  exact ⟨Nat.le_antisymm a b, Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt a lt) c⟩

structure Cursor where
  ab : Nat
  ac : Nat
  bc : Nat
  deriving Repr, DecidableEq

def Cursor.idx (p : Cursor) : Edge → Nat | AB => p.ab | AC => p.ac | BC => p.bc

def Cursor.start : Cursor := ⟨0,0,0⟩
def Cursor.sum (p : Cursor) := p.ab+p.ac+p.bc
def Cursor.done (t : Template) (p : Cursor) := p.ac = t.last ∧ p.bc = t.last

def Cursor.actor (p : Cursor) (e : Edge) := e.actor (p.idx e)
def Cursor.other (p : Cursor) (e : Edge) := e.other (p.idx e)
def Cursor.touch (p : Cursor) (e : Edge) := p.actor (p.other e) = p.actor e

theorem Cursor.back {p : Cursor} {e : Edge} (a : p.touch e) : p.other (p.other e) = e :=
  Edge.back a

theorem Cursor.touch_other {p : Cursor} {e : Edge} (a : p.touch e) : p.touch (p.other e) := by
  unfold touch
  rw [p.back a]
  exact a.symm

/-- 三条投影中至多有一对读头指向同一个角色。 -/
theorem Cursor.touch_pair {p : Cursor} {e f : Edge} (a : p.touch e) (b : p.touch f) :
    f = e ∨ f = p.other e := by
  cases e <;> cases f <;>
    by_cases i : p.ab % 2 = 0 <;> by_cases j : p.ac % 2 = 0 <;>
    by_cases k : p.bc % 2 = 0 <;>
    simp [touch,other,actor,idx,Edge.other,Edge.actor,Edge.left,Edge.right,i,j,k] at a b ⊢

inductive Advance where
  | one (e : Edge)
  | both (e : Edge)
  deriving Repr, DecidableEq

def Advance.edge : Advance → Edge | .one e | .both e => e

def Advance.moves (p : Cursor) (a : Advance) (e : Edge) : Bool :=
  match a with
  | .one f => decide (e = f)
  | .both f => decide (e = f ∨ e = p.other f)

theorem Advance.moves_edge (p : Cursor) (a : Advance) : a.moves p a.edge = true := by
  cases a <;> simp [moves,edge]

theorem Advance.touch {p : Cursor} {a : Advance} (ha : p.touch a.edge) {e : Edge}
    (m : a.moves p e = true) : p.touch e := by
  cases a with
  | one f =>
    have eq := of_decide_eq_true m
    exact eq.symm ▸ ha
  | both f =>
    rcases of_decide_eq_true m with eq | eq
    · exact eq.symm ▸ ha
    · subst e; exact p.touch_other ha

def Cursor.advance (p : Cursor) (a : Advance) : Cursor :=
  ⟨p.ab+(a.moves p AB).toNat, p.ac+(a.moves p AC).toNat, p.bc+(a.moves p BC).toNat⟩

theorem Cursor.advance_idx (p : Cursor) (a : Advance) (e : Edge) :
    (p.advance a).idx e = p.idx e + (a.moves p e).toNat := by cases e <;> rfl

theorem Cursor.sum_lt (p : Cursor) (a : Advance) : p.sum < (p.advance a).sum := by
  have s := a.moves_edge p
  cases k : a.edge <;> rw [k] at s <;> simp only [sum,advance,s,Bool.toNat_true] <;> omega

structure Frame (t : Template) (d : Events) (p : Cursor) (z : Nat) : Prop where
  indices : ∀ e, p.idx e ≤ t.last
  atTime : ∀ e, d.At e (p.idx e) z

theorem Frame.start : Frame t d Cursor.start 0 :=
  ⟨fun e => by cases e <;> exact Nat.zero_le _,fun e => by
    have z : Cursor.start.idx e = 0 := by cases e <;> rfl
    simp [z,Events.At]⟩

def Events.first (d : Events) (p : Cursor) :=
  min (d.finish AB p.ab) (min (d.finish AC p.ac) (d.finish BC p.bc))

theorem Events.first_le (p : Cursor) (e : Edge) : d.first p ≤ d.finish e (p.idx e) := by
  cases e <;> simp only [first,Cursor.idx] <;> omega

theorem Events.first_min (p : Cursor) : ∃ e, d.finish e (p.idx e) = d.first p := by
  unfold first
  rcases Nat.le_total (d.finish AC p.ac) (d.finish BC p.bc) with h|h
  · rw [Nat.min_eq_left h]
    rcases Nat.le_total (d.finish AB p.ab) (d.finish AC p.ac) with k|k
    · exact ⟨AB,(Nat.min_eq_left k).symm⟩
    · exact ⟨AC,(Nat.min_eq_right k).symm⟩
  · rw [Nat.min_eq_right h]
    rcases Nat.le_total (d.finish AB p.ab) (d.finish BC p.bc) with k|k
    · exact ⟨AB,(Nat.min_eq_left k).symm⟩
    · exact ⟨BC,(Nat.min_eq_right k).symm⟩

theorem Frame.before_last {p : Cursor} {z : Nat} (f : Frame t d p z) (h : Tracks t d)
    (notDone : ¬ p.done t) : ∀ e, d.first p < d.finish e t.last := by
  have lasts := h.last_times
  have least : d.first p < d.finish AC t.last := by
    have n : t.last ≤ 2*t.size := by have := t.tail h.positive; omega
    by_cases b : p.ac = t.last
    · have c : p.bc < t.last := by
        have := f.indices BC
        have ne : p.bc ≠ t.last := fun eq => notDone ⟨b,eq⟩
        change p.bc ≤ t.last at this
        omega
      rw [lasts.1]
      exact Nat.lt_of_le_of_lt (d.first_le p BC) (h.rising BC p.bc t.last c n)
    · have c : p.ac < t.last := by have := f.indices AC; change p.ac ≤ t.last at this; omega
      exact Nat.lt_of_le_of_lt (d.first_le p AC) (h.rising AC p.ac t.last c n)
  intro e; cases e
  · exact Nat.lt_trans least lasts.2
  · exact least
  · rwa [← lasts.1]

structure Tick (t : Template) (d : Events) (p : Cursor) (z : Nat) (a : Advance) : Prop where
  contact : p.touch a.edge
  moves : ∀ e, a.moves p e = true ↔ d.finish e (p.idx e) = d.first p
  bound : ∀ e, a.moves p e = true → p.idx e < t.last
  time : z ≤ d.first p
  after : Frame t d (p.advance a) (d.first p+1)

theorem Frame.tick {p : Cursor} {z : Nat} (f : Frame t d p z) (h : Tracks t d)
    (notDone : ¬ p.done t) : ∃ a, Tick t d p z a := by
  obtain ⟨e,he⟩ := d.first_min p
  have hz : z ≤ d.first p := he ▸ (f.atTime e).1
  have active (g : Edge) : d.At g (p.idx g) (d.first p) :=
    (f.atTime g).extend hz (d.first_le p g)
  have fit (g : Edge) (hg : d.finish g (p.idx g) = d.first p) : p.touch g := by
    have n : p.idx g ≤ 2*t.size := by have := f.indices g; have := t.tail h.positive; omega
    obtain ⟨i,_,act,x⟩ := h.endpoint g (p.idx g) n
    rw [hg] at x
    have eq := x.unique (active (p.other g))
    subst i
    exact act
  have conn := fit e he
  let a := if d.finish (p.other e) (p.idx (p.other e)) = d.first p then Advance.both e else Advance.one e
  have ae : a.edge = e := by unfold a; split <;> rfl
  have moves (g : Edge) : a.moves p g = true ↔ d.finish g (p.idx g) = d.first p := by
    unfold a
    split <;> rename_i s
    · simp only [Advance.moves,decide_eq_true_eq]
      exact ⟨fun q => q.elim (· ▸ he) (· ▸ s),fun hg => p.touch_pair conn (fit g hg)⟩
    · simp only [Advance.moves,decide_eq_true_eq]
      exact ⟨fun eq => eq ▸ he,fun hg => (p.touch_pair conn (fit g hg)).resolve_right fun eq => s (eq ▸ hg)⟩
  have before := f.before_last h notDone
  have bound (g : Edge) (hg : a.moves p g = true) : p.idx g < t.last := by
    have eq := (moves g).mp hg
    have lt := before g
    have le := f.indices g
    apply Classical.byContradiction
    intro no
    have same : p.idx g = t.last := by omega
    rw [same] at eq
    omega
  refine ⟨a,ae ▸ conn,moves,bound,hz,⟨?_,?_⟩⟩
  · intro g
    rw [Cursor.advance_idx]
    cases k : a.moves p g
    · simp only [Bool.toNat_false,Nat.add_zero]; exact f.indices g
    · simp only [Bool.toNat_true]; exact bound g k
  · intro g
    rw [Cursor.advance_idx]
    have gt := d.first_le p g
    have old := active g
    cases k : a.moves p g
    · simp only [Bool.toNat_false,Nat.add_zero]
      have ne : d.finish g (p.idx g) ≠ d.first p := fun e => by
        have := (moves g).mpr e; simp [k] at this
      exact old.extend (by omega) (by omega)
    · simp only [Bool.toNat_true]
      have eq := (moves g).mp k
      have lt := bound g k
      have n : p.idx g+1 ≤ 2*t.size := by have := t.tail h.positive; omega
      have rise := h.rising g (p.idx g) (p.idx g+1) (by omega) n
      refine ⟨by omega,?_⟩
      intro j hj
      by_cases e : j = p.idx g
      · rw [e,eq]; omega
      · have := old.2 j (by omega); omega

end Audit592.Codes
#print axioms Audit592.Codes.Tracks.last_times
#print axioms Audit592.Codes.Frame.tick
