import CoordGapScan

/-! 完整的代价三判定器。实际计算只作有限状态扫描，
最高奇位不等于 3 的情形由首次达到最大值的构造直接覆盖。 -/
namespace Audit592.Coord.Corner.Pass
open Threshold
variable {w u t : List Nat} {a b : Nat}

def sees : Bool → List Nat → Bool
  | _, [] => false
  | odd, x::s => (odd && x == 3) || sees (!odd) s

theorem sees_iff (odd : Bool) (s : List Nat) : sees odd s = true ↔
    ∃ p r, p.length%2 = (if odd then 0 else 1) ∧ s=p++3::r := by
  induction s generalizing odd with
  | nil => simp [sees]
  | cons x s ih =>
    rw [sees,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨p,r,h,rfl⟩)
      · exact ⟨[],s,rfl,rfl⟩
      exact ⟨x::p,r,by cases odd <;> simp at h ⊢ <;> omega,rfl⟩
    rintro ⟨p,r,h,e⟩
    cases p with
    | nil =>
      simp at e
      exact .inl ⟨by cases odd <;> simp_all,e.1⟩
    | cons y p =>
      exact .inr ⟨p,r,by cases odd <;> simp at h ⊢ <;> omega,(List.cons.inj e).2⟩

theorem sees_top (w : List Nat) : sees true w = true ↔ OddAt w 3 := sees_iff true w

def hard (w : List Nat) : Bool :=
  let a := w.head?.getD 0
  let b := w.getLast?.getD 0
  sees true w && (scan a b true true w).isSome && (scan b a true true w.reverse).isSome

theorem endpoints_of (hw : WordOK w) : ∃ a t u b, w=a::t ∧ w=u++[b] := by
  obtain ⟨p,k⟩ := pack w hw.1
  obtain ⟨l,b,_,last⟩ := split_last k
  cases w with
  | nil => exact nomatch hw.1
  | cons a t => exact ⟨a,t,_,b,rfl,last⟩

theorem survives (hw : WordOK w) (f : w=a::t) (l : w=u++[b]) (o : OddAt w 3) :
    (scan a b true true w).isSome = true ↔ ¬ Gap w := by
  constructor
  · intro s d
    rw [top_hit hw f l o d] at s
    contradiction
  intro n
  obtain ⟨x,e⟩ := scan_some hw f l n
  rw [e]; rfl

theorem hard_iff (hw : WordOK w) :
    hard w = true ↔ ¬ Gap w ∧ ¬ Gap w.reverse := by
  obtain ⟨a,t,u,b,f,l⟩ := endpoints_of hw
  have head : w.head? = some a := by rw [f]; rfl
  have last : w.getLast? = some b := by rw [l]; simp
  simp only [hard,head,last,Option.getD_some,Bool.and_eq_true,sees_top]
  by_cases o : OddAt w 3
  · have hw' : WordOK w.reverse := by simpa [WordOK] using hw
    rw [survives hw f l o,survives hw' (a:=b) (b:=a) (u:=t.reverse) (t:=u.reverse)
        (by rw [l]; simp) (by rw [f]; simp) (o.rev hw)]
    simp [o]
  simp [o,small_peak hw o]

theorem reject_iff (hw : WordOK w) : hard w = true ↔ ¬Solo w 3 := by
  rw [hard_iff hw,exact_three hw,not_or]

theorem decision (hw : WordOK w) : hard w = true ↔ ∀ s, valid w s = true → 4 ≤ cost w s :=
  (hard_iff hw).trans (four_or_more hw).symm

theorem hard_rev (hw : WordOK w) (h : hard w = true) : hard w.reverse = true := by
  rw [hard_iff (by simpa [WordOK] using hw),List.reverse_reverse,and_comm]
  exact (hard_iff hw).mp h

theorem hard_ends (hw : WordOK w) (h : hard w = true) (f : w=a::t) (l : w=u++[b]) :
    (a=1 ∨ a=2) ∧ (b=1 ∨ b=2) ∧ OddAt w 3 := by
  obtain ⟨m,n⟩ := (hard_iff hw).mp h
  have o : OddAt w 3 := Classical.byContradiction fun g => m (small_peak hw g)
  have rev : WordOK w.reverse := by simpa [WordOK] using hw
  have x := strict_first hw m (h:=3) (fun _ i => (i.range hw).2) f
  have g : w.reverse=b::u.reverse := by rw [l]; simp
  have y := strict_first rev n (h:=3) (fun _ i => (i.range rev).2) g
  have := hw.2 a (by rw [f]; simp)
  have := hw.2 b (by rw [l]; simp)
  exact ⟨by omega,by omega,o⟩

end Audit592.Coord.Corner.Pass
#print axioms Audit592.Coord.Corner.Pass.decision
#print axioms Audit592.Coord.Corner.Pass.hard_ends
