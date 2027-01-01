import CoordOuterCover
import CoordOuter31

/-! 尖锐性。上界与下界分别经任意词的拼接与固定词的位平面验证。 -/
namespace Audit592.Coord.Corner.Outer
open Threshold EvenOne Outer31

def lowEven : List Nat → Bool
  | [] => true
  | [_] => true
  | _::y::r => decide (y≤2) && lowEven r

theorem low_iff (w : List Nat) : lowEven w=true ↔ EvenTwo w := by
  induction w using lowEven.induct with
  | case1 =>
    simp only [lowEven,true_iff]
    intro a x b e _
    simp at e
  | case2 i =>
    simp only [lowEven,true_iff]
    intro a x b e n
    have f := congrArg List.length e
    simp only [List.length_append,List.length_cons,List.length_nil] at f
    omega
  | case3 i y w ih =>
    rw [lowEven,Bool.and_eq_true,decide_eq_true_eq,ih]
    constructor
    · rintro ⟨h,k⟩ a x b e n
      cases a with
      | nil => contradiction
      | cons u a =>
        cases a with
        | nil =>
          have f := (List.cons.inj (List.cons.inj e).2).1
          exact f ▸ h
        | cons z a =>
          have f := (List.cons.inj (List.cons.inj e).2).2
          exact k _ _ _ f (by simp at n; omega)
    intro k
    exact ⟨k [i] y w rfl rfl,fun a x b e n => k (i::y::a) x b (by rw [e]; rfl)
      (by simp; omega)⟩

theorem testWord : WordOK word ∧ EvenTwo word := by
  refine ⟨?_,(low_iff _).mp (by decide)⟩
  simp [WordOK,word]

theorem sharp : Minimum word 8 := by
  obtain ⟨s,h,d⟩ := upper testWord.1 testWord.2
  exact ⟨⟨s,h,Nat.le_antisymm d (bound h)⟩,fun _ h => bound h⟩

theorem optimum (D : Nat) :
    (∀ w, WordOK w → EvenTwo w → Solo w D) ↔ 8≤D := by
  constructor
  · intro k
    obtain ⟨s,h,d⟩ := k word testWord.1 testWord.2
    exact Nat.le_trans (bound h) d
  exact fun h _ hw k => relax (upper hw k) h

theorem joint_optimum (D : Nat) :
    (∀ w, WordOK w → EvenTwo w → Together w D) ↔ 8≤D := by
  rw [← optimum]
  exact ⟨fun h w hw k => (together_iff hw D).mp (h w hw k),
    fun h w hw k => (together_iff hw D).mpr (h w hw k)⟩

end Audit592.Coord.Corner.Outer
#print axioms Audit592.Coord.Corner.Outer.sharp
#print axioms Audit592.Coord.Corner.Outer.optimum
#print axioms Audit592.Coord.Corner.Outer.joint_optimum
