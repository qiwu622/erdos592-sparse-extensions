import Std

/-!
给每个任务一个互异的自然数时刻。每次选择只需避开已经处理的有限多个点，
各个未处理任务的禁区上界能够不同。该证明不使用任何超滤或无限 Ramsey 定理。
-/
namespace RowSelection
universe u
variable {X : Type u}

def Thin (E : X → Nat → X → Nat → Prop) :=
  ∀ x n y, ∃ b, ∀ m > b, ¬ E x n y m ∧ ¬ E y m x n

/-- 即使允许集合依赖于任务，也能同时满足每个无界的选择要求。 -/
theorem select (t : X → Nat) (inj : ∀ x y, t x = t y → x = y)
    (A : X → Nat → Prop) (many : ∀ x b, ∃ m > b, A x m)
    (E : X → Nat → X → Nat → Prop) (thin : Thin E) :
    ∃ g : X → Nat, (∀ x, A x (g x)) ∧
      (∀ x y, t x < t y → g x < g y) ∧
      ∀ x y, x ≠ y → ¬ E x (g x) y (g y) := by
  classical
  let cap x n y := Classical.choose (thin x n y)
  let pick x b := Classical.choose (many x b)
  have rule x b : b < pick x b ∧ A x (pick x b) := Classical.choose_spec (many x b)
  let step (n : Nat) (s : X → Nat) (y : X) := if h : ∃ x, t x = n then
      let x := Classical.choose h
      let v := pick x (s x)
      s y + v + cap x v y
    else s y
  let state : Nat → X → Nat := Nat.rec (fun _ => 0) step
  have monoStep (n) (y) : state n y ≤ state (n+1) y := by
    change state n y ≤ step n (state n) y
    unfold step
    split
    · dsimp; omega
    exact Nat.le_refl _
  have mono (n k : Nat) (le : n ≤ k) (y) : state n y ≤ state k y := by
    induction k with
    | zero => have : n = 0 := by omega
              subst n; exact Nat.le_refl _
    | succ k ih =>
      by_cases eq : n = k+1
      · subst n; exact Nat.le_refl _
      exact Nat.le_trans (ih (by omega)) (monoStep k y)
  let g x := pick x (state (t x) x)
  have update (x y) : state (t x + 1) y =
      state (t x) y + g x + cap x (g x) y := by
    change step (t x) (state (t x)) y = _
    have h : ∃ z, t z = t x := ⟨x,rfl⟩
    have eq := inj _ x (Classical.choose_spec h)
    simp only [step,dite_eq_left h,eq,g]
  have clean (x y) (lt : t x < t y) : g x < g y ∧
      ¬ E x (g x) y (g y) ∧ ¬ E y (g y) x (g x) := by
    have b := mono (t x+1) (t y) lt y
    rw [update] at b
    have p : state (t y) y < g y := (rule y _).1
    have le : cap x (g x) y < g y := by omega
    exact ⟨by omega,Classical.choose_spec (thin x (g x) y) _ le⟩
  refine ⟨g,fun x => (rule x _).2,fun x y lt => (clean x y lt).1,?_⟩
  intro x y ne
  rcases Nat.lt_trichotomy (t x) (t y) with lt|eq|lt
  · exact (clean x y lt).2.1
  · exact (ne (inj x y eq)).elim
  exact (clean y x lt).2.2

/-- 任意给定的下界和禁区可以同时满足。 -/
theorem above (t : X → Nat) (inj : ∀ x y, t x = t y → x = y) (floor : X → Nat)
    (E : X → Nat → X → Nat → Prop) (thin : Thin E) :
    ∃ g : X → Nat, (∀ x, floor x < g x) ∧
      (∀ x y, t x < t y → g x < g y) ∧
      ∀ x y, x ≠ y → ¬ E x (g x) y (g y) :=
  select t inj (fun x n => floor x < n)
    (fun x b => ⟨b + floor x + 1,by omega,by omega⟩) E thin

end RowSelection
#print axioms RowSelection.select
#print axioms RowSelection.above
