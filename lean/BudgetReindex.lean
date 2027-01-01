import RecordGap

/-!
把任意目标编号换回一次固定枚举。压缩函数是满足所有较早目标约束且
不超过原值的最大预算。允许目标编号重复、跳号和非单调。
-/
namespace BudgetReindex

def Satisfies (v : Nat → Nat) (n k : Nat) :=
  k ≤ n ∧ ∀ j < k, v j < n

def First (v : Nat → Nat) (n k : Nat) :=
  (n ≤ k ∨ n ≤ v k) ∧ ∀ j < k, ¬ (n ≤ j ∨ n ≤ v j)

theorem exists_first (v : Nat → Nat) (n : Nat) : ∃ k, First v n k :=
  RecordGap.least (P:=fun k => n ≤ k ∨ n ≤ v k) Nat.lt_wfRel.wf ⟨n,.inl (Nat.le_refl n)⟩

noncomputable def shrink (v : Nat → Nat) (n : Nat) := (exists_first v n).choose

theorem first (v : Nat → Nat) (n : Nat) : First v n (shrink v n) :=
  (exists_first v n).choose_spec

theorem valid (v : Nat → Nat) (n : Nat) : Satisfies v n (shrink v n) := by
  have h := (first v n).2
  exact ⟨Nat.le_of_not_lt (fun l => h n l (.inl (Nat.le_refl _))),
    fun j l => Nat.lt_of_not_ge (fun a => h j l (.inr a))⟩

theorem optimal {v : Nat → Nat} {n k : Nat} (s : Satisfies v n k) : k ≤ shrink v n := by
  apply Nat.le_of_not_lt
  intro h
  have a := s.2 _ h
  have b := s.1
  rcases (first v n).1 with l|l <;> omega

theorem mono (v : Nat → Nat) {n m : Nat} (h : n ≤ m) : shrink v n ≤ shrink v m :=
  optimal ⟨Nat.le_trans (valid v n).1 h,fun j k => Nat.lt_of_lt_of_le ((valid v n).2 j k) h⟩

theorem bounded (v : Nat → Nat) (d : Nat) :
    ∃ M, ∀ n, shrink v n ≤ d → n ≤ M := by
  have upper (k : Nat) : ∃ u, ∀ i ≤ k, v i ≤ u := by
    induction k with
    | zero => exact ⟨v 0,fun i h => by rw [Nat.eq_zero_of_le_zero h]; exact Nat.le_refl _⟩
    | succ k ih =>
      obtain ⟨u,h⟩ := ih
      refine ⟨u+v (k+1),?_⟩
      intro i l
      by_cases e : i=k+1
      · subst i; omega
      have := h i (by omega)
      omega
  obtain ⟨u,h⟩ := upper d
  refine ⟨d+u,?_⟩
  intro n l
  have y := h _ l
  rcases (first v n).1 with a|a <;> omega

theorem change {X : Type _} (e : Nat → X) (c t : X → Nat) (y : X) (hy : e (c y) = y)
    {n : Nat} (lt : c y < shrink (t ∘ e) n) : t y < n := by
  have h := (valid (t ∘ e) n).2 _ lt
  rw [Function.comp_apply,hy] at h
  exact h

end BudgetReindex
#print axioms BudgetReindex.optimal
#print axioms BudgetReindex.mono
#print axioms BudgetReindex.bounded
#print axioms BudgetReindex.change
