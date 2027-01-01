import RecordGap

/-! 可数多个自然数约束的合并。第 i 个约束允许略去最前面的 i 列。
最早失效的位置恰好是许可初段的长度。 -/
namespace BudgetEnvelope
universe u
variable {X : Type u} {G : Nat → X → Nat} {x : X} {k i : Nat}

def Fails (G : Nat → X → Nat) (x : X) (k : Nat) :=
  ∃ i ≤ k, G i x ≤ k

theorem first (G : Nat → X → Nat) (x : X) :
    ∃ k, Fails G x k ∧ ∀ j < k, ¬ Fails G x j :=
  RecordGap.least (P:=Fails G x) Nat.lt_wfRel.wf
    ⟨G 0 x,0,Nat.zero_le _,Nat.le_refl _⟩

noncomputable def joint (G : Nat → X → Nat) (x : X) := (first G x).choose

theorem level : joint G x ≤ k ↔ ∃ i ≤ k, G i x ≤ k := by
  have h : Fails G x (joint G x) ∧ ∀ j < joint G x, ¬ Fails G x j :=
    (first G x).choose_spec
  constructor
  · intro l
    obtain ⟨i,v,w⟩ := h.1
    exact ⟨i,Nat.le_trans v l,Nat.le_trans w l⟩
  exact fun t => Nat.le_of_not_lt (fun l => h.2 k l t)

theorem cut : k < joint G x ↔ ∀ i ≤ k, k < G i x := by
  constructor
  · intro l i ik
    exact Nat.lt_of_not_ge fun t => Nat.not_le.mpr l (level.mpr ⟨i,ik,t⟩)
  intro ok
  apply Nat.lt_of_not_ge
  intro t
  obtain ⟨i,q,h⟩ := level.mp t
  exact Nat.not_le.mpr (ok i q) h

theorem slack (G : Nat → X → Nat) (i : Nat) (x : X) : joint G x ≤ G i x+i :=
  level.mpr ⟨i,Nat.le_add_left _ _,Nat.le_add_right _ _⟩

def ceiling (K : Nat → Nat) : Nat → Nat
  | 0 => K 0
  | n+1 => max (ceiling K n) (K (n+1))

theorem le_ceiling (K : Nat → Nat) (h : i ≤ k) : K i ≤ ceiling K k := by
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]
    exact Nat.le_refl _
  | succ k ih =>
    rw [ceiling]
    by_cases e : i=k+1
    · subst i; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem combine {d : X → Nat} {K : Nat → Nat}
    (ok : ∀ i x, d x ≤ G i x + K i) :
    ∀ k, ∃ n, ∀ x, joint G x ≤ k → d x ≤ n := by
  intro k
  refine ⟨k+ceiling K k,?_⟩
  intro x h
  obtain ⟨i,q,v⟩ := level.mp h
  exact Nat.le_trans (ok i x) (Nat.add_le_add v (le_ceiling K q))

end BudgetEnvelope
#print axioms BudgetEnvelope.level
#print axioms BudgetEnvelope.cut
#print axioms BudgetEnvelope.slack
#print axioms BudgetEnvelope.combine
