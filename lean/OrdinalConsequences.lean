import Problem592Consequences
import OrdinalScale

/-! 用每个位置的实际前缀，逐项检验三项判据。 -/
noncomputable section
open Cardinal Ordinal
open scoped Cardinal Ordinal
namespace Independent592
namespace Margin
universe u

def atLeast (m : ℕ) (θ ξ : Ordinal.{u}) : Prop :=
  ω^(θ+ω^ξ) ≤ iterate (ω^θ) (ω^ξ) m

def hits (θ ξ : Ordinal.{u}) : Prop :=
  iterate (ω^θ) (ω^ξ) 1 = ω^(θ+ω^ξ)+1

def fits (θ ξ : Ordinal.{u}) : Prop :=
  ξ = 0 ∨ (ω^θ+1)*ω^ξ = ω^(θ+ω^ξ)

theorem atLeast_iff {m : ℕ} (hm : 0 < m) (θ ξ : Ordinal.{u}) :
    atLeast m θ ξ ↔ ξ = 0 ∨ ω^ξ = ξ := by
  rw [atLeast, ← not_lt, positive_iff θ ξ hm, not_not]

theorem hits_iff (θ ξ : Ordinal.{u}) : hits θ ξ ↔ ξ = 0 ∨ ω^ξ = ξ := by
  refine ⟨fun h => (atLeast_iff (Nat.zero_lt_succ 0) θ ξ).mp ?_,boundary θ ξ⟩
  unfold atLeast
  rw [show iterate (ω^θ) (ω^ξ) 1 = ω^(θ+ω^ξ)+1 from h]
  exact le_self_add

theorem fits_iff (θ ξ : Ordinal.{u}) : fits θ ξ ↔ ξ = 0 ∨ ω^ξ = ξ := by
  by_cases h : ξ = 0
  · exact iff_of_true (.inl h) (.inl h)
  rw [fits,scale_iff θ ξ (lt_of_le_of_ne zero_le (Ne.symm h))]

def test (q : Ordinal.{u} → Ordinal.{u} → Prop) (x y z : Ordinal.{u}) :=
  q 0 x ∧ q (ω^x) y ∧ q (ω^x+ω^y) z

theorem test_iff {q : Ordinal.{u} → Ordinal.{u} → Prop}
    (e : ∀ θ ξ, q θ ξ ↔ ξ = 0 ∨ ω^ξ = ξ) (x y z : Ordinal.{u}) :
    test q x y z ↔ (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) := by
  rw [test,e,e,e]

variable {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀)
include hy hz hx hyc hzc

theorem edge_budget {m : ℕ} (hm : 0 < m) :
    Ramsey (ω^(ω^(ω^x+ω^y+ω^z))) ↔ test (atLeast m) x y z :=
  (three_terms_on_edges hy hz hx hyc hzc).trans (test_iff (atLeast_iff hm) _ _ _).symm

theorem graph_boundary :
    OrdinalCardinalRamsey (ω^(ω^(ω^x+ω^y+ω^z))) (ω^(ω^(ω^x+ω^y+ω^z))) 3 ↔
      test hits x y z :=
  (three_terms_on_graphs hy hz hx hyc hzc).trans (test_iff hits_iff _ _ _).symm

theorem edge_scale :
    Ramsey (ω^(ω^(ω^x+ω^y+ω^z))) ↔ test fits x y z :=
  (three_terms_on_edges hy hz hx hyc hzc).trans (test_iff fits_iff _ _ _).symm

end Margin
end Independent592
#print axioms Independent592.Margin.edge_budget
#print axioms Independent592.Margin.graph_boundary
#print axioms Independent592.Margin.edge_scale
