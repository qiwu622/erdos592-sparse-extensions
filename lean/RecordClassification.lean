import RecordWitness
import OrdinalClassification

/-! 可数指数的有限蓝后邻点分类。只有排除候选指数坏染色的方向需要正向分类。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}}

theorem forward_classification (num : a.card ≤ ℵ₀) :
    ForwardBad a ↔ ¬ Classified a ∧ a ≠ 3 := by
  refine ⟨fun h => ⟨?_,(sparse_excludes h).2⟩,fun h => (forward_universal num h.1 h.2).bad⟩
  exact fun c => (sparse_excludes h).1 ((edge_via_layers num).mpr c)

theorem optimal_forward_iff (num : a.card ≤ ℵ₀) :
    OptimalForward a ↔ ¬ Classified a ∧ a ≠ 3 :=
  ⟨fun s => (forward_classification num).mp s.bad,fun h => forward_universal num h.1 h.2⟩

theorem forward_failure (num : a.card ≤ ℵ₀) :
    ForwardBad a ↔ ¬ Ramsey (ω^a) ∧ a ≠ 3 := by
  rw [edge_via_layers num]
  exact forward_classification num

theorem sparse_alternative (num : a.card ≤ ℵ₀) :
    (∀ C, TriangleFreeAt (ω^a) C → FiniteForward (ω^a) C →
      ∃ U ⊆ Iio (ω^a), Alta (· < ·) a U ∧ ¬ EdgeOn (· < ·) C U) ↔
      Classified a ∨ a = 3 := by
  constructor
  · intro p
    by_contra! h
    obtain ⟨C,⟨tri,hit⟩,k⟩ := (forward_classification num).mpr h
    obtain ⟨U,sub,big,red⟩ := p C tri k
    exact red (hit U sub big)
  intro p C tri k
  by_contra! miss
  obtain ⟨bad,ne⟩ := (forward_classification num).mp ⟨C,⟨tri,miss⟩,k⟩
  exact p.elim bad ne

end Independent592
#print axioms Independent592.forward_classification
#print axioms Independent592.optimal_forward_iff
#print axioms Independent592.forward_failure
#print axioms Independent592.sparse_alternative
