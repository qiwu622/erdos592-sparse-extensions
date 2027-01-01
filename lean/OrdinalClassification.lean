import OrdinalFree
import OrdinalOptimal
import OrdinalConsequences

/-! 可数指数的统一分类。正向使用已接入独立题面的覆盖定理。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}}

theorem layered_iff (num : a.card ≤ ℵ₀) : Layered a ↔ ¬ Classified a := by
  refine ⟨?_,excluded_layers num⟩
  rintro ⟨_,_,_,s⟩ c
  exact bad_excludes s.bad ((classification_on_edges a num).mpr c)

theorem edge_via_layers (num : a.card ≤ ℵ₀) : Ramsey (ω^a) ↔ Classified a :=
  ⟨edge_necessary num,(classification_on_edges a num).mpr⟩

theorem optimal_iff (num : a.card ≤ ℵ₀) :
    (∃ C, BadAt a C ∧ ∀ t, Avoiding (ω^a) C t ↔ LengthOK a t) ↔ ¬ Classified a := by
  constructor
  · rintro ⟨_,s,_⟩ c
    exact bad_excludes s ((classification_on_edges a num).mpr c)
  intro bad
  obtain ⟨_,C,_,s,k⟩ := universal_witness num bad
  exact ⟨C,s.bad,k⟩

theorem attain_iff (num : a.card ≤ ℵ₀) (t : Ordinal.{u}) :
    Attains a t ↔ ¬ Classified a ∧ LengthOK a t := by
  constructor
  · rintro ⟨C,s,p⟩
    have no : ¬ Classified a := fun c => bad_excludes s ((classification_on_edges a num).mpr c)
    obtain ⟨_,_,_,l⟩ := excluded_layers num no
    exact ⟨no,length_required ((Order.one_le_iff_ne_zero.mpr l.pos.ne').trans_lt l.small) ⟨C,s,p⟩⟩
  rintro ⟨bad,k⟩
  obtain ⟨C,s,p⟩ := (optimal_iff num).mpr bad
  exact ⟨C,s,avoiding_implies ((p t).mpr k)⟩

theorem triple_layers {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (hx : x.card ≤ ℵ₀) (hyc : y.card ≤ ℵ₀) (hzc : z.card ≤ ℵ₀) :
    Layered (ω^(ω^x+ω^y+ω^z)) ↔ ¬ Margin.test Margin.fits x y z := by
  have n := countable_three hx hyc hzc
  exact (layered_iff n).trans (not_congr
    ((classification_on_edges _ n).symm.trans (Margin.edge_scale hy hz hx hyc hzc)))

theorem forward_iff {γ : Ordinal.{u}} (num : γ.card ≤ ℵ₀) :
    (∃ C, BadAt (ω^γ) C ∧ FiniteForward (ω^(ω^γ)) C) ↔ ¬ Classified (ω^γ) := by
  constructor
  · rintro ⟨_,h,_⟩ c
    have n := (card_opow_le ω γ).trans (max_le le_rfl (max_le card_omega0.le num))
    exact bad_excludes h ((classification_on_edges _ n).mpr c)
  intro bad
  obtain ⟨C,h,k,_⟩ := forward_power num bad
  exact ⟨C,h,k⟩

end Independent592
#print axioms Independent592.forward_iff
#print axioms Independent592.layered_iff
#print axioms Independent592.edge_via_layers
#print axioms Independent592.optimal_iff
#print axioms Independent592.attain_iff
#print axioms Independent592.triple_layers
