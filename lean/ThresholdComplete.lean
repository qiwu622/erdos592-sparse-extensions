import ThresholdTransfer
import CompactExhaustive
import CoordReverseExact

/-! 唯一接入全长覆盖的文件。统一下界只用一份三层长词证书。 -/
noncomputable section
open Ordinal Cardinal Independent592 Particion592
open scoped Ordinal Cardinal
namespace Audit592.Coord.Threshold

theorem two_cuts_all : Covers 15 := by
  intro w hw
  obtain ⟨p,v,k,h⟩ := SourceLanguage.Combined.exhaustive w hw.2 hw.1
  apply (together_iff hw 15).mpr
  exact (realizable_iff w 15).mp ⟨hw,Reflejo.por_perfil hw.1 v k h⟩

theorem uniform_sharp (D : ℕ) : Covers D ↔ 15 ≤ D := by
  constructor
  · intro c
    have hw : WordOK word141 :=
      ((realizable_iff word141 15).mpr ⟨_,reverse_optimal.1,reverse_optimal.2.2.1.le⟩).1
    obtain ⟨xs,v,k⟩ := (together_iff hw D).mp (c _ hw)
    exact (reverse_lower v).2.trans k
  intro h w hw
  obtain ⟨r,l,u,e⟩ := two_cuts_all w hw
  exact ⟨r,l,u,e.trans h⟩

universe u
theorem positive {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Classified a → Ramsey (ω^a) := two_cuts_all.positive (by decide) num

theorem classification {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := ⟨edge_necessary num,positive num⟩

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification num).trans (classified_three hy hz)

end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.two_cuts_all
#print axioms Audit592.Coord.Threshold.uniform_sharp
#print axioms Audit592.Coord.Threshold.positive
#print axioms Audit592.Coord.Threshold.classification
#print axioms Audit592.Coord.Threshold.triple
