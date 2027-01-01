import CoordGapDomains
import ThresholdTransfer

/-! 正向证明对便宜词使用动作构造，剩余词经缩减目录。负向走分层染色。
这条证明不使用统一常数的最优性、总覆盖定理或旧的序数分类。 -/
noncomputable section
open Ordinal Cardinal Independent592 Particion592
open scoped Ordinal Cardinal
namespace Audit592.Coord.GapProof
open Corner Corner.Pass Threshold SourceLanguage.GapReduce

theorem cheap {w : List Nat} (hw : WordOK w) (h : hard w = false) : Solo w 3 := by
  apply Classical.byContradiction
  intro no
  have e := (reject_iff hw).mpr no
  rw [h] at e
  contradiction

theorem coord : Covers 15 := by
  intro w hw
  apply (together_iff hw 15).mpr
  cases hh : hard w with
  | false =>
    obtain ⟨s,v,k⟩ := cheap hw hh
    exact ⟨s,v,k.trans (by decide)⟩
  | true =>
    obtain ⟨p,v,k,h⟩ := on_hard hw ((reject_iff hw).mp hh)
    exact (realizable_iff w 15).mp ⟨hw,Reflejo.por_perfil hw.1 v k h⟩

universe u
theorem positive {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Classified a → Ramsey (ω^a) := coord.positive (by decide) num

theorem classification {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := ⟨edge_necessary num,positive num⟩

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification num).trans (classified_three hy hz)

end Audit592.Coord.GapProof
#print axioms Audit592.Coord.GapProof.cheap
#print axioms Audit592.Coord.GapProof.coord
#print axioms Audit592.Coord.GapProof.positive
#print axioms Audit592.Coord.GapProof.classification
#print axioms Audit592.Coord.GapProof.triple
