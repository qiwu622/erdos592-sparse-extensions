import CoordOuterDomains
import ThresholdTransfer

/-! 任意三值词先作间隔判定，再以四种拼接直接处理偶位不超过 2 的词。
最后只需 28 个直接域和 20 个产品头的局部结果。序数桥接仍依赖固定稿本。 -/
noncomputable section
open Ordinal Cardinal Independent592 Particion592
open scoped Ordinal Cardinal
namespace Audit592.Coord.OuterProof
open Corner Corner.Pass Threshold SourceLanguage.OuterReduce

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
    by_cases e : Outer.EvenTwo w
    · exact Outer.relax (Outer.upper hw e) (by decide)
    obtain ⟨p,v,k,h⟩ := on_mixed hw ((reject_iff hw).mp hh) e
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

end Audit592.Coord.OuterProof
#print axioms Audit592.Coord.OuterProof.cheap
#print axioms Audit592.Coord.OuterProof.coord
#print axioms Audit592.Coord.OuterProof.positive
#print axioms Audit592.Coord.OuterProof.classification
#print axioms Audit592.Coord.OuterProof.triple
