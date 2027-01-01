import TileSheets
import PhaseGeneric

/-!
逐个选择使子句为假的矩形。先在每个矩形上允许三份不同的输入，
再取对角线。此处不导入 ConCaso、LigaCaso 或 SourceHeads。
-/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.Tile
open Coord Coord.Threshold Coord.Corner SourceLanguage SourceLanguage.Residual.Lift
universe u

theorem roster {z p} (m : Roster z p) : Complete z p := by
  rcases m with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact all11 p h
  exact all12 p h

theorem products : PhaseProof.Products 15 := by
  rintro w hw ⟨z,p,m,h⟩
  exact (roster m).solo hw h

theorem coord : Covers 15 := PhaseProof.coord_of (by decide) products

theorem positive {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) : Classified a → Ramsey (ω^a) :=
  coord.positive (by decide) num

theorem classification {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a :=
  ⟨edge_necessary num,positive num⟩

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (classification num).trans (classified_three hy hz)

end Audit592.Tile
#print axioms Audit592.Tile.roster
#print axioms Audit592.Tile.products
#print axioms Audit592.Tile.coord
#print axioms Audit592.Tile.classification
#print axioms Audit592.Tile.triple
