import BoxList
import BoxOrdinal
import TileSheets

/-! 将已经核验的三输入覆盖转成原始布尔检查器所需的证书。
序数出口只通过 Box.Accepted 和 BoxOrdinal，避免借用已经完成的分类定理。 -/
noncomputable section
open Ordinal Cardinal Independent592
open scoped Ordinal Cardinal
namespace Audit592.Box.Gateway
open SourceLanguage SourceLanguage.Residual.Lift Coord Coord.Corner Coord.Threshold
universe u

theorem tiles {z : Nat} {p : Pattern} (m : Roster z p) : Tile.Complete z p := by
  rcases m with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact Tile.all11 p h
  exact Tile.all12 p h

theorem row (z : Nat) (p : Pattern) (m : Roster z p) :
    ∀ w, WordOK w → Product [p] 1 z w → Solo w 15 := by
  rintro w hw ⟨q,mq,us,rfl,s⟩
  obtain rfl := List.mem_singleton.mp mq
  obtain ⟨_,_,pick,run⟩ := tiles m
  obtain ⟨j,h,t⟩ := pick us s hw
  exact (Tensor.equal_iff hw).mp (run j h us us us t t t)

theorem table : ∃ cs, checkAll 15 headers cs = true := (list_exact 15).mpr row

theorem accepted : Accepted 15 := (list_iff headers 15).mp table

theorem products_iff (D : ℕ) : Accepted D ↔ PhaseProof.Products D := by
  refine ⟨Box.products,?_⟩
  intro h
  apply (list_iff headers D).mp
  exact (list_exact D).mpr fun z p m w a r => h w a ⟨z,p,m,r⟩

theorem result {a : Ordinal.{u}} (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := Box.classification (by decide) accepted num

theorem triple {x y z : Ordinal.{u}} (hy : y ≤ x) (hz : z ≤ y)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀) :
    Ramsey (ω^(ω^(ω^x + ω^y + ω^z))) ↔
    (x = 0 ∨ ω^x = x) ∧ (y = 0 ∨ ω^y = y) ∧ (z = 0 ∨ ω^z = z) :=
  (result num).trans (classified_three hy hz)

end Audit592.Box.Gateway
#print axioms Audit592.Box.Gateway.table
#print axioms Audit592.Box.Gateway.accepted
#print axioms Audit592.Box.Gateway.products_iff
#print axioms Audit592.Box.Gateway.result
#print axioms Audit592.Box.Gateway.triple
