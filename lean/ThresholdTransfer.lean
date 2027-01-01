import ThresholdMaterial
import CambiarUniverso
import OrdinalEdge
import ThreeTermArithmetic

/-! 正向单独从双阈值的共同角色表出发。避免经过上游的双向分类、三项分类、
汇总题面定理及其逆否命题。仍调用固定稿本的游戏、塔、秩和至多两项的正向证明。 -/
noncomputable section
open Ordinal Cardinal Particion592 Particion592.Rangos Independent592
open scoped Ordinal Cardinal
namespace Audit592.Coord.Threshold
universe u
variable {D : ℕ} {a : Ordinal.{u}}

theorem ramsey_of_graphs (g : Universos.Flecha (ω^a)) : Ramsey (ω^a) := by
  by_contra h
  have fail : Falla (ω^a) := (failure_iff_rank a).mpr ((bad_iff_failure a).mpr h)
  exact fail.negacion g

/-- 恰好在单位或不动点上取得三次操作的输入。 -/
theorem operation {x : Ordinal.{0}} (num : (ω^x).card ≤ ℵ₀) (fix : x=0 ∨ ω^x=x) :
    Nonempty (Modelos.Operacion (ω^x)) := by
  apply Modelos.operacion num
  rcases fix with rfl|h
  · exact .inl (opow_zero _)
  exact .inr (congrArg (fun y => ω^y) h)

theorem Covers.three {x y z : Ordinal.{0}} (c : Covers D) (d : 3 ≤ D)
    (num : (ω^(ω^x + ω^y + ω^z)).card ≤ ℵ₀)
    (p : x=0 ∨ ω^x=x) (q : y=0 ∨ ω^y=y) (r : z=0 ∨ ω^z=z) :
    Modelos.Particion (ω^(ω^(ω^x + ω^y + ω^z))) := by
  have g := (Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num
  have f : (ω^x + ω^y).card ≤ ℵ₀ := (Ordinal.card_le_card le_self_add).trans g
  obtain ⟨A⟩ := operation ((Ordinal.card_le_card le_self_add).trans f) p
  obtain ⟨B⟩ := operation ((Ordinal.card_le_card le_add_self).trans f) q
  obtain ⟨C⟩ := operation ((Ordinal.card_le_card le_add_self).trans g) r
  exact (c.forms d).particion A B C g

theorem Covers.small {v : Ordinal.{0}} (c : Covers D) (d : 3 ≤ D)
    (num : v.card ≤ ℵ₀) (candidate : Candidato v) : Modelos.Particion (ω^v) := by
  rcases candidate with rfl|rfl|⟨γ,rfl,h⟩
  · exact Modelos.Pequenos.cero
  · exact Modelos.Pequenos.dos
  rcases h with rfl|⟨x,rfl⟩|⟨x,y,p,rfl⟩|⟨x,y,z,_,_,rfl,p,q,r⟩
  · rw [opow_zero]
    exact Modelos.Pequenos.uno
  · exact Interaccion.Espina.hasta_dos.1 x num
  · exact Interaccion.Espina.hasta_dos.2 x y p num
  exact c.three d num p q r

theorem Covers.positive (c : Covers D) (d : 3 ≤ D)
    (num : a.card ≤ ℵ₀) (test : Classified a) : Ramsey (ω^a) := by
  apply ramsey_of_graphs
  have p := (classified_candidate a).mp test
  obtain ⟨v,rfl⟩ := Universos.baja num
  have m : v.card ≤ ℵ₀ := (Cardinal.lift_le_aleph0.{0,u} (c:=v.card)).mp
    (by rwa [Ordinal.lift_card])
  rw [← Universos.potencia]
  exact Universos.eleva (c.small d m (Universos.bajar_candidato p))

theorem Covers.classify (c : Covers D) (d : 3 ≤ D) (num : a.card ≤ ℵ₀) :
    Ramsey (ω^a) ↔ Classified a := ⟨edge_necessary num,c.positive d num⟩

end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.Covers.three
#print axioms Audit592.Coord.Threshold.Covers.positive
#print axioms Audit592.Coord.Threshold.Covers.classify
