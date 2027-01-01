import QuadBound

/-! 两个可实现，三个必相交。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Modelos.Four
universe u

def SparseBad (G : O.{u} → O.{u} → Prop) :=
  BadAt 4 G ∧ FiniteForward (ω^(4:O.{u})) G

theorem exact_two :
    (∃ G H : O.{u} → O.{u} → Prop, SparseBad G ∧ SparseBad H ∧ ¬ Overlap G H) ∧
    (∀ G H J : O.{u} → O.{u} → Prop, SparseBad G → SparseBad H → SparseBad J →
      Overlap G H ∨ Overlap G J ∨ Overlap H J) := by
  refine ⟨?_,fun _ _ _ g h j => forward_three g.1 h.1 j.1 g.2 h.2 j.2⟩
  have n : (4:O.{u}).card ≤ ℵ₀ := by simp
  obtain ⟨e,he⟩ := count_power n
  have eq : (4:O.{u}) = 2+1+1 := by exact_mod_cast (show (4:ℕ) = 2+1+1 by decide)
  rw [eq] at he
  have p := pair_successor le_rfl (e:=e) he
  rw [← eq] at p
  obtain ⟨G,H,g,h,a,b,d⟩ := p
  refine ⟨G,H,⟨g,a⟩,⟨h,b⟩,?_⟩
  rintro ⟨x,y,c,f⟩
  exact d x y c.2.2 f.2.2

theorem other {G H J : O.{u} → O.{u} → Prop} (g : SparseBad G) (h : SparseBad H)
    (j : SparseBad J) (d : ¬ Overlap G H) (e : ¬ Overlap G J) : Overlap H J :=
  ((forward_three g.1 h.1 j.1 g.2 h.2 j.2).resolve_left d).resolve_left e

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.exact_two
#print axioms Particion592.Modelos.Four.other
