import OrdinalMeasure

/-! 良序子集的块秩与副本等价。元素和秩可处在不同宇宙。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe u w
variable {X : Type u} {r : X → X → Prop} {S : Set X} {a : Ordinal.{w}}

/-- 限制关系为良序即可，允许全集上的关系不良基。 -/
theorem Alta.copy_of_wellOrder (big : Alta r a S)
    [IsWellOrder S (Subrel r (· ∈ S))] : Copia r S (ω^a) := by
  classical
  let I := Iio (ω^a)
  let R := fun i j : I => i < j
  have useEmb (e : R ↪r Subrel r (· ∈ S)) : Copia r S (ω^a) := by
    obtain ⟨d,_⟩ := big.hay
    let f := fun i : Ordinal.{w} => if h : i < ω^a then (e ⟨i,h⟩).val else d
    refine ⟨f,?_,?_⟩
    · intro i hi
      rw [show f i = _ from dite_eq_left hi]
      exact (e ⟨i,hi⟩).property
    · intro i j ij hj
      rw [show f i = _ from dite_eq_left (ij.trans hj),show f j = _ from dite_eq_left hj]
      exact (e.map_rel_iff (a := ⟨i,ij.trans hj⟩) (b := ⟨j,hj⟩)).mpr ij
  rcases PrincipalSeg.trichotomy R (Subrel r (· ∈ S)) with g | g | g
  · exact useEmb g.toRelEmbedding
  · exact useEmb g.toRelEmbedding
  let f := fun x : X => if hx : x ∈ S then (g ⟨x,hx⟩).val else 0
  exfalso
  apply (not_le_of_gt (show g.top.val < ω^a from g.top.property))
  apply big.cota f
  · intro x hx
    rw [show f x = _ from dite_eq_left hx]
    exact g.lt_top ⟨x,hx⟩
  · intro x hx y hy h
    rw [show f x = _ from dite_eq_left hx,show f y = _ from dite_eq_left hy]
    exact (g.toRelEmbedding.map_rel_iff (a := ⟨x,hx⟩) (b := ⟨y,hy⟩)).mpr h

theorem rank_iff_copy [IsWellOrder S (Subrel r (· ∈ S))] :
    Alta r a S ↔ Copia r S (ω^a) := ⟨fun h => h.copy_of_wellOrder,Copia.alta⟩

theorem ordinal_rank_iff {U : Set Ordinal.{u}} :
    Alta (· < ·) a U ↔ Copia (· < ·) U (ω^a) := rank_iff_copy

end Particion592.Rangos
#print axioms Particion592.Rangos.rank_iff_copy
#print axioms Particion592.Rangos.ordinal_rank_iff
