import BoxGateway
import BoxFour
import RaySharp

/-! 逐头证书预算恰为 15。这里说的是整张清单的统一预算以及第 4 号头的预算，
没有假设其他 19 个头也达到 15。 -/
namespace Audit592.Box.Gateway
open SourceLanguage Coord Coord.Corner Coord.Threshold Coord.Ray Coord.Ray.Blocks
variable {D : Nat} {a b c : Nat} {u v w : List Nat}

theorem witnesses (hu : u ∈ batch a) (hv : v ∈ batch b) (hw : w ∈ batch c) :
    Product [Four.pat] 1 1 u ∧ Product [Four.pat] 1 1 v ∧ Product [Four.pat] 1 1 w ∧
    (JointPlay u v w D ↔ 15 ≤ D) :=
  ⟨Four.contains hu,Four.contains hv,Four.contains hw,Ray.joint_iff
    ((batch_spec a).2.2 _ hu).2 ((batch_spec b).2.2 _ hv).2 ((batch_spec c).2.2 _ hw).2 D⟩

theorem all_at (h : 15 ≤ D) : Accepted D := by
  apply (list_iff headers D).mp
  apply (list_exact D).mpr
  exact fun z p m t hw e => Outer.relax (row z p m t hw e) h

theorem four (D : Nat) :
    (∃ c : Certificate, c.check (bases 1 Four.pat) D = true) ↔ 15 ≤ D := by
  constructor
  · intro h
    have e := nonempty 0
    have hw := ((many 0).2.2 _ e).1
    have s := (certificate_iff 1 Four.pat D).mp h _ hw (Four.contains e)
    exact (witnesses (D:=D) e e e).2.2.2.mp ((Tensor.equal_iff hw).mpr s)
  exact fun h => all_at h (1,Four.pat) Four.listed

theorem threshold (D : Nat) : Accepted D ↔ 15 ≤ D :=
  ⟨fun h => (four D).mp (h (1,Four.pat) Four.listed),all_at⟩

theorem list_threshold (D : Nat) :
    (∃ cs, checkAll D headers cs = true ∧ cs.length = 20) ↔ 15 ≤ D := by
  rw [← threshold D]
  constructor
  · rintro ⟨cs,h,_⟩
    exact (list_iff headers D).mp ⟨cs,h⟩
  intro h
  obtain ⟨cs,e⟩ := (list_iff headers D).mpr h
  exact ⟨cs,e,Box.count e⟩

theorem products_threshold (D : Nat) : PhaseProof.Products D ↔ 15 ≤ D :=
  (products_iff D).symm.trans (threshold D)

end Audit592.Box.Gateway
#print axioms Audit592.Box.Gateway.witnesses
#print axioms Audit592.Box.Gateway.four
#print axioms Audit592.Box.Gateway.threshold
#print axioms Audit592.Box.Gateway.list_threshold
#print axioms Audit592.Box.Gateway.products_threshold
