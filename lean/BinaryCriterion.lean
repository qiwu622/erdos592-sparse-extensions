import CodeScan
import BinaryForcing

/-! 有限扫描排除和构造见证在同一三角形语义下合并。 -/
namespace Audit592.Codes.Binary

variable {t : Template} {ms : Family} {cs S : List Comparison} {lo : Nat}

theorem triangle_excludes (dead : Dead t cs State.start) (pos : 0 < t.size)
    (force : ∀ {u vs e}, Observed lo u vs → (r : EdgeRead u e (vs e)) →
      looks t e (vs e) = true → (∀ c ∈ S, above (vs e) c = true) →
      ContainsMin ms S → Priorities r.point cs) :
    Triangle t S lo → ¬ ContainsMin ms S := by
  rintro ⟨u,vs,o,l,a⟩ m
  let r : Readers u vs := fun e => Classical.choice (o.read e)
  apply dead.exclude (readTracks r l pos)
  intro e
  exact force o (r e) (l e) (fun c hc => a c hc e) m

theorem criterion1 (dead : Dead t1 sufficient1 State.start) (sub : S ⊆ t1.tests) :
    Triangle t1 S lo ↔ ¬ ContainsMin minima1 S :=
  ⟨triangle_excludes dead (by decide) force1, fun ok => realize1 sub ok lo⟩

theorem criterion2 (dead : Dead t2 sufficient2 State.start) (sub : S ⊆ t2.tests) :
    Triangle t2 S lo ↔ ¬ ContainsMin minima2 S :=
  ⟨triangle_excludes dead (by decide) force2, fun ok => realize2 sub ok lo⟩

theorem criterion3 (dead : Dead t3 sufficient3 State.start) (sub : S ⊆ t3.tests) :
    Triangle t3 S lo ↔ ¬ ContainsMin minima3 S :=
  ⟨triangle_excludes dead (by decide) force3, fun ok => realize3 sub ok lo⟩

theorem excludes4 (dead : Dead t4 [] State.start) : ¬ Triangle t4 S lo := by
  rintro ⟨u,vs,o,l,_⟩
  let r : Readers u vs := fun e => Classical.choice (o.read e)
  exact dead.exclude (readTracks r l (by decide)) (fun _ => priorities_nil)

theorem criterion4 (dead : Dead t4 [] State.start) :
    Triangle t4 S lo ↔ ¬ ContainsMin minima4 S := by
  exact ⟨fun h => (excludes4 dead h).elim, fun h => (h ⟨[], by decide, List.nil_subset S⟩).elim⟩

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.criterion1
#print axioms Audit592.Codes.Binary.criterion2
#print axioms Audit592.Codes.Binary.criterion3
#print axioms Audit592.Codes.Binary.criterion4
