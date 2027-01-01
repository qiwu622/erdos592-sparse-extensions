import BinaryCriterion
import ScanCert1
import ScanCert2
import ScanCert3
import ScanCert4

/-! 四套模板在允许比较格上的完整三角形判据。 -/
namespace Audit592.Codes.Binary

variable {S : List Comparison} {lo : Nat}

theorem triangle1 (sub : S ⊆ t1.tests) :
    Triangle t1 S lo ↔ ¬ ContainsMin minima1 S := criterion1 dead1 sub

theorem triangle2 (sub : S ⊆ t2.tests) :
    Triangle t2 S lo ↔ ¬ ContainsMin minima2 S := criterion2 dead2 sub

theorem triangle3 (sub : S ⊆ t3.tests) :
    Triangle t3 S lo ↔ ¬ ContainsMin minima3 S := criterion3 dead3 sub

theorem triangle4 : Triangle t4 S lo ↔ ¬ ContainsMin minima4 S := criterion4 dead4

theorem triangle1_max (sub : S ⊆ t1.tests) :
    Triangle t1 S lo ↔ FitsMax maxima1 S := (triangle1 sub).trans (dual1 sub).symm

theorem triangle2_max (sub : S ⊆ t2.tests) :
    Triangle t2 S lo ↔ FitsMax maxima2 S := (triangle2 sub).trans (dual2 sub).symm

theorem triangle3_max (sub : S ⊆ t3.tests) :
    Triangle t3 S lo ↔ FitsMax maxima3 S := (triangle3 sub).trans (dual3 sub).symm

theorem no_triangle4 : ¬ Triangle t4 S lo := excludes4 dead4

end Audit592.Codes.Binary
#print axioms Audit592.Codes.Binary.triangle1
#print axioms Audit592.Codes.Binary.triangle2
#print axioms Audit592.Codes.Binary.triangle3
#print axioms Audit592.Codes.Binary.triangle4
