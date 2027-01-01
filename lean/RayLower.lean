import RayTransport
import RayPlanes

/-! 单张势表同时覆盖任意多次回跳。 -/
namespace Audit592.Coord.Ray

def Family (v : List Nat) : Prop := Trace (pad word141) allowed 0 (pad v).reverse

theorem padded_size : (pad word141).length = 145 := by decide +kernel

theorem family_lower {v : List Nat} {xs : List Move} (p : Family v)
    (ok : valid v xs = true) : 15 ≤ cost v xs :=
  Verified.lower ⟨padded_size,checked_planes,back_planes⟩ p_start p_end p ok

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.family_lower
