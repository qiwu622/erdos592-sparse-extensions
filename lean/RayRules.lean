import RayCover
import Coord141
import RayBack

/-! 由 scripts/emit_ray_cover.py 生成。只在专属 CPU 编译。 -/
namespace Audit592.Coord.Ray
open Mix Mix.Code
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option Elab.async false
def program : List Rule := [
  ⟨false,true,4,4⟩,
  ⟨true,true,3,4⟩,
  ⟨false,true,3,1⟩,
  ⟨true,true,2,1⟩,
  ⟨false,true,2,2⟩,
  ⟨false,true,2,1⟩,
  ⟨true,true,2,1⟩,
  ⟨false,true,2,3⟩,
  ⟨true,true,3,1⟩,
  ⟨true,true,1,1⟩,
  ⟨true,true,2,3⟩,
  ⟨true,true,1,1⟩,
  ⟨true,false,1,3⟩,
  ⟨true,true,3,2⟩,
  ⟨true,true,1,1⟩,
  ⟨false,true,2,4⟩]

theorem size16 : program.length = 16 := by decide +kernel

end Audit592.Coord.Ray
