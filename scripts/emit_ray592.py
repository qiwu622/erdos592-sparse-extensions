"""保留现有掩码和独立的 108 条普通动作证明，换成允许回跳的势，加上三条反向比较。"""
from pathlib import Path
from emit_coord_planes import generate
p=Path(__file__).resolve().parents[1]/'lean'
def edit(s):
    return s.replace('namespace Audit592.Coord\n','namespace Audit592.Coord.Ray\n').replace('end Audit592.Coord\n','end Audit592.Coord.Ray\n').replace('reverse141.bin','loop.bin').replace('coord_planes.py','ray592.cpp').replace('emit_coord_planes.py','emit_ray592.py').replace('CoordReverseData','RayData')
(p/'RayData.lean').write_text(edit((p/'CoordReverseData.lean').read_text()).replace('import CoordPlanes','import RayBack'))
s=edit('\n'.join(generate())+'\n')
s=s.replace('#print axioms checked_planes','''open Particion592.Reflejo.Minimo in
theorem back_planes : BackOK allowed reverseData := by
  unfold BackOK
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms back_planes
#print axioms checked_planes''')
(p/'RayPlanes.lean').write_text(s.replace('emit_ray592.cpp','emit_ray592.py'))
