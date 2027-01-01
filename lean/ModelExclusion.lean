import ModelPriority
import ScanCert1
import ScanCert2
import ScanCert3
import ScanCert4

/-! 四份逆序证书排除宽松的区间模型，因而也排除实际的蓝三角形。 -/
namespace Audit592.Codes.Intervals
open Particion592.Cronologia Binary

theorem noModel1 : Modelo primero → False := impossible1 dead1
theorem noModel2 : Modelo segundo → False := impossible2 dead2
theorem noModel3 : Modelo tercero → False := impossible3 dead3
theorem noModel4 : Modelo fourth → False := impossible4 dead4

variable {A B C : Vertice}

theorem noTriangle1 : Azul primero A B → Azul primero A C → Azul primero B C → False :=
  noTriangle noModel1

theorem noTriangle2 : Azul segundo A B → Azul segundo A C → Azul segundo B C → False :=
  noTriangle noModel2

theorem noTriangle3 : Azul tercero A B → Azul tercero A C → Azul tercero B C → False :=
  noTriangle noModel3

theorem noTriangle4 : Azul fourth A B → Azul fourth A C → Azul fourth B C → False :=
  noTriangle noModel4

end Audit592.Codes.Intervals
#print axioms Audit592.Codes.Intervals.noTriangle1
#print axioms Audit592.Codes.Intervals.noTriangle2
#print axioms Audit592.Codes.Intervals.noTriangle3
#print axioms Audit592.Codes.Intervals.noTriangle4
