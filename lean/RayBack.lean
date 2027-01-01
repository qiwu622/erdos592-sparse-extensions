import CoordPlanes

/-!
在较小坐标 i 上预借一单位。若比较得到 i 处的势加一仍严格大于
i+d 处的势，就允许从 i+d 零费用回到 i。掩码以回跳后的坐标为准。
-/
namespace Audit592.Coord.Ray
open Particion592.Reflejo.Minimo

def back (l : List Nat) (m d : Nat) := (m &&& malos d l m 0) == m

theorem back_ok {l : List Nat} {m d i : Nat} (h : back l m d) (e : m.testBit i) :
    valor l (d+i) ≤ valor l i := by
  have a := congrArg (fun x : Nat => x.testBit i)
    (eq_of_beq (show (m &&& malos d l m 0) == m from h))
  rw [Nat.testBit_and,e,Bool.true_and] at a
  apply Nat.le_of_not_lt
  intro gt
  have c : (malos d l m 0).testBit i = false :=
    (comparar l d i m 0).mpr (by simp only [e,Bool.toNat_true,Nat.zero_testBit,Bool.toNat_false]; omega)
  rw [a] at c
  contradiction

def atLoop (L x : Nat) := L.testBit (x/2+2)
def BackOK (L : Nat) (l : List Nat) : Prop :=
  back l (planoX (atLoop L) 292 9) 4 = true ∧
  back l (planoY (atLoop L) 292 9) (4*292) = true ∧
  back l (planoZ (atLoop L) 292 9) (4*85264) = true

def sites : List Nat := [
  6,7,8,11,13,15,17,21,22,27,29,33,35,38,39,40,45,49,51,55,57,59,66,
  70,71,78,82,84,87,88,89,94,98,102,113,114,119,123,127,129,130,131,134,135,142,143]

def allowed := sites.foldr (fun k z => (1 <<< k) ||| z) 0

theorem site_count : sites.Nodup ∧ sites.length = 46 := by decide +kernel

end Audit592.Coord.Ray
#print axioms Audit592.Coord.Ray.back_ok
