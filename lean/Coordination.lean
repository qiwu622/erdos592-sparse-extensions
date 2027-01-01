import CodeRuns

/-! 三条带均从较小角色开始。4 表示自由位置。 -/
namespace Audit592.Coord
open Codes
abbrev Move := Nat × Nat
def pad (w : List Nat) := [4,4] ++ w ++ [4,4]
def tape (a b : Nat) (xs : List Move) :=
  project Nat.max (fun i => i == a || i == b) xs

def fits : Nat → Nat → List Nat → List Move → Bool
  | _, _, [], [] => true
  | a, b, t::ts, (i,h)::xs =>
    i == a && (t == 4 || t == h) && fits b a ts xs
  | _, _, _, _ => false

def legal : Nat → List Move → Bool
  | _, [] => true
  | last, (a,h)::xs => a < 3 && a != last && 1 ≤ h && h ≤ 3 && legal a xs

def valid (w : List Nat) (xs : List Move) : Bool :=
  w.length % 2 == 1 && w.all (fun t => 1 ≤ t && t ≤ 3) &&
  legal 3 xs && fits 0 1 (pad w) (tape 0 1 xs) &&
  fits 0 2 (pad w) (tape 0 2 xs) && fits 1 2 (pad w) (tape 1 2 xs)

def cost (w : List Nat) (xs : List Move) := 3 * (pad w).length - xs.length - 3
end Audit592.Coord
