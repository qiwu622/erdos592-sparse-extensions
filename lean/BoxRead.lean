import BoxQuot
import BoxCharts
import BoxCertificate

/-! 直接读取固定稿本的文本见证。每个记号对应的角色由当前位置决定。
头部绑定到由 Lean 给出的模式表，原始编号按正整数解析，再统一改为零基。 -/
namespace Audit592.Box.Make
open Coord.Mix SourceLanguage

inductive Hint where
  | single
  | tape (rev : Bool) (rules : List Rule)

def rules : List Char → Nat → Nat → Nat → Option (List Rule)
  | [], _, _, _ => some []
  | h::s::t::rest, a,b,c => do
    let x := h.toLower.toNat - 'a'.toNat
    guard (h.toLower.toNat ≥ 'a'.toNat && (x==a || x==b))
    let u := s.toNat - '0'.toNat
    let v := t.toNat - '0'.toNat
    guard (1≤u && u≤4 && 1≤v && v≤4)
    let (p,q) := if a<b then (u,v) else (v,u)
    let tail ← rules rest (if x==a then b else a) c x
    return ⟨x==a,h.isUpper,p,q⟩::tail
  | _, _, _, _ => none

def hint (op : String) : Option Hint := do
  if op="+" then return .single
  let (b,x) := match op.toList with
    | '~'::w => (true,w)
    | w => (false,w)
  guard (x.length > 0 && x.length ≤ 48)
  return .tape b (← rules x 0 1 2)

def natural (s : String) : Option Nat := do
  let i ← s.toNat?
  guard (i > 0)
  return i-1

def literal (s : String) : Option Nat := do
  let i ← s.toInt?
  guard (i != 0)
  return 2*(i.natAbs-1)+(decide (i < 0)).toNat

def readStep (xs : List String) : Option RUP.Step := do
  let goal := xs.takeWhile (· != "0")
  let tail := xs.drop (goal.length+1)
  guard (tail.getLast? == some "0")
  return ⟨← goal.mapM literal, ← tail.dropLast.mapM natural⟩

def states (n : Nat) : List String → Option (List State)
  | [] => some []
  | k::x::y::z::t => do
    let u ← x.toNat?
    let v ← y.toNat?
    let w ← z.toNat?
    guard ((k=="0" || k=="1") && u<n && v<n && w<n)
    return ⟨k=="1",u,v,w⟩::(← states n t)
  | _ => none

def readVar : List String → Option (Nat × Atom)
  | j::x::n::r => do
    let i ← natural x
    let m ← n.toNat?
    guard (m>0 && r.length == 4*m)
    return (i,⟨← j.toNat?,machine (← states m r).toArray⟩)
  | _ => none

def provide (ds : List DFA) (vs : Vars) (hints : Array Hint)
    (i : Nat) (ls : RUP.Clause) : Evidence :=
  match hints[i]?.getD .single with
  | .single => single ds vs ls
  | .tape b s => rectangle ds vs ls b s

def header (h : Header) : List String :=
  let bits := h.2.marks.map fun p => toString p.1.toNat
  let gaps := h.2.marks.map fun p => toString p.2
  ["caso", toString h.1, String.join bits, toString h.2.gap ++ String.join gaps]

def decode (h : Header) (data : List (List String)) : Option Certificate := do
  guard (data.head? == some (header h) && data.getLast? == some ["fin"])
  let mut atoms := []
  let mut db := #[]
  let mut hints := #[]
  let mut proof := []
  for line in data.tail.dropLast do
    match line with
    | [] => failure
    | "@"::r => atoms := (← readVar r)::atoms
    | "r"::r => proof := (← readStep r)::proof
    | op::r =>
      guard (!r.isEmpty && proof.isEmpty)
      db := db.push (← r.mapM literal)
      hints := hints.push (← hint op)
  let mut vs := Array.replicate atoms.length (⟨0,noneD⟩ : Atom)
  let mut seen := Array.replicate atoms.length false
  for (i,a) in atoms do
    guard (seen[i]? == some false && a.col ≤ h.2.marks.length)
    vs := vs.set! i a
    seen := seen.set! i true
  return ⟨vs,db,proof.reverse,provide (bases h.1 h.2) vs hints⟩

def tokens (s : String) : List String :=
  ((s.replace "\t" " ").trimAscii.toString.splitOn " ").filter (· != "")

end Audit592.Box.Make
