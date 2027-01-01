import BoxClause

/-! 按包含关系保留极小前沿。搜索有步数上限，提前停止不会成为证明假设。
无论如何生成，每条实边都必须通过 direct 或 mirror 的验算。 -/
namespace Audit592.Box.Make
open Coord.Mix Coord.Mix.Code

def encode : Task → Nat
  | .empty => 0
  | .side => 1
  | .rest k => 2+8*k
  | .pop p t => 3+8*p+16384*encode t
  | .peek p f t => 4+8*p+512*f.toNat+16384*encode t
  | .run d t => Code.push d (encode t)

abbrev Arc := Nat × Nat
abbrev Pending := Nat × List Nat

def arrows (d : DFA) (rev : Bool) : Array (List Arc) := Id.run do
  let mut a : Array (List Arc) := Array.replicate d.size []
  for q in [:d.size] do
    for x in [1:4] do
      let v := d.next q x
      let (i,j) := if rev then (v,q) else (q,v)
      a := a.modify i (fun l => (x,j)::l)
  return a

def smaller (A : Front) (s : List Nat) := A.any (includes s)
def insertMin (A : Front) (s : List Nat) : Front := s :: A.filter (fun t => !includes t s)
def joinMin (A B : Front) := B.foldl (fun a s =>
  if smaller a s then a else insertMin a s) A

def trap (d : DFA) (i : Nat) :=
  !d.accept i && d.next i 1 == i && d.next i 2 == i && d.next i 3 == i

def chart (d : DFA) (rev : Bool) (A : Front) : Chart := Id.run do
  let a := arrows d rev
  let mut rows : Array Front := Array.replicate d.size []
  let mut todo : Array Pending := #[]
  for i in [:d.size] do
    if !rev && trap d i then
      rows := rows.set! i [[]]
    else if (if rev then d.accept i else i == d.start) then
      let e := joinMin [] A
      rows := rows.set! i e
      for s in e do todo := todo.push (i,s)
  for k in [:2048*d.size+1] do
    if k ≥ todo.size then break
    let (i,s) := todo[k]!
    if !rows[i]!.contains s then continue
    for (x,j) in a[i]! do
      let r := (Code.advance s x).eraseDups
      let prev := rows[j]!
      if !smaller prev r then
        rows := rows.set! j (insertMin prev r)
        todo := todo.push (j,r)
  let mut B := []
  for i in [:d.size] do
    if (if rev then i == d.start else d.accept i) then
      B := joinMin B rows[i]!
  return ⟨rows,B⟩

def charts (b : Bool) : List DFA → Front → List Chart
  | [],_ => []
  | d::ds,A =>
    let c := chart d b A
    c :: charts b ds (move c.out 3)

def band (ds : List DFA) (b : Bool) (t : Task) : Band :=
  let n := encode t
  ⟨n,charts b (if b then ds.reverse else ds) [twice [n]]⟩

def rectangle (ds : List DFA) (vs : Vars) (ls : RUP.Clause)
    (b : Bool) (s : List Rule) : Evidence :=
  let cs := restrict ds vs ls
  let t := compile s false
  .box ⟨b,s,band cs b t.x,band cs b t.y,band cs b t.z⟩

end Audit592.Box.Make
