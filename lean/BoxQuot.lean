import BoxClause

/-! 单列证书生成器。广度优先收集状态对，再按终态与三个目标类反复细分。
不需要相信最小化器。Link.check 会逐行重算终态蕴含和后继。 -/
namespace Audit592.Box.Make

structure State where
  yes : Bool
  x : Nat
  y : Nat
  z : Nat
  deriving Inhabited, BEq, Hashable

def machine (rows : Array State) (init : Nat := 0) : DFA :=
  ⟨rows.size, init, fun q => rows[q]!.yes, fun q i =>
    let t := rows[q]!
    if i=1 then t.x else if i=2 then t.y else t.z⟩

abbrev Pair := Nat × Nat
structure Pool where
  pairs : Array Pair
  ids : Std.HashMap Pair Nat

def Pool.discover (u : Pool) (p : Pair) : Nat × Pool :=
  match u.ids[p]? with
  | some i => (i,u)
  | none =>
    let i := u.pairs.size
    (i,⟨u.pairs.push p,u.ids.insert p i⟩)

def product (a b : DFA) (sign : Bool) : Array Pair × Array State := Id.run do
  let mut p := (Pool.discover ⟨#[],{}⟩ (a.start,b.start)).2
  let mut rows := #[]
  for i in [:a.size*b.size+1] do
    if i ≥ p.pairs.size then break
    let (j,k) := p.pairs[i]!
    let (x,t) := p.discover (a.next j 1,b.next k 1)
    let (y,t) := t.discover (a.next j 2,b.next k 2)
    let (z,t) := t.discover (a.next j 3,b.next k 3)
    p := t
    rows := rows.push (⟨a.accept j && b.accept k == sign,x,y,z⟩ : State)
  return (p.pairs,rows)

def quotient (r : Array State) : Array Nat × Array State := Id.run do
  let mut classes := r.map (fun s => s.yes.toNat)
  let mut out := #[]
  for _ in [:r.size+1] do
    let mut idx : Std.HashMap State Nat := {}
    let mut part := #[]
    out := #[]
    for s in r do
      let t : State := ⟨s.yes,classes[s.x]!,classes[s.y]!,classes[s.z]!⟩
      match idx[t]? with
      | some k => part := part.push k
      | none =>
        idx := idx.insert t out.size
        part := part.push out.size
        out := out.push t
    if classes == part then break
    classes := part
  return (classes,out)

def merge (a b : DFA) (s : Bool) : Link := Id.run do
  let (pairs,states) := product a b s
  let (cs,rs) := quotient states
  let mut rows := #[]
  for i in [:states.size] do
    let (j,k) := pairs[i]!
    let t := states[i]!
    rows := rows.push (⟨j,k,cs[i]!,t.x,t.y,t.z⟩ : Row)
  return ⟨machine rs,rows⟩

def links (vs : Vars) : DFA → RUP.Clause → List Link
  | _, [] => []
  | a, l::ls =>
    let v := merge a (atom vs (var l)).d (sign l)
    v :: links vs v.d ls

def single (ds : List DFA) (vs : Vars) (ls : RUP.Clause) : Evidence :=
  let j := (atom vs (var (ls.headD 0))).col
  .column j (links vs (ds[j]?.getD noneD) ls)

end Audit592.Box.Make
