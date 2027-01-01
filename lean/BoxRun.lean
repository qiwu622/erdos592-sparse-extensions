import BoxRead

/-! 原生 CPU 入口。每次仅驻留一个产品头。成功需要完整消费二十个头和全部数据。
失败诊断无法改变返回值。 -/
open Audit592.Box Audit592.Box.Make

def explain (c : Certificate) (ds : List DFA) (D : Nat) : IO Unit := do
  if !RUP.conflict c.db c.proof then
    let mut d := c.db
    for step in c.proof do
      if !RUP.spread d (Std.HashSet.ofList step.goal) step.refs then
        IO.println s!"RUP_FAIL {d.size} {step.goal} {step.refs.take 10}"
        return
      d := d.push step.goal
    IO.println "NO_EMPTY_CLAUSE"
    return
  for i in [:c.db.size] do
    if !c.row ds D i then
      let ls := c.db[i]?.getD []
      match c.give i ls with
      | .column j vs => IO.println s!"COLUMN_FAIL {i} {j} {ls} {(vs.map (·.d.size))}"
      | .box p =>
        let t := Audit592.Coord.Mix.compile p.steps false
        let a := restrict ds c.vars ls
        IO.println s!"PLAN_FAIL {i} {p.rev} {ls} {p.steps.length}"
        IO.println s!"BANDS {checkBand p.rev a t.x p.x} {checkBand p.rev a t.y p.y} {checkBand p.rev a t.z p.z}"
      return

def oneHead (i : Nat) (h : Header) (lines : Array (List String)) : IO Unit := do
  let t ← IO.monoMsNow
  let some c := decode h lines.toList | throw (IO.userError s!"PARSE_FAIL {i}")
  let ds := bases h.1 h.2
  IO.println s!"INPUT {i} {String.intercalate " " (header h)} {c.vars.size} {c.db.size} {c.proof.length}"
  (← IO.getStdout).flush
  if !c.check ds 15 then
    explain c ds 15
    throw (IO.userError s!"CHECK_FAIL {i}")
  IO.println s!"PASSED {i} {c.vars.size} {c.db.size} {c.proof.length} {(← IO.monoMsNow)-t}ms"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "缺少输入文件")
  let file ← IO.FS.Handle.mk path .read
  let mut i := 0
  let mut chunk := #[]
  repeat
    let s ← file.getLine
    if s.isEmpty then break
    let u := tokens s
    if u.isEmpty then continue
    chunk := chunk.push u
    if u == ["fin"] then
      let some h := headers[i]? | throw (IO.userError "头数过多")
      oneHead i h chunk
      chunk := #[]
      i := i+1
  unless chunk.isEmpty && i == headers.length && i == 20 do
    throw (IO.userError s!"INCOMPLETE {i} {chunk.size}")
  IO.println s!"ALL_BOX_OK {i} D=15"
