import CodeWeakening

/-! 逆序有限证书。接受一层只依赖 Lean 重算的后继和已证明不可达的两层。 -/
namespace Audit592.Codes

structure ScanRow where
  state : State
  nextOne : Nat
  nextTwo : Nat

/-- 证书以 1 开始编号，0 表示没有引用。 -/
def scanTarget (rows : List ScanRow) : Nat → Option State
  | 0 => none
  | n+1 => (rows[n]?).map ScanRow.state

def State.trivialDead (t : Template) (s : State) : Bool :=
  !s.final t && s.pos.noTouch

def ScanRow.accepts (t : Template) (row : ScanRow) (near far : List ScanRow) (r : State) : Bool :=
  r.trivialDead t ||
  let goal :=
    if r.pos.sum == row.state.pos.sum+1 then scanTarget near row.nextOne
    else if r.pos.sum == row.state.pos.sum+2 then scanTarget far row.nextTwo else none
  goal.any r.weakens

def ScanRow.check (t : Template) (cs : List Comparison) (near far : List ScanRow) (row : ScanRow) : Bool :=
  !row.state.final t && (row.state.children t cs).all (row.accepts t near far)

def ScanLayer (t : Template) (cs : List Comparison) (rows : List ScanRow) : Prop :=
  ∀ row ∈ rows, Dead t cs row.state

variable {t : Template} {cs : List Comparison}

theorem ScanLayer.nil : ScanLayer t cs [] := by simp [ScanLayer]

theorem ScanLayer.target {rows : List ScanRow} (h : ScanLayer t cs rows)
    {k : Nat} {s : State} (e : scanTarget rows k = some s) : Dead t cs s := by
  cases k with
  | zero => simp [scanTarget] at e
  | succ k =>
    cases m : rows[k]? with
    | none => simp [scanTarget,m] at e
    | some row =>
      simp only [scanTarget,m,Option.map_some,Option.some.injEq] at e
      rw [←e]
      exact h _ (List.mem_of_getElem? m)

theorem Dead.of_trivial {s : State} (h : s.trivialDead t = true) : Dead t cs s := by
  simp only [State.trivialDead,Bool.and_eq_true,Bool.not_eq_true'] at h
  exact Dead.noTouch h.1 h.2

theorem ScanRow.dead {near far : List ScanRow} {row : ScanRow}
    (hn : ScanLayer t cs near) (hf : ScanLayer t cs far)
    (ok : row.check t cs near far = true) : Dead t cs row.state := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at ok
  apply Dead.of_children ok.1
  intro r m
  have a := ok.2 r m
  unfold accepts at a
  simp only [Bool.or_eq_true] at a
  rcases a with stop | follow
  · exact Dead.of_trivial stop
  · split at follow
    · cases e : scanTarget near row.nextOne with
      | none => simp [e] at follow
      | some s => exact (hn.target e).weaken (by simpa [e] using follow)
    · split at follow
      · cases e : scanTarget far row.nextTwo with
        | none => simp [e] at follow
        | some s => exact (hf.target e).weaken (by simpa [e] using follow)
      · contradiction

theorem ScanLayer.of_check {near far rows : List ScanRow}
    (hn : ScanLayer t cs near) (hf : ScanLayer t cs far)
    (ok : rows.all (ScanRow.check t cs near far) = true) : ScanLayer t cs rows :=
  fun row m => ScanRow.dead hn hf (List.all_eq_true.mp ok row m)

theorem ScanLayer.append {l r : List ScanRow} (hl : ScanLayer t cs l) (hr : ScanLayer t cs r) :
    ScanLayer t cs (l ++ r) := fun row m => (List.mem_append.mp m).elim (hl row) (hr row)

end Audit592.Codes
#print axioms Audit592.Codes.ScanLayer.of_check

