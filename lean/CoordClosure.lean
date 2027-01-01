import CoordBudget

/-! 全高度闭包。表项只提供预算下界和后继索引，不信任生成器的转移计算。 -/
namespace Audit592.Coord

structure Entry where
  state : State
  gap : Nat
  refs : Nat

def entryKey (e : Entry) (i h : Nat) := (e.refs >>> (20 * (3*i+h-1))) % 1048576

def covers (rows : Array Entry) (k : Nat) (s : State) (d : Nat) : Bool :=
  match rows[k]? with
  | none => false
  | some e => decide (e.state = s) && e.gap ≤ d

def edgeOK (t : List Nat) (b : Nat) (rows : Array Entry) (e : Entry) (i h : Nat) : Bool :=
  match next t e.state i h with
  | none => true
  | some r =>
    let d := e.gap + (r.level-e.state.level-1)
    b < d || covers rows (entryKey e i h) r d

def entryOK (t : List Nat) (b : Nat) (rows : Array Entry) (e : Entry) : Bool :=
  !e.state.complete t && [0,1,2].all fun i => [1,2,3].all (edgeOK t b rows e i)

def closed (t : List Nat) (b : Nat) (rows : Array Entry) : Bool :=
  covers rows 0 start 0 && rows.toList.all (entryOK t b rows)

theorem lookup_sound {rows : Array Entry} {k d : Nat} {s : State}
    (h : covers rows k s d = true) :
    ∃ e ∈ rows.toList, e.state = s ∧ e.gap ≤ d := by
  unfold covers at h
  split at h
  · contradiction
  · rename_i e he
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨e,List.mem_of_getElem? (by simpa using he : rows.toList[k]? = some e),h⟩

theorem closed_reach {t : List Nat} {b n : Nat} {rows : Array Entry} {s : State}
    (cl : closed t b rows = true) (w : Walk t s n) (bd : s.level - n ≤ b) :
    ∃ e ∈ rows.toList, e.state = s ∧ e.gap ≤ s.level - n := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true] at cl
  induction w with
  | start => exact lookup_sound cl.1
  | @step s r n i h walk tr ih =>
    have eq := next_gap walk tr
    obtain ⟨e,mem,es,low⟩ := ih (by omega)
    have test := cl.2 e mem
    obtain ⟨hi,_,hl,hu,_⟩ := next_parts tr
    simp only [entryOK,Bool.and_eq_true,List.all_eq_true] at test
    have test' := test.2 i (by simp; omega) h (by simp; omega)
    simp only [edgeOK,es,tr,Bool.or_eq_true,decide_eq_true_eq] at test'
    rcases test' with bad|follow
    · omega
    · obtain ⟨f,mf,ef,gf⟩ := lookup_sound follow
      exact ⟨f,mf,ef,by omega⟩

theorem closed_bound {w : List Nat} {b : Nat} {rows : Array Entry}
    (cl : closed (pad w) b rows = true) {xs : List Move} (v : valid w xs = true) :
    xs.length + b < 3 * (pad w).length ∧ b - 2 ≤ cost w xs := by
  obtain ⟨walk,fin⟩ := valid_walk v
  have lev := State.complete_level fin
  have gt : b < (snapshot (pad w) xs).level - xs.length := by
    apply Nat.lt_of_not_ge
    intro bd
    obtain ⟨e,m,es,_⟩ := closed_reach cl walk bd
    simp only [closed,Bool.and_eq_true,List.all_eq_true] at cl
    have test := cl.2 e m
    simp [entryOK,es,fin] at test
  unfold cost
  omega

#print axioms closed_bound
end Audit592.Coord
