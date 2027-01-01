import CodeScan

/-! 真实状态的弱化。读头位置不变，可以忘记历史或删去待闭游程的上界要求。 -/
namespace Audit592.Codes
open Edge

def Pending.weakens (s r : Pending) : Bool :=
  match s, r with
  | none, _ => true
  | some _, none => false
  | some xs, some ys => ys.all (fun y => xs.contains y)

theorem Pending.Sound.weaken {s r : Pending} {d : Events} {e : Edge} {i z : Nat}
    (b : Pending.Sound d e i z s) (w : Pending.weakens s r = true) : Pending.Sound d e i z r := by
  rcases b with hz | ⟨ks,eq,up⟩
  · exact .inl hz
  · subst s
    cases r with
    | none => simp [Pending.weakens] at w
    | some js =>
      refine .inr ⟨js,rfl,?_⟩
      intro k hk
      exact up k (List.contains_iff_mem.mp (List.all_eq_true.mp w k hk))

def State.weakens (s r : State) : Bool :=
  decide (s.pos = r.pos) && everyEdge (fun e => Pending.weakens (s.slots.get e) (r.slots.get e)) &&
    r.hist.all (fun rec => s.hist.any (fun old => decide (old = rec)))

theorem State.Sound.weaken {s r : State} {t : Template} {d : Events} {z : Nat}
    (b : s.Sound t d z) (w : s.weakens r = true) : r.Sound t d z := by
  simp only [State.weakens, Bool.and_eq_true, decide_eq_true_eq, everyEdge_iff, List.all_eq_true,
    List.any_eq_true] at w
  obtain ⟨⟨pos,pending⟩,hist⟩ := w
  refine ⟨pos ▸ b.frame, ?_, fun k hk => ?_⟩
  · intro e
    exact pos ▸ (b.pending e).weaken (pending e)
  · obtain ⟨old,ho,rfl⟩ := hist k hk
    exact b.history _ ho

theorem Dead.weaken {s r : State} {t : Template} {cs : List Comparison}
    (h : Dead t cs r) (w : s.weakens r = true) : Dead t cs s :=
  fun d z tracks pr b => h d z tracks pr (b.weaken w)

def Cursor.noTouch (p : Cursor) : Bool :=
  everyEdge (fun e => decide (p.actor (p.other e) ≠ p.actor e))

theorem Dead.noTouch {s : State} {t : Template} {cs : List Comparison}
    (go : s.final t = false) (none : s.pos.noTouch = true) : Dead t cs s := by
  intro d z h _ b
  obtain ⟨a,k⟩ := b.frame.tick h (by rw [← State.final_iff,go]; decide)
  have neq : s.pos.actor (s.pos.other a.edge) ≠ s.pos.actor a.edge :=
    of_decide_eq_true (everyEdge_iff.mp none a.edge)
  exact neq k.contact

end Audit592.Codes
#print axioms Audit592.Codes.State.Sound.weaken
#print axioms Audit592.Codes.Dead.noTouch
