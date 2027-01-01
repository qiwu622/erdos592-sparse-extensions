import LiftStay

/-! 一串块的两个最大值相同，块内次序与块长可以不同。
找到一次自环后，可以吃掉任意不越界的中段以及为对齐而多出的一份原串。 -/
namespace Audit592.Coord.Lift
open Mix Tensor Power Corner
variable {t : Task} {s z : Pairs} {a b n k : Nat}

theorem free {w : Word} (h : Range w) : .rest 0 ∈ follow (.rest 0) w := by
  induction w with
  | nil => exact List.mem_singleton_self _
  | cons x w ih =>
    obtain ⟨g,l⟩ := List.forall_mem_cons.mp h
    exact List.mem_flatMap.mpr ⟨.rest 0,by simp [derive,g],ih l⟩

theorem loop (p : Roof a b s) (q : Below a b z) (h : t ∈ follow t (flat s)) :
    t ∈ follow t (flat z) := by
  have ne := p.nonempty
  cases t with
  | run d t => exact run_loop p q h
  | rest n =>
    have i := Task.rest.inj (Power.rest h)
    have : (flat s).length ≠ 0 := fun e => ne (List.length_eq_zero_iff.mp e)
    have e : n = 0 := by omega
    subst n
    exact free q.range
  | peek j g t => exact False.elim (Nat.lt_irrefl _ (peek_drop (even s) ne h))
  | _ =>
    generalize flat s = w at h ne
    cases w with
    | nil => contradiction
    | cons x w =>
      obtain ⟨v,m,l⟩ := List.mem_flatMap.mp h
      first
      | contradiction
      | rw [derive] at m
        split at m
        · obtain rfl := List.mem_singleton.mp m
          have j := Power.bound l
          simp [mass] at j <;> omega
        contradiction

inductive Band (a b : Nat) : Nat → Pairs → Prop where
  | nil : Band a b 0 []
  | cons {n : Nat} {s p : Pairs} : Roof a b s → Band a b n p → Band a b (n+1) (s++p)

theorem Band.bounded (p : Band a b n s) : Below a b s := by
  induction p with
  | nil => exact ⟨by simp [Bounds],by simp [Cap],by simp [LastCap]⟩
  | cons r _ ih => exact r.toBelow.append ih

theorem Band.double (p : Band a b n s) (q : Below a b z)
    (l : gauge [a,b] t ≤ n) (r : Word)
    (h : Reads t (flat s ++ (r++[4,4]))) :
    Reads t (flat (s++z) ++ (flat s ++ (r++[4,4]))) := by
  induction p generalizing t z with
  | nil =>
    simp only [flat,List.nil_append] at h ⊢
    obtain rfl := bottom (Nat.eq_zero_of_le_zero l) h
    exact (Power.append _ _ _).mpr ⟨_,free q.range,h⟩
  | @cons n s p top rest ih =>
    have g := h
    rw [flat_app,List.append_assoc,Power.append] at g
    obtain ⟨v,i,m⟩ := g
    have y := fall (even s) i
    rw [top.gauge_eq,top.gauge_eq] at y
    rcases y with rfl|d
    · exact (Power.append _ _ _).mpr
        ⟨_,loop top ((top.toBelow.append rest.bounded).append q) i,h⟩
    have c := ih (q.append top.toBelow) (by omega) m
    have j := (Power.append _ _ _).mpr ⟨_,i,c⟩
    simpa only [flat_app,List.append_assoc] using j

theorem Band.expansion (p : Band a b n s) (q : Below a b z) (l : k ≤ n)
    (u r : Word) : Extends k (u ++ flat s ++ r) (u ++ flat (s++z++s) ++ r) := by
  intro t g h
  rw [restore,Power.append] at h ⊢
  obtain ⟨v,m,i⟩ := h
  refine ⟨_,m,?_⟩
  rw [flat_app,List.append_assoc]
  exact p.double q (Nat.le_trans (upper (w:=[a,b]) (by simp) _) (Nat.le_trans (g.after _ m) l)) r i

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.Band.expansion
