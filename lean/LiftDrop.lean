import LiftFuel

/-! 一个非空偶长块在固定任务上的转移除自环外严格降秩。 -/
namespace Audit592.Coord.Lift
open Mix Tensor Power
variable {t u : Task} {p n : Nat} {f : Bool} {w : Word} {d : Block}

theorem run_drop (e : w.length % 2 = 0) (h : u ∈ follow (.run d t) w) :
    gauge w u < fuel t + 2 := by
  rcases run h with rfl|a
  · simp [gauge,idempotent e]
  have := Nat.le_trans (upper e _) a
  omega

theorem rest_drop (e : w.length % 2 = 0) (l : w ≠ []) (a : n ≠ 0)
    (h : u ∈ follow (.rest n) w) : gauge w u < fuel (.rest n) := by
  rw [Power.rest h]
  change (n-w.length+1)/2 < (n+1)/2
  have : w.length ≠ 0 := fun b => l (List.length_eq_zero_iff.mp b)
  omega

theorem inner (l : w ≠ []) (h : u ∈ follow (.peek p f t) w) : u ∈ follow t w := by
  cases w with
  | nil => contradiction
  | cons x w =>
    rw [follow,derive] at h
    split at h
    · exact h
    contradiction

theorem peek_drop (e : w.length % 2 = 0) (l : w ≠ [])
    (h : u ∈ follow (.peek p f t) w) : gauge w u < fuel (.peek p f t) := by
  have m := inner l h
  rw [fuel]
  by_cases i : 0 < extra t
  · have := Nat.le_trans (upper e _) (path m)
    omega
  cases t with
  | run d t =>
    have a := run_drop e m
    simp only [extra,fuel]
    split <;> omega
  | rest n =>
    cases n with
    | zero => exact (i (by decide)).elim
    | succ n => simpa [extra] using rest_drop e l (Nat.succ_ne_zero _) m
  | _ => exact (i (by simp [extra])).elim

theorem fall (e : w.length % 2 = 0) (h : u ∈ follow t w) :
    u = t ∨ gauge w u < gauge w t := by
  by_cases l : w = []
  · subst w; exact .inl (List.mem_singleton.mp h)
  cases t with
  | run d t =>
    by_cases z : spin w d = d
    · rcases run h with rfl|a
      · exact .inl (congrArg (fun k => Task.run k t) z)
      right
      have := Nat.le_trans (upper e _) a
      have eq : gauge w (.run d t) = fuel t + 1 := by simp [gauge,z]
      rw [eq]; omega
    right
    simpa only [gauge,z,↓reduceIte] using run_drop e h
  | rest n =>
    by_cases i : n = 0
    · subst n; exact .inl (by rw [Power.rest h,Nat.zero_sub])
    exact .inr (rest_drop e l i h)
  | peek p f t => exact .inr (peek_drop e l h)
  | pop j t =>
    cases w with
    | nil => contradiction
    | cons x w =>
      obtain ⟨v,m,q⟩ := List.mem_flatMap.mp h
      rw [derive] at m
      split at m
      · obtain rfl := List.mem_singleton.mp m
        exact .inr (Nat.lt_succ_of_le (Nat.le_trans (upper e _) (path q)))
      contradiction
  | empty =>
    cases w with
    | nil => contradiction
    | cons x w => simp [follow,derive] at h
  | side =>
    cases w with
    | nil => contradiction
    | cons x w =>
      cases w with
      | nil => contradiction
      | cons y w =>
        simp only [follow,derive] at h
        split at h <;> simp [derive] at h

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.fall
