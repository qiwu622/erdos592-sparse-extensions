import LiftDrop

/-!
编译 n 条指令后，两条侧带至多有 n 格。
主带开始时至多有 n+1 格，但两枚自由符号把这一格消掉。
-/
namespace Audit592.Coord.Lift
open Mix Mix.Inverse Tensor Power
variable {t u : Task} {d : Block} {w s : Word} {n : Nat}
  {rs : List Rule} {f : Bool}

theorem sizes (rs : List Rule) (f : Bool) :
    let c := compile rs f
    fuel c.x ≤ rs.length + 1 ∧ extra c.x = 0 ∧
      fuel c.y ≤ rs.length ∧ fuel c.z ≤ rs.length := by
  induction rs generalizing f with
  | nil => exact ⟨Nat.le_refl _,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons j rs ih =>
    obtain ⟨a,b,c,h⟩ := ih j.out
    have g : full (j.start f) = false := by simp [full,Rule.start]
    simp only [compile,List.length_cons]
    split <;> simp [fuel,b] <;> simp [extra,g] <;> omega

def Ready (n : Nat) (t : Task) := ∀ u ∈ follow t [4,4], fuel u ≤ n

theorem ready (l : fuel t ≤ n) : Ready n t := fun _ h => Nat.le_trans (path h) l

theorem first (j : Rule) (b : Bounded j) (l : fuel t ≤ n) :
    Ready (n+1) (.run (j.start f) t) := by
  intro u h
  rcases run h with rfl|a
  · have eq : full (spin [4,4] (j.start f)) = true := by
      change full (((j.start f).next 4).next 4) = true
      rw [spin_pair]
      simp [full,Rule.start,b.1.2,b.2.2]
    simp [fuel,eq,l]
  omega

theorem start (b : ∀ j ∈ rs, Bounded j) (f : Bool) :
    let c := compile rs f
    Ready rs.length c.x ∧ Ready rs.length c.y ∧ Ready rs.length c.z := by
  refine ⟨?_,ready (sizes rs f).2.2.1,ready (sizes rs f).2.2.2⟩
  cases rs with
  | nil =>
    intro u h
    rw [Power.rest h]
    exact Nat.le_refl _
  | cons j rs =>
    simp only [compile,List.length_cons]
    split <;> exact first j (b _ List.mem_cons_self) (sizes rs j.out).2.2.1

theorem Ready.after (a : Ready n t) (s : Word) (h : u ∈ follow t ([4,4] ++ s)) :
    fuel u ≤ n := by
  obtain ⟨v,p,q⟩ := (join _ _ _ _).mp h
  exact Nat.le_trans (path q) (a _ p)

/-- 末端至少剩两格。此时零秩只可能是无最低长度限制的尾任务。 -/
theorem bottom (z : gauge w t = 0) (h : Reads t (s ++ [4,4])) : t = .rest 0 := by
  cases t with
  | empty =>
    have e := congrArg List.length (show s ++ [4,4] = [] from h)
    simp at e
  | side =>
    have e := congrArg List.length (show s ++ [4,4] = [4] from h)
    simp at e
  | rest n =>
    change (n+1)/2 = 0 at z
    congr 1
    omega
  | pop j t => exact (Nat.succ_ne_zero _ z).elim
  | peek p g t =>
    change fuel t + extra t = 0 at z
    cases t with
    | rest n => cases n <;> simp [fuel,extra] at z <;> omega
    | run d t => simp only [fuel,extra] at z; split at z <;> omega
    | _ => simp [extra] at z
  | run d t =>
    simp only [gauge] at z
    split at z <;> omega

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.start
#print axioms Audit592.Coord.Lift.bottom
