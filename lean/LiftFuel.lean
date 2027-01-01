import PowerPump

/-!
用实际消费计算指令的秩。peek 紧接 run 时与该段分享两格，
紧接尚需读字的 rest 时不多收一格。达标位全满的段只剩一格。
-/
namespace Audit592.Coord.Lift
open Mix Tensor Power
variable {t u : Task} {x : Nat} {w : Word} {d : Block}

def full (d : Block) : Bool := !d.first && d.u && d.v

def extra : Task → Nat
  | .run d _ => if full d then 1 else 0
  | .rest (_+1) => 0
  | _ => 1

def fuel : Task → Nat
  | .empty | .side => 0
  | .rest n => (n+1)/2
  | .pop _ t => fuel t + 1
  | .peek _ _ t => fuel t + extra t
  | .run d t => fuel t + if full d then 1 else 2

def gauge (w : Word) : Task → Nat
  | .run d t => fuel t + if spin w d = d then 1 else 2
  | t => fuel t

theorem full_step (h : full d) : full (d.next x) := by
  simp [full,Block.next,Block.hit] at h ⊢
  exact ⟨h.2,Or.inl h.1.2⟩

theorem fixed (h : full d) (e : w.length % 2 = 0) : spin w d = d := by
  obtain ⟨a,b,s⟩ := spin_spec e
  rw [s]
  cases d
  simp [full] at h
  simp [h.1.1,h.1.2,h.2]

theorem upper (e : w.length % 2 = 0) (t : Task) : gauge w t ≤ fuel t := by
  cases t with
  | run d t =>
    by_cases h : full d
    · simp [gauge,fuel,h,fixed h e]
    simp [gauge,fuel,h]
    split <;> omega
  | _ => exact Nat.le_refl _

theorem step (h : u ∈ derive x t) : fuel u ≤ fuel t := by
  induction t with
  | empty => contradiction
  | side =>
    rw [derive] at h
    split at h
    · rw [List.mem_singleton.mp h]; decide
    contradiction
  | rest n =>
    rw [derive] at h
    split at h
    · rw [List.mem_singleton.mp h,fuel,fuel]; omega
    contradiction
  | pop p t _ =>
    rw [derive] at h
    split at h
    · rw [List.mem_singleton.mp h,fuel]; omega
    contradiction
  | peek p b t ih =>
    rw [derive] at h
    split at h
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    contradiction
  | run d t _ =>
    have c : fuel (.run (d.next x) t) ≤ fuel (.run d t) := by
      by_cases a : full d
      · simp [fuel,a,full_step (x:=x) a]
      simp [fuel,a]; split <;> omega
    rw [derive] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl|m
        · exact Nat.le_add_right _ _
        rw [List.mem_singleton.mp m]; exact c
      rw [List.mem_singleton.mp h]; exact c
    contradiction

theorem path (h : u ∈ follow t w) : fuel u ≤ fuel t := by
  induction w generalizing t with
  | nil => rw [List.mem_singleton.mp h]; exact Nat.le_refl _
  | cons x w ih =>
    obtain ⟨v,m,l⟩ := List.mem_flatMap.mp h
    exact Nat.le_trans (ih l) (step m)

theorem run (h : u ∈ follow (.run d t) w) :
    u = .run (spin w d) t ∨ fuel u ≤ fuel t := by
  induction w generalizing d with
  | nil => exact .inl (List.mem_singleton.mp h)
  | cons x w ih =>
    obtain ⟨v,e,m⟩ := List.mem_flatMap.mp h
    rw [derive] at e
    split at e
    · split at e
      · rcases List.mem_cons.mp e with rfl|a
        · exact .inr (path m)
        rw [List.mem_singleton.mp a] at m
        exact ih m
      rw [List.mem_singleton.mp e] at m
      exact ih m
    contradiction

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.upper
#print axioms Audit592.Coord.Lift.run
