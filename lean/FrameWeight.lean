import LiftOverlap

/-!
按两格一起观察任务。每条 run 为首格豁免、两个未达标位和退出各留一个单位。
若下一段已有首格豁免，peek 与它共用一个单位。这个权重不取决于输入的最大值。
-/
namespace Audit592.Coord.Frame
open Mix Tensor
variable {t u : Task} {x y : Nat} {d : Block} {w : Word}

def fee : Task → Nat
  | .run d _ => (!d.first).toNat
  | _ => 1

def weight : Task → Nat
  | .empty | .side => 0
  | .rest n => (n+1)/2
  | .pop _ t => weight t + 1
  | .peek _ _ t => weight t + fee t
  | .run d t => weight t + 1 + d.first.toNat + (!d.u).toNat + (!d.v).toNat

theorem next_le (d : Block) (x : Nat) (t : Task) :
    weight (.run (d.next x) t) ≤ weight (.run d t) := by
  simp only [weight,Block.next,Block.hit,Bool.toNat_false]
  cases d.u <;> cases decide (d.p ≤ x) <;> simp only [Bool.or_true,Bool.or_false,
    Bool.not_true,Bool.not_false,Bool.toNat_true,
    Bool.toNat_false] <;> omega

theorem step (h : u ∈ derive x t) : weight u ≤ weight t := by
  induction t with
  | empty => contradiction
  | side | rest | pop =>
    rw [derive] at h
    split at h
    · rw [List.mem_singleton.mp h] <;> simp only [weight] <;> omega
    contradiction
  | peek p f t ih =>
    rw [derive] at h
    split at h
    · exact Nat.le_trans (ih h) (Nat.le_add_right _ _)
    contradiction
  | run d t _ =>
    have l := next_le d x t
    rw [derive] at h
    split at h
    · split at h
      · rcases List.mem_cons.mp h with rfl|m
        · rw [weight]; omega
        rw [List.mem_singleton.mp m]; exact l
      rw [List.mem_singleton.mp h]; exact l
    contradiction

theorem path (m : u ∈ follow t w) : weight u ≤ weight t := by
  induction w generalizing t with
  | nil => rw [List.mem_singleton.mp m]; exact Nat.le_refl _
  | cons x w ih =>
    obtain ⟨v,g,l⟩ := List.mem_flatMap.mp m
    exact Nat.le_trans (ih l) (step g)

theorem segment (m : u ∈ follow (.run d t) w) :
    u = .run (Power.spin w d) t ∨ weight u ≤ weight t := by
  induction w generalizing d with
  | nil => exact .inl (List.mem_singleton.mp m)
  | cons x w ih =>
    obtain ⟨v,g,l⟩ := List.mem_flatMap.mp m
    rw [derive] at g
    split at g
    · split at g
      · rcases List.mem_cons.mp g with rfl|g
        · exact .inr (path l)
        rw [List.mem_singleton.mp g] at l
        exact ih l
      rw [List.mem_singleton.mp g] at l
      exact ih l
    contradiction

theorem growBit (a b : Bool) :
    (!(a || b)).toNat ≤ (!a).toNat ∧
    ((!(a || b)).toNat = (!a).toNat → (a || b) = a) := by
  cases a <;> cases b <;> decide

theorem run_pair (m : u ∈ follow (.run d t) [x,y]) :
    u = .run d t ∨ weight u < weight (.run d t) := by
  rcases segment m with rfl|g
  · by_cases l : weight (.run (Power.spin [x,y] d) t) < weight (.run d t)
    · exact .inr l
    have a := growBit d.u (decide (d.p ≤ x))
    have b := growBit d.v (decide (d.q ≤ y))
    simp only [Power.spin,List.foldl_cons,List.foldl_nil,Power.spin_pair,
      weight,Bool.toNat_false] at l ⊢
    have z : d.first = false := by
      cases e : d.first with
      | false => rfl
      | true => simp only [e,Bool.toNat_true] at l; omega
    rw [a.2 (by omega),b.2 (by omega),← z]
    exact .inl rfl
  right
  rw [weight]
  omega

end Audit592.Coord.Frame
#print axioms Audit592.Coord.Frame.run_pair
