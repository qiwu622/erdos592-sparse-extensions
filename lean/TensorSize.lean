import TensorStamp

/-! 说明有限性的一个显式上界。允许重复任务，故不涉及最小自动机的断言。 -/
namespace Audit592.Coord.Tensor
open Mix

theorem flat_size {α β : Type} (v : List α) (f : α → List β) (n : Nat)
    (h : ∀ a, (f a).length = n) : (v.flatMap f).length = v.length * n := by
  induction v with
  | nil => simp
  | cons a v ih => simp [ih,h,Nat.succ_mul,Nat.add_comm]

theorem blocks_size : blocks.length = 512 := by
  unfold blocks
  rw [flat_size _ _ 256]
  · rfl
  intro s
  rw [flat_size _ _ 128]
  · rfl
  intro o
  rw [flat_size _ _ 32]
  · rfl
  intro p
  rw [flat_size _ _ 8]
  · rfl
  intro q
  rw [flat_size _ _ 4]
  · rfl
  intro f
  rw [flat_size _ _ 2]
  · rfl
  intro u
  rw [List.length_map]
  rfl

theorem shell_size (t : Task) : (shell t).length = 524 := by
  simp only [shell,List.length_append,List.length_map,blocks_size]
  rfl

theorem pool_size (k : Nat) : (pool k).length = 5 * 525 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pool,List.length_append,flat_size _ shell 524 shell_size,ih,Nat.pow_succ,← Nat.mul_assoc]
    omega

theorem bound (k : Nat) (x : Word) : stamp k x < 2 ^ ((5 * 525 ^ k) ^ 2) := by
  rw [← pool_size]
  exact finite k x
end Audit592.Coord.Tensor
#print axioms Audit592.Coord.Tensor.bound
