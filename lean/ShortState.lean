import ShortSize
import TensorExact

/-! 一个后缀只记录哪些任务可以读完它。相同的状态可以向左拼接任意公共词。
三条带分别保留这个状态，就能同时保留预算内所有精确换对数。 -/
namespace Audit592.Coord.Short
open Mix Mix.Inverse Tensor Threshold Corner
variable {u v x x' y y' z z' : Word} {k n D : Nat}

theorem prepend (h : state k u = state k v) (w : Word) :
    state k (w++u) = state k (w++v) := by
  induction w with
  | nil => exact h
  | cons a w ih =>
    apply state_iff.mpr
    intro t ht
    rw [List.cons_append,List.cons_append,derive_iff,derive_iff]
    exact exists_congr fun j => and_congr_right fun e =>
      state_iff.mp ih j (closed ht e)

def code (k : Nat) (w : Word) := state k (w++[4,4])

theorem padded (h : code k u = code k v) : state k (pad u) = state k (pad v) := by
  unfold pad
  rw [List.append_assoc,List.append_assoc]
  exact prepend h _

theorem program (l : n ≤ k) (a : code k x = code k x')
    (b : code k y = code k y') (c : code k z = code k z') :
    Program false (pad x) (pad y) (pad z) n ↔
    Program false (pad x') (pad y') (pad z') n := by
  refine exists_congr fun s => and_congr_right fun len => and_congr_right fun h => ?_
  obtain ⟨i,j,r⟩ := compiled h false
  have sz : s.length ≤ k := len.symm ▸ l
  exact and_congr (state_iff.mp (padded a) _ (mono i sz))
    (and_congr (state_iff.mp (padded b) _ (mono j sz))
      (state_iff.mp (padded c) _ (mono r sz)))

theorem exactTurns (l : n ≤ k) (a : code k x = code k x')
    (b : code k y = code k y') (c : code k z = code k z')
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (hx' : WordOK x') (hy' : WordOK y') (hz' : WordOK z') :
    At x y z n ↔ At x' y' z' n := by
  rw [parse_iff hx hy hz,parse_iff hx' hy' hz']
  exact program l a b c

theorem budget (l : D+1 ≤ k) (a : code k x = code k x')
    (b : code k y = code k y') (c : code k z = code k z')
    (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (hx' : WordOK x') (hy' : WordOK y') (hz' : WordOK z') :
    JointPlay x y z D ↔ JointPlay x' y' z' D := by
  rw [joint_iff,joint_iff]
  exact exists_congr fun _ => and_congr_right fun m =>
    exactTurns (Nat.le_trans m l) a b c hx hy hz hx' hy' hz'

theorem solo (l : D+1 ≤ k) (h : code k x = code k y)
    (hx : WordOK x) (hy : WordOK y) : Solo x D ↔ Solo y D :=
  (equal_iff hx).symm.trans ((budget l h h h hx hx hx hy hy hy).trans (equal_iff hy))

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.budget
#print axioms Audit592.Coord.Short.solo
