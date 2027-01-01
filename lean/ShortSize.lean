import ShortClosed

/-! 计数包括重复行。只需保留后缀上的接受位，不必为每个因子存整张转移矩阵。 -/
namespace Audit592.Coord.Short
open Mix Tensor

def b (k : Nat) := (layer k).passive.length
def a (k : Nat) (f : Bool) := ((layer k).active f).length

theorem starts_size (f : Bool) : (starts f).length = 64 := by
  simp only [starts,flags,levels,List.flatMap_cons,List.flatMap_nil,List.length_append,
    List.length_map,List.length_cons,List.length_nil]

theorem runs_size (bs : List Block) (us : List Task) :
    (runs bs us).length = us.length * bs.length :=
  flat_size _ _ _ (fun _ => by rw [List.length_map])

theorem look_size (f : Bool) (us : List Task) :
    (look f us).length = us.length * 4 := flat_size _ _ _ (fun _ => by rw [List.length_map]; rfl)

theorem take_size (us : List Task) :
    (takeOne us).length = us.length * 4 := flat_size _ _ _ (fun _ => by rw [List.length_map]; rfl)

theorem active_size (k : Nat) (f : Bool) : a (k+1) f = 1 + 64 * b k := by
  simp only [a,layer,List.length_cons,runs_size,starts_size,b]
  omega

theorem passive_size (k : Nat) : b (k+1) = 1 + 4*b k + 4*a k false + 4*a k true := by
  simp only [b,layer,List.length_cons,List.length_append,take_size,look_size,a]
  omega

theorem recurrence (k : Nat) : b (k+2) = 9 + 4*b (k+1) + 512*b k := by
  rw [passive_size (k+1),active_size,active_size]
  omega

theorem pair_bound (k : Nat) : b k ≤ 25^k ∧ b (k+1) ≤ 25^(k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    obtain ⟨p,q⟩ := ih
    have h : 0 < (25:Nat)^k := Nat.pow_pos (by decide)
    rw [Nat.pow_succ] at q
    rw [recurrence,Nat.pow_succ,Nat.pow_succ]
    omega

theorem task_step (k : Nat) :
    (tasks (k+1)).length = (tasks k).length + b (k+1) + b k * 512 := by
  rw [tasks,List.length_append,List.length_append,runs_size,blocks_size]
  rfl

theorem tasks_bound (k : Nat) : (tasks k).length ≤ 23 * 25 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨p,q⟩ := pair_bound k
    rw [Nat.pow_succ] at q
    rw [task_step,Nat.pow_succ]
    omega

def accepts (w : Word) (t : Task) := (follow t w).any nullable
def state (k : Nat) (w : Word) := encode (accepts w) (tasks k)
def limit (k : Nat) := 2 ^ (tasks k).length

theorem limit_le (k : Nat) : limit k ≤ 2 ^ (23 * 25 ^ k) :=
  Nat.pow_le_pow_right (by decide) (tasks_bound k)

theorem state_lt (k : Nat) (w : Word) : state k w < limit k := encode_lt _ _

theorem accepts_iff (w : Word) (t : Task) : accepts w t = true ↔ Reads t w :=
  List.any_eq_true.trans (accept t w).symm

theorem state_iff {x y : Word} {k : Nat} :
    state k x = state k y ↔ ∀ t ∈ tasks k, Reads t x ↔ Reads t y := by
  rw [state,state,encode_iff]
  constructor
  · intro h t m
    rw [← accepts_iff,← accepts_iff,h t m]
  intro h t m
  rw [Bool.eq_iff_iff,accepts_iff,accepts_iff]
  exact h t m

end Audit592.Coord.Short
#print axioms Audit592.Coord.Short.tasks_bound
#print axioms Audit592.Coord.Short.state_iff
