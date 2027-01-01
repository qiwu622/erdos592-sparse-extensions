import FrameWeight

/-! 一个程序三条带合计有至多 5n+1 的初始权重。
读完左侧的两个自由字母，主带至少下降二，另外两带各至少下降一。 -/
namespace Audit592.Coord.Frame
open Mix Mix.Inverse Tensor
variable {t u : Task} {x y p : Nat} {f : Bool} {d : Block}

theorem pop (m : u ∈ follow (.pop p t) [x,y]) : weight u < weight (.pop p t) := by
  obtain ⟨v,h,l⟩ := List.mem_flatMap.mp m
  rw [derive] at h
  split at h
  · rw [List.mem_singleton.mp h] at l
    exact Nat.lt_succ_of_le (path l)
  contradiction

theorem peek (m : u ∈ follow (.peek p f t) [x,y]) : weight u < weight (.peek p f t) := by
  have a := Lift.inner (by simp) m
  have b := path a
  rw [weight]
  by_cases h : fee t = 0
  · cases t with
    | run d t =>
      rcases run_pair a with rfl|l
      · rcases Lift.run a with j|j
        · have r := congrArg Block.first (Task.run.inj j).1
          change d.first = false at r
          simp [fee,r] at h
        rw [Lift.fuel] at j
        split at j <;> omega
      omega
    | _ => contradiction
  omega

theorem pair (m : u ∈ follow t [x,y]) : u = t ∨ weight u < weight t := by
  cases t with
  | run _ _ => exact run_pair m
  | peek _ _ _ => exact .inr (peek m)
  | pop _ _ => exact .inr (pop m)
  | empty => simp [follow,derive] at m
  | side =>
    simp only [follow,derive] at m
    split at m <;> simp [derive] at m
  | rest n =>
    rw [Power.rest m]
    by_cases h : n=0
    · exact .inl (by simp [h])
    right
    simp only [weight,List.length_cons,List.length_nil]
    omega

def total (v : Trio) := weight v.x + weight v.y + weight v.z

theorem account (s : List Rule) (b : Bool) :
    total (compile s b) + fee (compile s b).x = 5*s.length + 2 := by
  induction s generalizing b with
  | nil => rfl
  | cons j s ih =>
    have a := ih j.out
    unfold fee at a
    unfold total at *
    rw [compile,List.length_cons]
    split <;> cases b <;> simp only [weight,fee,Rule.start,Bool.not_false,Bool.not_true,
      Bool.toNat_true,Bool.toNat_false] <;> omega

theorem head (j : Rule) (r : Bounded j) (h : u ∈ follow (.run (j.start false) t) [4,4]) :
    weight u + 2 ≤ weight (.run (j.start false) t) := by
  rcases segment h with rfl|l
  · simp [Power.spin,Power.spin_pair,Rule.start,weight,r.1.2,r.2.2]
  simp only [weight,Rule.start,Bool.toNat_false,Bool.not_false,Bool.toNat_true]
  omega

def step3 (v : Trio) (w : Word) (q : Trio) :=
  q.x ∈ follow v.x w ∧ q.y ∈ follow v.y w ∧ q.z ∈ follow v.z w

theorem start {s : List Rule} (b : ∀ j ∈ s, Bounded j) {q : Trio}
    (h : step3 (compile s false) [4,4] q) : total q ≤ 5*s.length - 3 := by
  have a := account s false
  cases s with
  | nil => simp [step3,compile,follow,derive] at h
  | cons j s =>
    have g := b j List.mem_cons_self
    simp only [step3,compile,total,List.length_cons] at a h ⊢
    split at h <;> rename_i c
    · rw [ite_eq_left c] at a
      have i := head j g h.1
      have l := pop h.2.1
      have k := peek h.2.2
      simp only [show fee (.run (j.start false) (compile s j.out).y) = 1 from rfl] at a
      omega
    rw [ite_eq_right c] at a
    have i := head j g h.1
    have l := peek h.2.1
    have k := pop h.2.2
    simp only [show fee (.run (j.start false) (compile s j.out).y) = 1 from rfl] at a
    omega

end Audit592.Coord.Frame
#print axioms Audit592.Coord.Frame.pair
#print axioms Audit592.Coord.Frame.start
