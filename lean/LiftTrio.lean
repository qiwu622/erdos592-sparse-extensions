import LiftCopies
import TensorExact

/-!
三条带可以分别改动。传递同一份指令，所以在界内连精确换对数也保留。
对角线上只用 WordOK 及可逆的解析定理。
-/
namespace Audit592.Coord.Lift
open Mix Mix.Inverse Tensor Corner Threshold
variable {x x' y y' z z' w s r : Word} {k n D : Nat}

theorem Extends.program (a : Extends k x x') (b : Extends k y y') (c : Extends k z z')
    (l : n ≤ k) (h : Program false (pad x) (pad y) (pad z) n) :
    Program false (pad x') (pad y') (pad z') n := by
  obtain ⟨rs,e,g,u,v,t⟩ := h
  obtain ⟨i,j,m⟩ := start g false
  have d : rs.length ≤ k := e ▸ l
  exact ⟨rs,e,g,a _ (fun _ q => Nat.le_trans (i _ q) d) u,
    b _ (fun _ q => Nat.le_trans (j _ q) d) v,c _ (fun _ q => Nat.le_trans (m _ q) d) t⟩

theorem Extends.turns (a : Extends k x x') (b : Extends k y y') (c : Extends k z z')
    (l : n ≤ k) (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (gx : WordOK x') (gy : WordOK y') (gz : WordOK z') (h : At x y z n) :
    At x' y' z' n :=
  (parse_iff gx gy gz).mpr (a.program b c l ((parse_iff hx hy hz).mp h))

theorem Extends.joint (a : Extends k x x') (b : Extends k y y') (c : Extends k z z')
    (l : D+1 ≤ k) (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (gx : WordOK x') (gy : WordOK y') (gz : WordOK z') (h : JointPlay x y z D) :
    JointPlay x' y' z' D := by
  obtain ⟨n,m,e⟩ := (joint_iff D).mp h
  exact (joint_iff D).mpr ⟨n,m,a.turns b c (Nat.le_trans m l) hx hy hz gx gy gz e⟩

theorem Extends.solo (a : Extends k x x') (l : D+1 ≤ k) (hx : WordOK x)
    (gx : WordOK x') (h : Solo x D) : Solo x' D :=
  (equal_iff gx).mp (a.joint a a l hx hx hx gx gx gx ((equal_iff hx).mpr h))

theorem Same.solo (a : Same k x x') (l : D+1 ≤ k) (hx : WordOK x)
    (gx : WordOK x') : Solo x D ↔ Solo x' D :=
  ⟨a.1.solo l hx gx,a.2.solo l gx hx⟩

theorem Same.turns (a : Same k x x') (b : Same k y y') (c : Same k z z')
    (l : n ≤ k) (hx : WordOK x) (hy : WordOK y) (hz : WordOK z)
    (gx : WordOK x') (gy : WordOK y') (gz : WordOK z') :
    At x y z n ↔ At x' y' z' n :=
  ⟨a.1.turns b.1 c.1 l hx hy hz gx gy gz,a.2.turns b.2 c.2 l gx gy gz hx hy hz⟩

theorem pow_len (w : Word) (n : Nat) : (Power.pow w n).length = w.length * n := by
  induction n with
  | zero => simp [Power.pow]
  | succ n ih => rw [Power.pow,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem pow_valid (e : w.length % 2 = 0) (a : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3)
    (h : WordOK (s ++ r)) (n : Nat) : WordOK (s ++ Power.pow w n ++ r) := by
  have good : ∀ i ∈ Power.pow w n, 1 ≤ i ∧ i ≤ 3 := by
    induction n with
    | zero => simp [Power.pow]
    | succ n ih => exact fun i m => (List.mem_append.mp m).elim (a i) (ih i)
  obtain ⟨l,g⟩ := h
  rw [List.length_append] at l
  constructor
  · rw [List.length_append,List.length_append,pow_len]
    have : w.length * n % 2 = 0 := by rw [Nat.mul_mod,e,Nat.zero_mul]
    omega
  intro i m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact g _ (List.mem_append_left _ m)
    exact good i m
  exact g _ (List.mem_append_right _ m)

theorem cap_budget (e : w.length % 2 = 0) (a : ∀ i ∈ w, 1 ≤ i ∧ i ≤ 3)
    (h : WordOK (s ++ r)) (n D : Nat) :
    Solo (s ++ Power.pow w (min n (D+1)) ++ r) D ↔ Solo (s ++ Power.pow w n ++ r) D :=
  (truncate e (fun i m => ⟨(a i m).1,Nat.le_succ_of_le (a i m).2⟩) n (D+1) s r).solo
    (Nat.le_refl _) (pow_valid e a h _) (pow_valid e a h _)

end Audit592.Coord.Lift
#print axioms Audit592.Coord.Lift.Same.turns
#print axioms Audit592.Coord.Lift.cap_budget
