import PackMatrix

/-!
可成三角的比较矩阵有双向传递性。递归剥去最前的一对坐标时，
或者该对自成一段，或者它与后一对属于同一段。
-/
namespace PackFinite
variable {n : Nat}
abbrev Square (m : Nat) := Matrix m m

def Coherent (M : Square n) : Prop :=
  ∀ i j k, M i j = M j k → M i k = M i j

def Valid (M : Square n) := Stair M ∧ Coherent M

def cut (b : Bool) (M : Square n) : Square (n+1) :=
  fun i j => Fin.cases (Fin.cases b (fun _ => true) j)
    (fun r => Fin.cases false (M r) j) i

def shrink : Fin (n+2) → Fin (n+1) := Fin.cases 0 id
def double (M : Square (n+1)) : Square (n+2) :=
  fun i j => M (shrink i) (shrink j)

def rest (M : Square (n+1)) : Square n := fun i j => M i.succ j.succ

@[simp] theorem rest_cut (b) (M : Square n) : rest (cut b M) = M := rfl
@[simp] theorem rest_double (M : Square (n+1)) : rest (double M) = M := rfl
@[simp] theorem cut_zz (b) (M : Square n) : cut b M 0 0 = b := rfl
@[simp] theorem cut_zs (b) (M : Square n) (i : Fin n) : cut b M 0 i.succ = true := rfl
@[simp] theorem cut_sz (b) (M : Square n) (i : Fin n) : cut b M i.succ 0 = false := rfl
@[simp] theorem cut_ss (b) (M : Square n) i j : cut b M i.succ j.succ = M i j := rfl

theorem Valid.rest {M : Square (n+1)} (v : Valid M) : Valid (PackFinite.rest M) :=
  ⟨fun i j k l a b => v.1 i.succ j.succ k.succ l.succ (Nat.succ_le_succ a) (Nat.succ_le_succ b),
    fun i j k => v.2 i.succ j.succ k.succ⟩

theorem shrink_mono (i j : Fin (n+2)) (h : i ≤ j) : shrink i ≤ shrink j := by
  cases i using Fin.cases with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases j using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero i.val h)
    | succ j => exact Nat.le_of_succ_le_succ h

theorem Valid.double {M : Square (n+1)} (v : Valid M) : Valid (PackFinite.double M) :=
  ⟨fun _ _ _ _ a b => v.1 _ _ _ _ (shrink_mono _ _ a) (shrink_mono _ _ b),
    fun i j k => v.2 (shrink i) (shrink j) (shrink k)⟩

theorem Valid.cut {M : Square n} (v : Valid M) (b) : Valid (PackFinite.cut b M) := by
  constructor
  · intro i j k l p q t
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | succ i => contradiction
      | zero =>
        have z : k = 0 := Fin.ext (Nat.eq_zero_of_le_zero p)
        subst k
        cases l using Fin.cases
        · exact t
        rfl
    | succ j =>
      cases l using Fin.cases with
      | zero => exact False.elim (Nat.not_succ_le_zero j.val q)
      | succ l =>
        cases k using Fin.cases with
        | zero => rfl
        | succ k =>
          cases i using Fin.cases with
          | zero => exact False.elim (Nat.not_succ_le_zero k.val p)
          | succ i => exact v.1 i j k l (Nat.le_of_succ_le_succ p) (Nat.le_of_succ_le_succ q) t
  intro i j k
  cases i using Fin.cases <;> cases j using Fin.cases <;> cases k using Fin.cases <;>
    simp only [cut_zz,cut_zs,cut_sz,cut_ss]
  all_goals first | exact fun _ => True.intro | trivial | exact fun _ => rfl | exact fun h => h.symm | exact fun h => h | exact v.2 _ _ _ | intro h; contradiction

def Split (M : Square (n+2)) := M 0 (Fin.succ 0) = true ∧ M (Fin.succ 0) 0 = false

theorem cut_of_split {M : Square (n+2)} (s : Stair M) (p : Split M) :
    cut (M 0 0) (rest M) = M := by
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact (s _ _ _ _ (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le _)) p.1).symm
  · rename_i i
    cases u : M i.succ 0 with
    | false => rfl
    | true =>
      have e := s _ _ (Fin.succ 0) 0 (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_refl _) u
      exact Bool.noConfusion (e.symm.trans p.2)
  rfl

theorem Coherent.twin {M : Square n} (c : Coherent M) {i j} (e : M i j = M j i) (k) :
    M i k = M j k ∧ M k i = M k j := by
  have a := c i j k
  have b := c j i k
  have d := c k i j
  have f := c k j i
  rw [e] at a d
  cases u : M j i <;> simp only [u] at a b d f <;>
    constructor <;> first
      | solve | cases x : M i k <;> cases y : M j k <;> simp_all
      | cases x : M k i <;> cases y : M k j <;> simp_all

theorem double_of_nonsplit {M : Square (n+2)} (v : Valid M) (p : ¬ Split M) :
    double (rest M) = M := by
  have e : M 0 (Fin.succ 0) = M (Fin.succ 0) 0 := by
    cases a : M 0 (Fin.succ 0) <;> cases b : M (Fin.succ 0) 0
    · rfl
    · exact a.symm.trans (v.1 _ _ _ _ (Nat.zero_le _) (Nat.zero_le _) b)
    · exact False.elim (p ⟨a,b⟩)
    rfl
  have q := v.2.twin e
  funext i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact ((q 0).1.trans (q (Fin.succ 0)).2).symm
  · exact (q _).1.symm
  · exact (q _).2.symm
  rfl

end PackFinite
