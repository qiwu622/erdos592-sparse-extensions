import PackSize

/-!
交织用矩阵 M(i,j) = (xᵢ < yⱼ) 表示。首格真时首行全真，首格假时首列全假。
递推计算任意矩形的总数，再分别删除首行和末行。
-/
namespace PackFinite

abbrev Matrix (m n : Nat) := Fin m → Fin n → Bool

def Stair {m n} (M : Matrix m n) : Prop :=
  ∀ i j k l, k ≤ i → j ≤ l → M i j = true → M k l = true

def paths : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | m+1,n+1 => paths m (n+1) + paths (m+1) n

variable {m n : Nat}

def row (M : Matrix m n) : Matrix (m+1) n :=
  fun i => Fin.cases (fun _ => true) M i
def col (M : Matrix m n) : Matrix m (n+1) :=
  fun i j => Fin.cases false (M i) j
def bot (M : Matrix m n) : Matrix (m+1) n :=
  fun i j => if h : i.val < m then M ⟨i.val,h⟩ j else false

@[simp] theorem row_zero (M : Matrix m n) (j) : row M 0 j = true := rfl
@[simp] theorem row_succ (M : Matrix m n) (i j) : row M i.succ j = M i j := rfl
@[simp] theorem col_zero (M : Matrix m n) (i) : col M i 0 = false := rfl
@[simp] theorem col_succ (M : Matrix m n) (i j) : col M i j.succ = M i j := rfl
@[simp] theorem bot_cast (M : Matrix m n) (i : Fin m) (j) : bot M i.castSucc j = M i j := by
  simp [bot]
@[simp] theorem bot_last (M : Matrix m n) (j) : bot M (Fin.last m) j = false := by
  simp [bot]

theorem row_inj (M N : Matrix m n) (eq : row M = row N) : M = N := by
  funext i j
  exact congrFun (congrFun eq i.succ) j
theorem col_inj (M N : Matrix m n) (eq : col M = col N) : M = N := by
  funext i j
  exact congrFun (congrFun eq i) j.succ
theorem bot_inj (M N : Matrix m n) (eq : bot M = bot N) : M = N := by
  funext i j
  simpa using congrFun (congrFun eq i.castSucc) j

theorem Stair.row {M : Matrix m n} (s : Stair M) : Stair (PackFinite.row M) := by
  intro i j k l h t u
  cases k using Fin.cases with
  | zero => rfl
  | succ k =>
    cases i using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero k.val h)
    | succ i => exact s i j k l (Nat.le_of_succ_le_succ h) t u

theorem Stair.col {M : Matrix m n} (s : Stair M) : Stair (PackFinite.col M) := by
  intro i j k l h t u
  cases j using Fin.cases with
  | zero => contradiction
  | succ j =>
    cases l using Fin.cases with
    | zero => exact False.elim (Nat.not_succ_le_zero j.val t)
    | succ l => exact s i j k l h (Nat.le_of_succ_le_succ t) u

theorem Stair.bot {M : Matrix m n} (s : Stair M) : Stair (PackFinite.bot M) := by
  intro i j k l h t u
  unfold PackFinite.bot at *
  split at u
  · split
    · exact s _ _ _ _ (by omega) t u
    omega
  contradiction

theorem row_count {t} (s : Size (Stair (m:=m) (n:=n+1)) t) :
    Size (fun M : Matrix (m+1) (n+1) => Stair M ∧ M 0 0 = true) t := by
  refine s.map row row_inj (fun _ h => ⟨h.row,rfl⟩) ?_
  rintro M ⟨h,e⟩
  refine ⟨fun i j => M i.succ j,fun i j k l p q =>
    h _ _ _ _ (Nat.succ_le_succ p) q,?_⟩
  funext i j
  cases i using Fin.cases with
  | zero => exact (h 0 0 0 j (Nat.le_refl _) (Nat.zero_le _) e).symm
  | succ i => rfl

theorem col_count {t} (s : Size (Stair (m:=m+1) (n:=n)) t) :
    Size (fun M : Matrix (m+1) (n+1) => Stair M ∧ M 0 0 = false) t := by
  refine s.map col col_inj (fun _ h => ⟨h.col,rfl⟩) ?_
  rintro M ⟨h,e⟩
  refine ⟨fun i j => M i j.succ,fun i j k l p q =>
    h _ _ _ _ p (Nat.succ_le_succ q),?_⟩
  funext i j
  cases j using Fin.cases with
  | zero =>
    cases v : M i 0 with
    | false => rfl
    | true => exact False.elim (Bool.noConfusion ((h i 0 0 0 (Nat.zero_le _) (Nat.le_refl _) v).symm.trans e))
  | succ j => rfl

theorem matrix_count (m n : Nat) : Size (Stair (m:=m) (n:=n)) (paths m n) := by
  induction m generalizing n with
  | zero =>
    rw [paths]
    apply Size.single (fun _ _ => true)
    · exact fun _ _ _ _ _ _ _ => rfl
    intro y _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    induction n with
    | zero =>
      rw [paths]
      apply Size.single (fun _ _ => true)
      · exact fun _ _ _ _ _ _ _ => rfl
      intro y _
      funext i j
      exact Fin.elim0 j
    | succ n inner =>
      rw [paths]
      apply ((row_count (ih (n+1))).sum (col_count inner)
        (fun _ a b => Bool.noConfusion (a.2.symm.trans b.2))).congr
      intro M
      exact ⟨fun h => h.elim And.left And.left,fun s => by
        cases v : M 0 0 with
        | false => exact .inr ⟨s,rfl⟩
        | true => exact .inl ⟨s,rfl⟩⟩

def First (M : Matrix (n+1) (n+1)) := Stair M ∧ M 0 0 = true
def LastX (M : Matrix (n+1) (n+1)) := M (Fin.last n) (Fin.last n) = false

theorem first_count (n) : Size (First (n:=n)) (paths n (n+1)) := row_count (matrix_count _ _)

theorem sparse_count (n) :
    Size (fun M : Matrix (n+2) (n+2) => First M ∧ LastX M) (paths n (n+2)) := by
  refine (row_count (matrix_count n (n+2))).map bot bot_inj ?_ ?_
  · rintro M ⟨s,c⟩
    refine ⟨⟨s.bot,?_⟩,bot_last _ _⟩
    exact (bot_cast M 0 0).trans c
  rintro M ⟨⟨s,c⟩,e⟩
  refine ⟨fun i j => M i.castSucc j,⟨fun i j k l h t =>
    s i.castSucc j k.castSucc l h t,c⟩,?_⟩
  funext i j
  unfold bot
  split
  · rfl
  rename_i notlt
  have eq : i = Fin.last (n+1) := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt notlt))
  cases h : M i j with
  | false => rfl
  | true =>
    subst i
    have q := s _ _ (Fin.last (n+1)) (Fin.last (n+1)) (Nat.le_refl _) (Nat.le_of_lt_succ j.isLt) h
    unfold LastX at e
    exact (Bool.noConfusion (q.symm.trans e))

end PackFinite
#print axioms PackFinite.first_count
#print axioms PackFinite.sparse_count
