import QuadClean

noncomputable section
namespace Particion592.Modelos.Four
variable {V : Type*} {G : V → V → Prop}

def A (i : ℕ) := 4*i+8
def B (i j : ℕ) := 4*Nat.pair i j+9
def C (i j k : ℕ) := 4*Nat.pair (Nat.pair i j) k+10
def D (i j k l : ℕ) := 4*Nat.pair (Nat.pair (Nat.pair i j) k) l+11
def Lex4 (i j k l m n o p : ℕ) :=
  i<m ∨ i=m ∧ (j<n ∨ j=n ∧ (k<o ∨ k=o ∧ l<p))

theorem path (i j k l : ℕ) : A i < B i j ∧ B i j < C i j k ∧ C i j k < D i j k l ∧ 8 ≤ D i j k l := by
  have := Nat.left_le_pair i j
  have := Nat.left_le_pair (Nat.pair i j) k
  have := Nat.left_le_pair (Nat.pair (Nat.pair i j) k) l
  unfold A B C D
  omega

theorem path_order {s : ℕ → ℕ} (h : StrictMono s) {i j k l m n o p : ℕ}
    (u : Lex4 i j k l m n o p) :
    Lex4 (s (A i)) (s (B i j)) (s (C i j k)) (s (D i j k l))
      (s (A m)) (s (B m n)) (s (C m n o)) (s (D m n o p)) := by
  rcases u with t|⟨rfl,t|⟨rfl,t|⟨rfl,t⟩⟩⟩
  · exact .inl (h (by unfold A; omega))
  · have := Nat.pair_lt_pair_right i t
    exact .inr ⟨rfl,.inl (h (by unfold B; omega))⟩
  · have := Nat.pair_lt_pair_right (Nat.pair i j) t
    exact .inr ⟨rfl,.inr ⟨rfl,.inl (h (by unfold C; omega))⟩⟩
  have := Nat.pair_lt_pair_right (Nat.pair (Nat.pair i j) k) t
  exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,h (by unfold D; omega)⟩⟩⟩

set_option maxHeartbeats 5000000 in
theorem rows (v : Map4 V) (tri : Tri G) (cap : Cap v G)
    (h : ¬ grande (Txxyxyyyx v G)) (k : ¬ grande (Txyyyxyxx v G)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j k l m n o p, Lex4 i j k l m n o p →
      ¬ G (v (s (A i)) (s (B i j)) (s (C i j k)) (s (D i j k l)))
        (v (s (A m)) (s (B m n)) (s (C m n o)) (s (D m n o p))) := by
  obtain ⟨s,u,r,q⟩ := clear v tri cap h k
  refine ⟨s,u,?_⟩
  intro i j k l m n o p t
  obtain ⟨ab,bc,cd,_⟩ := path i j k l
  obtain ⟨ef,fg,gh,lo⟩ := path m n o p
  rcases lt_trichotomy (D i j k l) (D m n o p) with dh|eq|hd
  · let z := D m n o p - 1
    have small (x) (hx : x < D m n o p) : s x < s z + 1 := Nat.lt_succ_of_le
      (u.monotone (show x ≤ z by unfold z; omega))
    exact q z _ (by unfold z; omega) (by unfold z; omega)
      ⟨_,small _ (ab.trans (bc.trans (cd.trans dh)))⟩ ⟨_,small _ (bc.trans (cd.trans dh))⟩
      ⟨_,small _ (cd.trans dh)⟩ ⟨_,small _ dh⟩
      ⟨_,small _ (ef.trans (fg.trans gh))⟩ ⟨_,small _ (fg.trans gh)⟩ ⟨_,small _ gh⟩
  · unfold D at eq
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp
      (show Nat.pair (Nat.pair (Nat.pair i j) k) l = Nat.pair (Nat.pair (Nat.pair m n) o) p by omega)
    obtain ⟨c,d⟩ := Nat.pair_eq_pair.mp a
    obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp c
    unfold Lex4 at t
    omega
  rcases t with t|⟨rfl,t|⟨rfl,t|⟨rfl,t⟩⟩⟩
  ·
    have start : (A i) < (A m) := by unfold A; omega
    have nbe : (B i j) ≠ (A m) := by
      unfold B A
      omega
    have nbf : (B i j) ≠ (B m n) := by
      intro eq
      unfold B at eq
      exact t.ne (Nat.pair_eq_pair.mp (show (Nat.pair i j) = (Nat.pair m n) by omega)).1
    have nbg : (B i j) ≠ (C m n o) := by
      unfold B C
      omega
    have nbh : (B i j) ≠ (D m n o p) := by
      unfold B D
      omega
    have nce : (C i j k) ≠ (A m) := by
      unfold C A
      omega
    have ncf : (C i j k) ≠ (B m n) := by
      unfold C B
      omega
    have ncg : (C i j k) ≠ (C m n o) := by
      intro eq
      unfold C at eq
      exact t.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (show (Nat.pair (Nat.pair i j) k) = (Nat.pair (Nat.pair m n) o) by omega)).1).1
    have nch : (C i j k) ≠ (D m n o p) := by
      unfold C D
      omega
    rcases lt_or_gt_of_ne nbe with lbe|leb
    ·
      rcases lt_or_gt_of_ne nce with lce|lec
      ·
        exact (r (A i) (B i j) (C i j k) (A m) (B m n) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).1
      ·
        rcases lt_or_gt_of_ne ncf with lcf|lfc
        ·
          exact (r (A i) (B i j) (A m) (C i j k) (B m n) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ·
          rcases lt_or_gt_of_ne ncg with lcg|lgc
          ·
            exact (r (A i) (B i j) (A m) (B m n) (C i j k) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1
          ·
            rcases lt_or_gt_of_ne nch with lch|lhc
            ·
              exact (r (A i) (B i j) (A m) (B m n) (C m n o) (C i j k) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1
            ·
              exact (r (A i) (B i j) (A m) (B m n) (C m n o) (D m n o p) (C i j k) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1
    ·
      rcases lt_or_gt_of_ne nbf with lbf|lfb
      ·
        rcases lt_or_gt_of_ne ncf with lcf|lfc
        ·
          exact (r (A i) (A m) (B i j) (C i j k) (B m n) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.1
        ·
          rcases lt_or_gt_of_ne ncg with lcg|lgc
          ·
            exact (r (A i) (A m) (B i j) (B m n) (C i j k) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.1
          ·
            rcases lt_or_gt_of_ne nch with lch|lhc
            ·
              exact (r (A i) (A m) (B i j) (B m n) (C m n o) (C i j k) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1
            ·
              exact (r (A i) (A m) (B i j) (B m n) (C m n o) (D m n o p) (C i j k) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.1
      ·
        rcases lt_or_gt_of_ne nbg with lbg|lgb
        ·
          rcases lt_or_gt_of_ne ncg with lcg|lgc
          ·
            exact (r (A i) (A m) (B m n) (B i j) (C i j k) (C m n o) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.1
          ·
            rcases lt_or_gt_of_ne nch with lch|lhc
            ·
              exact (r (A i) (A m) (B m n) (B i j) (C m n o) (C i j k) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1
            ·
              exact (r (A i) (A m) (B m n) (B i j) (C m n o) (D m n o p) (C i j k) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.1
        ·
          rcases lt_or_gt_of_ne nbh with lbh|lhb
          ·
            rcases lt_or_gt_of_ne nch with lch|lhc
            ·
              exact (r (A i) (A m) (B m n) (C m n o) (B i j) (C i j k) (D m n o p) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1
            ·
              exact (r (A i) (A m) (B m n) (C m n o) (B i j) (D m n o p) (C i j k) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          ·
            exact (r (A i) (A m) (B m n) (C m n o) (D m n o p) (B i j) (C i j k) (D i j k l) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1
  ·
    have := Nat.pair_lt_pair_right i t
    have start : (B i j) < (B i n) := by unfold B; omega
    have ncf : (C i j k) ≠ (B i n) := by
      unfold C B
      omega
    have ncg : (C i j k) ≠ (C i n o) := by
      intro eq
      unfold C at eq
      exact t.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp (show (Nat.pair (Nat.pair i j) k) = (Nat.pair (Nat.pair i n) o) by omega)).1).2
    have nch : (C i j k) ≠ (D i n o p) := by
      unfold C D
      omega
    rcases lt_or_gt_of_ne ncf with lcf|lfc
    ·
      exact (r (A i) (B i j) (C i j k) (B i n) (C i n o) (D i n o p) (D i j k l) (D i j k l+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    ·
      rcases lt_or_gt_of_ne ncg with lcg|lgc
      ·
        exact (r (A i) (B i j) (B i n) (C i j k) (C i n o) (D i n o p) (D i j k l) (D i j k l+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ·
        rcases lt_or_gt_of_ne nch with lch|lhc
        ·
          exact (r (A i) (B i j) (B i n) (C i n o) (C i j k) (D i n o p) (D i j k l) (D i j k l+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        ·
          exact (r (A i) (B i j) (B i n) (C i n o) (D i n o p) (C i j k) (D i j k l) (D i j k l+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ·
    have := Nat.pair_lt_pair_right (Nat.pair i j) t
    have start : (C i j k) < (C i j o) := by unfold C; omega
    exact (r (A i) (B i j) (C i j k) (C i j o) (D i j o p) (D i j k l) (D i j k l+1) (D i j k l+2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have := Nat.pair_lt_pair_right (Nat.pair (Nat.pair i j) k) t
  unfold D at hd
  omega

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.rows
