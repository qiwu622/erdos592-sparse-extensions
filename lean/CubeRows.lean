import CubeSix

/-! 通过按层编码，使不同路径只在共同前缀上共用标号。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Cube

def A (i : ℕ) := 3*i+6
def B (i j : ℕ) := 3*Nat.pair i j+7
def D (i j k : ℕ) := 3*Nat.pair (Nat.pair i j) k+8

def Lex3 (i j k l m n : ℕ) := i < l ∨ i = l ∧ (j < m ∨ j = m ∧ k < n)

theorem path (i j k : ℕ) : A i < B i j ∧ B i j < D i j k ∧ 6 ≤ D i j k := by
  have := Nat.left_le_pair i j
  have := Nat.left_le_pair (Nat.pair i j) k
  unfold A B D
  omega

theorem path_order {s : ℕ → ℕ} (h : StrictMono s) {i j k l m n : ℕ}
    (u : Lex3 i j k l m n) :
    Lex3 (s (A i)) (s (B i j)) (s (D i j k)) (s (A l)) (s (B l m)) (s (D l m n)) := by
  rcases u with t|⟨rfl,t|⟨rfl,t⟩⟩
  · exact .inl (h (by unfold A; omega))
  · have := Nat.pair_lt_pair_right i t
    exact .inr ⟨rfl,.inl (h (by unfold B; omega))⟩
  have := Nat.pair_lt_pair_right (Nat.pair i j) t
  exact .inr ⟨rfl,.inr ⟨rfl,h (by unfold D; omega)⟩⟩

theorem rows {V : Type*} {G : V → V → Prop} (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (cap : ∀ a b c d e, ∀ᶠ t in semillas, ¬ G (v a b c) (v d e t)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j k l m n, Lex3 i j k l m n →
      ¬ G (v (s (A i)) (s (B i j)) (s (D i j k))) (v (s (A l)) (s (B l m)) (s (D l m n))) := by
  obtain ⟨s,h,r,q⟩ := patterns v tri cap
  refine ⟨s,h,?_⟩
  intro i j k l m n u
  obtain ⟨ab,bc,_⟩ := path i j k
  obtain ⟨de,ef,lo⟩ := path l m n
  rcases lt_trichotomy (D i j k) (D l m n) with cf|eq|fc
  · let p := D l m n - 1
    have small (x) (hx : x < D l m n) : s x < s p + 1 := Nat.lt_succ_of_le
      (h.monotone (show x ≤ p by unfold p; omega))
    exact q p _ (by unfold p; omega) (by unfold p; omega)
      ⟨_,small _ (ab.trans (bc.trans cf))⟩ ⟨_,small _ (bc.trans cf)⟩ ⟨_,small _ cf⟩
      ⟨_,small _ (de.trans ef)⟩ ⟨_,small _ ef⟩
  · unfold D at eq
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp
      (show Nat.pair (Nat.pair i j) k = Nat.pair (Nat.pair l m) n by omega)
    obtain ⟨c,d⟩ := Nat.pair_eq_pair.mp a
    unfold Lex3 at u
    omega
  rcases u with il|⟨rfl,jm|⟨rfl,kn⟩⟩
  · have ad : A i < A l := by unfold A; omega
    rcases lt_trichotomy (B i j) (A l) with bd|eq|db
    · exact (r _ _ _ _ _ _ ab bd de ef fc).1
    · unfold B A at eq
      omega
    rcases lt_trichotomy (B i j) (B l m) with be|eq|eb
    · exact (r _ _ _ _ _ _ ad db be ef fc).2.1
    · unfold B at eq
      exact (il.ne (Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair l m by omega)).1).elim
    rcases lt_trichotomy (B i j) (D l m n) with bf|eq|fb
    · exact (r _ _ _ _ _ _ ad de eb bf fc).2.2.1
    · unfold B D at eq
      omega
    exact (r _ _ _ _ _ _ ad de ef fb bc).2.2.2.1
  · have := Nat.pair_lt_pair_right i jm
    have be : B i j < B i m := by unfold B; omega
    exact (r _ _ _ _ _ _ ab be ef fc (Nat.lt_succ_self _)).2.2.2.2
  have := Nat.pair_lt_pair_right (Nat.pair i j) kn
  unfold D at fc
  omega

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.rows
