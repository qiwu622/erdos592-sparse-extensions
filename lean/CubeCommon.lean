import CubeUniversal

/-! 有限多个三次幂染色共用同一组自然数标号。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u
variable {V I : Type*}

def RegularSix (v : ℕ → ℕ → ℕ → V) (G : V → V → Prop) (s : ℕ → ℕ) (p : Prop) :=
  ∀ a b c d e f : ℕ, a<b → b<c → c<d → d<e → e<f →
        ¬ G (v (s a) (s b) (s c)) (v (s d) (s e) (s f)) ∧
        ¬ G (v (s a) (s b) (s e)) (v (s c) (s d) (s f)) ∧
        ¬ G (v (s a) (s b) (s f)) (v (s c) (s d) (s e)) ∧
        ¬ G (v (s a) (s c) (s d)) (v (s b) (s e) (s f)) ∧
        ¬ G (v (s a) (s c) (s e)) (v (s b) (s d) (s f)) ∧
        ¬ G (v (s a) (s c) (s f)) (v (s b) (s d) (s e)) ∧
        ¬ G (v (s a) (s d) (s e)) (v (s b) (s c) (s f)) ∧
        ¬ G (v (s a) (s d) (s f)) (v (s b) (s c) (s e)) ∧
        ¬ G (v (s a) (s e) (s f)) (v (s b) (s c) (s d)) ∧
        ¬ G (v (s a) (s b) (s c)) (v (s a) (s d) (s e)) ∧
        ¬ G (v (s a) (s b) (s d)) (v (s a) (s c) (s e)) ∧
        ¬ G (v (s a) (s b) (s e)) (v (s a) (s c) (s d)) ∧
        ¬ G (v (s a) (s b) (s c)) (v (s a) (s b) (s d)) ∧
        (G (v (s a) (s b) (s d)) (v (s c) (s e) (s f)) ↔ p)

theorem common_six (v : ℕ → ℕ → ℕ → V) (G : I → V → V → Prop)
    (tri : ∀ i x y z, G i x y → G i x z → G i y z → False) (F : Finset I) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i ∈ F, ∃ p, RegularSix v (G i) s p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i F _ ih =>
    obtain ⟨s,h,r⟩ := ih
    obtain ⟨t,k,p,w⟩ := normalize (fun a b c => v (s a) (s b) (s c)) (tri i)
    refine ⟨s ∘ t,h.comp k,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|mem
    · exact ⟨p,w⟩
    obtain ⟨q,u⟩ := r j mem
    exact ⟨q,fun _ _ _ _ _ _ ab bc cd de ef =>
      u _ _ _ _ _ _ (k ab) (k bc) (k cd) (k de) (k ef)⟩

set_option maxHeartbeats 2000000 in
theorem RegularSix.read {v : ℕ → ℕ → ℕ → V} {G : V → V → Prop} {s : ℕ → ℕ} {p : Prop}
    (r : RegularSix v G s p) : ∀ i j k l m n, Lex3 i j k l m n →
      (G (v (s (A i)) (s (B i j)) (s (D i j k))) (v (s (A l)) (s (B l m)) (s (D l m n))) ↔
        p ∧ Cross i j k l m) := by
  intro i j k l m n u
  obtain ⟨ab,bc,_⟩ := path i j k
  obtain ⟨de,ef,_⟩ := path l m n
  unfold Cross
  rcases u with il|⟨rfl,jm|⟨rfl,kn⟩⟩
  · have ad : A i < A l := by unfold A; omega
    have bd : B i j ≠ A l := by unfold A B; omega
    have cd : D i j k ≠ A l := by unfold A D; omega
    have bf : B i j ≠ D l m n := by unfold B D; omega
    have ce : D i j k ≠ B l m := by unfold B D; omega
    have be : B i j ≠ B l m := by
      intro eq
      unfold B at eq
      exact il.ne (Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair l m by omega)).1
    have cf : D i j k ≠ D l m n := by
      intro eq
      unfold D at eq
      exact il.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp
        (show Nat.pair (Nat.pair i j) k = Nat.pair (Nat.pair l m) n by omega)).1).1
    rcases lt_or_gt_of_ne bd with hbd|hdb
    ·
      rcases lt_or_gt_of_ne cd with hcd|hdc
      ·
        exact iff_of_false (r (A i) (B i j) (D i j k) (A l) (B l m) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).1 (by omega)
      ·
        rcases lt_or_gt_of_ne ce with hce|hec
        ·
          exact (r (A i) (B i j) (A l) (D i j k) (B l m) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.trans (⟨fun h => ⟨h,by omega⟩,fun h => h.1⟩)
        ·
          rcases lt_or_gt_of_ne cf with hcf|hfc
          ·
            exact iff_of_false (r (A i) (B i j) (A l) (B l m) (D i j k) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).2.1 (by omega)
          ·
            exact iff_of_false (r (A i) (B i j) (A l) (B l m) (D l m n) (D i j k) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.1 (by omega)
    ·
      rcases lt_or_gt_of_ne be with hbe|heb
      ·
        rcases lt_or_gt_of_ne ce with hce|hec
        ·
          exact iff_of_false (r (A i) (A l) (B i j) (D i j k) (B l m) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.1 (by omega)
        ·
          rcases lt_or_gt_of_ne cf with hcf|hfc
          ·
            exact iff_of_false (r (A i) (A l) (B i j) (B l m) (D i j k) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.1 (by omega)
          ·
            exact iff_of_false (r (A i) (A l) (B i j) (B l m) (D l m n) (D i j k) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.1 (by omega)
      ·
        rcases lt_or_gt_of_ne bf with hbf|hfb
        ·
          rcases lt_or_gt_of_ne cf with hcf|hfc
          ·
            exact iff_of_false (r (A i) (A l) (B l m) (B i j) (D i j k) (D l m n) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.1 (by omega)
          ·
            exact iff_of_false (r (A i) (A l) (B l m) (B i j) (D l m n) (D i j k) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.1 (by omega)
        ·
          exact iff_of_false (r (A i) (A l) (B l m) (D l m n) (B i j) (D i j k) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.1 (by omega)

  · have := Nat.pair_lt_pair_right i jm
    have be : B i j < B i m := by unfold B; omega
    have ce : D i j k ≠ B i m := by unfold B D; omega
    have cf : D i j k ≠ D i m n := by
      intro eq
      unfold D at eq
      exact jm.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp
        (show Nat.pair (Nat.pair i j) k = Nat.pair (Nat.pair i m) n by omega)).1).2
    rcases lt_or_gt_of_ne ce with hce|hec
    ·
      exact iff_of_false (r (A i) (B i j) (D i j k) (B i m) (D i m n) ((D i m n)+1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.1 (by omega)
    ·
      rcases lt_or_gt_of_ne cf with hcf|hfc
      ·
        exact iff_of_false (r (A i) (B i j) (B i m) (D i j k) (D i m n) ((D i m n)+1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.1 (by omega)
      ·
        exact iff_of_false (r (A i) (B i j) (B i m) (D i m n) (D i j k) ((D i j k)+1) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1 (by omega)

  have := Nat.pair_lt_pair_right (Nat.pair i j) kn
  have cf : D i j k < D i j n := by unfold D; omega
  exact iff_of_false (r (A i) (B i j) (D i j k) (D i j n) ((D i j n)+1) ((D i j n)+2) (by omega) (by omega) (by omega) (by omega) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega)


end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.common_six
#print axioms Particion592.Modelos.Cube.RegularSix.read
