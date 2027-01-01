import OrdinalCube

/-! 三元组字典序上无蓝三角形染色的规范化。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u
variable {V : Type*} {G : V → V → Prop}

set_option maxHeartbeats 2000000 in
theorem normalize (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p : Prop,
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
        (G (v (s a) (s b) (s d)) (v (s c) (s e) (s f)) ↔ p) := by
  let Pxxxyyy : Pred := fun a b c d e f => G (v a b c) (v d e f)
  let Pxxyyxy : Pred := fun a b c d e f => G (v a b e) (v c d f)
  let Pxxyyyx : Pred := fun a b c d e f => G (v a b f) (v c d e)
  let Pxyxxyy : Pred := fun a b c d e f => G (v a c d) (v b e f)
  let Pxyxyxy : Pred := fun a b c d e f => G (v a c e) (v b d f)
  let Pxyxyyx : Pred := fun a b c d e f => G (v a c f) (v b d e)
  let Pxyyxxy : Pred := fun a b c d e f => G (v a d e) (v b c f)
  let Pxyyxyx : Pred := fun a b c d e f => G (v a d f) (v b c e)
  let Pxyyyxx : Pred := fun a b c d e f => G (v a e f) (v b c d)
  let Pxxyy : Pred := fun a b c d e _ => G (v a b c) (v a d e)
  let Pxyxy : Pred := fun a b c d e _ => G (v a b d) (v a c e)
  let Pxyyx : Pred := fun a b c d e _ => G (v a b e) (v a c d)
  let Pxy : Pred := fun a b c d _ _ => G (v a b c) (v a b d)
  let Pxxyxyy : Pred := fun a b c d e f => G (v a b d) (v c e f)
  obtain ⟨s,h,r⟩ := extraer (conj (signo Pxxxyyy) (conj (signo Pxxyyxy) (conj (signo Pxxyyyx) (conj (signo Pxyxxyy) (conj (signo Pxyxyxy) (conj (signo Pxyxyyx) (conj (signo Pxyyxxy) (conj (signo Pxyyxyx) (conj (signo Pxyyyxx) (conj (signo Pxxyy) (conj (signo Pxyxy) (conj (signo Pxyyx) (conj (signo Pxy) (signo Pxxyxyy))))))))))))))
  have no0 : ¬ grande Pxxxyyy := fun t => tri _ _ _
    ((r 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr t)
    ((r 0 1 2 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr t)
    ((r 3 4 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).1.mpr t)
  have no1 : ¬ grande Pxxyyxy := fun t => tri _ _ _
    ((r 0 1 2 3 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr t)
    ((r 0 1 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr t)
    ((r 2 3 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.1.mpr t)
  have no2 : ¬ grande Pxxyyyx := fun t => tri _ _ _
    ((r 0 1 2 3 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr t)
    ((r 0 1 4 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr t)
    ((r 2 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.1.mpr t)
  have no3 : ¬ grande Pxyxxyy := fun t => tri _ _ _
    ((r 0 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr t)
    ((r 0 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr t)
    ((r 1 2 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.1.mpr t)
  have no4 : ¬ grande Pxyxyxy := fun t => tri _ _ _
    ((r 0 1 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr t)
    ((r 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr t)
    ((r 1 2 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.1.mpr t)
  have no5 : ¬ grande Pxyxyyx := fun t => tri _ _ _
    ((r 0 1 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1.mpr t)
    ((r 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1.mpr t)
    ((r 1 2 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.1.mpr t)
  have no6 : ¬ grande Pxyyxxy := fun t => tri _ _ _
    ((r 0 1 4 5 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.1.mpr t)
    ((r 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.1.mpr t)
    ((r 1 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.1.mpr t)
  have no7 : ¬ grande Pxyyxyx := fun t => tri _ _ _
    ((r 0 1 4 5 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.1.mpr t)
    ((r 0 2 3 5 6 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.1.mpr t)
    ((r 1 2 3 4 6 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.1.mpr t)
  have no8 : ¬ grande Pxyyyxx := fun t => tri _ _ _
    ((r 0 1 5 6 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 2 3 4 7 8 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.1.mpr t)
    ((r 1 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.1.mpr t)
  have no9 : ¬ grande Pxxyy := fun t => tri _ _ _
    ((r 0 1 2 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 1 2 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 3 4 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.1.mpr t)
  have no10 : ¬ grande Pxyxy := fun t => tri _ _ _
    ((r 0 1 2 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 1 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 2 3 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.1.mpr t)
  have no11 : ¬ grande Pxyyx := fun t => tri _ _ _
    ((r 0 1 2 5 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 1 3 4 6 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 2 3 4 5 9 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
  have no12 : ¬ grande Pxy := fun t => tri _ _ _
    ((r 0 1 2 3 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 1 2 4 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
    ((r 0 1 3 4 9 10 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2.2.1.mpr t)
  refine ⟨s,h,grande Pxxyxyy,?_⟩
  intro a b c d e f ab bc cd de ef
  have q := r a b c d e f ab bc cd de ef
  exact ⟨fun t => no0 (q.1.mp t),
    fun t => no1 (q.2.1.mp t),
    fun t => no2 (q.2.2.1.mp t),
    fun t => no3 (q.2.2.2.1.mp t),
    fun t => no4 (q.2.2.2.2.1.mp t),
    fun t => no5 (q.2.2.2.2.2.1.mp t),
    fun t => no6 (q.2.2.2.2.2.2.1.mp t),
    fun t => no7 (q.2.2.2.2.2.2.2.1.mp t),
    fun t => no8 (q.2.2.2.2.2.2.2.2.1.mp t),
    fun t => no9 (q.2.2.2.2.2.2.2.2.2.1.mp t),
    fun t => no10 (q.2.2.2.2.2.2.2.2.2.2.1.mp t),
    fun t => no11 (q.2.2.2.2.2.2.2.2.2.2.2.1.mp t),
    fun t => no12 (q.2.2.2.2.2.2.2.2.2.2.2.2.1.mp t),q.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

def Cross (i j k l m : ℕ) :=
  B i j < A l ∧ A l < D i j k ∧ D i j k < B l m

set_option maxHeartbeats 2000000 in
theorem normal_rows (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p : Prop, ∀ i j k l m n, Lex3 i j k l m n →
      (G (v (s (A i)) (s (B i j)) (s (D i j k))) (v (s (A l)) (s (B l m)) (s (D l m n))) ↔
        p ∧ Cross i j k l m) := by
  obtain ⟨s,h,p,r⟩ := normalize v tri
  refine ⟨s,h,p,?_⟩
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
#print axioms Particion592.Modelos.Cube.normalize
#print axioms Particion592.Modelos.Cube.normal_rows
