import CubeCommon

/-! 同时规范化与坏染色交集。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u
variable {I : Type*} {C : I → O.{u} → O.{u} → Prop}

theorem simultaneous (b : ∀ i, BadAt 3 (C i)) (F : Finset I) :
    ∃ f, Inside height f ∧ ∀ i ∈ F, ∀ x y, x < y → y < height →
      (C i (f x) (f y) ↔ Standard x y) := by
  let G := fun i x y => x < y ∧ y < height ∧ C i x y
  have t (i) : ∀ x y z, G i x y → G i x z → G i y z → False := by
    have tr := (b i).1
    rw [← height_eq] at tr
    exact fun x y z p q r => tr x y z p.1 r.1 r.2.1 p.2.2 q.2.2 r.2.2
  obtain ⟨s,h,r⟩ := common_six box G t F
  let f := fun x : O.{u} => box.{u} (s (A (fst x))) (s (B (fst x) (snd x)))
    (s (D (fst x) (snd x) (thd x)))
  have k : Inside height f := ⟨fun _ _ => box_lt _ _ _,
    fun _ _ xy hy => box_order (path_order h (read_order xy hy))⟩
  refine ⟨f,k,?_⟩
  intro i hi
  obtain ⟨p,w⟩ := r i hi
  have u : ∀ x y, x < y → y < height → (C i (f x) (f y) ↔ p ∧ Standard x y) := by
    intro x y xy hy
    have q := w.read _ _ _ _ _ _ (read_order xy hy)
    exact ⟨fun c => q.mp ⟨k.inc _ _ xy hy,k.mem _ hy,c⟩,fun a => (q.mpr a).2.2⟩
  have hit := (pull_bad (b i) (T:=fun x y => p ∧ Standard x y) ⟨f,k,u⟩).2
  have full : Alta (· < ·) (3:O.{u}) (Iio (ω^(3:O.{u}))) :=
    Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
  obtain ⟨_,_,_,_,_,hp,_⟩ := hit _ Subset.rfl full
  exact fun x y xy hy => (u x y xy hy).trans ⟨And.right,fun e => ⟨hp,e⟩⟩

theorem meet_bad (b : ∀ i, BadAt 3 (C i)) {F : Finset I} (ne : F.Nonempty) :
    BadAt 3 (fun x y => ∀ i ∈ F, C i x y) := by
  obtain ⟨i,hi⟩ := ne
  have tr : TriangleFreeAt height (fun x y => ∀ j ∈ F, C j x y) := by
    have t := (b i).1
    rw [← height_eq] at t
    exact fun x y z xy yz hz a d e => t x y z xy yz hz (a i hi) (d i hi) (e i hi)
  apply (recurrent_iff tr).mpr
  intro e he
  have bad (j) : BadAt 3 (fun x y => C j (e x) (e y)) :=
    pull_bad (b j) ⟨e,he,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨f,h,r⟩ := simultaneous bad F
  exact ⟨f,h,fun x y xy hy => ⟨fun a => (r i hi x y xy hy).mp (a i hi),
    fun d j hj => (r j hj x y xy hy).mpr d⟩⟩

theorem common_row (b : ∀ i, BadAt 3 (C i)) {F : Finset I} (ne : F.Nonempty) :
    ∃ x < height, ∃ d e : ℕ, {n : ℕ | x < box d e n ∧ ∀ i ∈ F, C i x (box d e n)}.Infinite := by
  have h := infinite_row (meet_bad b ne)
  unfold RowFinite at h
  push Not at h
  exact h

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.simultaneous
#print axioms Particion592.Modelos.Cube.meet_bad
#print axioms Particion592.Modelos.Cube.common_row
