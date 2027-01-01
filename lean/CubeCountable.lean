import CubeFusion

/-! 任意指定的可数个染色，每个在预定的尾部同时达到同一个标准关系。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u

def cut (i : ℕ) : O.{u} := ω*ω*(i:O.{u})

theorem cut_lt (i : ℕ) : cut.{u} i < height := by
  have h : (0:O.{u}) < ω*ω := mul_pos omega0_pos omega0_pos
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) h

theorem cut_le {x : O.{u}} (h : x < height) {i} (l : cut i ≤ x) : i ≤ fst x := by
  have p : (0:O.{u}) < ω*ω := mul_pos omega0_pos omega0_pos
  have q := (lt_mul_iff_div_lt p.ne').mp h
  apply Nat.cast_le (α:=O.{u}) |>.mp
  unfold fst
  rw [← Anclaje.natural_eq q]
  exact le_of_not_gt (fun lt => l.not_gt ((lt_mul_iff_div_lt p.ne').mpr lt))

theorem tail_hit {C : O.{u} → O.{u} → Prop} (b : BadAt 3 C) (n : ℕ) :
    ∃ x y, cut n ≤ x ∧ x < y ∧ y < height ∧ C x y := by
  have full : Alta (· < ·) (3:O.{u}) (Iio (ω^(3:O.{u}))) :=
    Copia.alta ⟨id,fun _ => id,fun _ _ l _ => l⟩
  have c := cut_lt.{u} n
  rw [height_eq] at c
  obtain ⟨x,hx,y,hy,xy,e⟩ := b.2 _ inter_subset_left (tail_full full c)
  exact ⟨x,y,hx.2,xy,by rw [height_eq]; exact hy.1,e⟩

theorem countable {C : ℕ → O.{u} → O.{u} → Prop} (b : ∀ i, BadAt 3 (C i)) :
    ∃ f, Inside height f ∧ ∀ i x y, i ≤ A (fst x) → x < y → y < height →
      (C i (f x) (f y) ↔ Standard x y) := by
  let G := fun i x y => x < y ∧ y < height ∧ C i x y
  have t (i) : ∀ x y z, G i x y → G i x z → G i y z → False := by
    have tr := (b i).1
    rw [← height_eq] at tr
    exact fun x y z p q r => tr x y z p.1 r.1 r.2.1 p.2.2 q.2.2 r.2.2
  obtain ⟨s,h,r⟩ := fusion box G t
  let f := fun x : O.{u} => box.{u} (s (A (fst x))) (s (B (fst x) (snd x)))
    (s (D (fst x) (snd x) (thd x)))
  have k : Inside height f := ⟨fun _ _ => box_lt _ _ _,
    fun _ _ xy hy => box_order (path_order h (read_order xy hy))⟩
  refine ⟨f,k,?_⟩
  intro i
  obtain ⟨p,w⟩ := r i
  have u : ∀ x y, i ≤ A (fst x) → x < y → y < height → (C i (f x) (f y) ↔ p ∧ Standard x y) := by
    intro x y lo xy hy
    have q := w.read _ _ _ _ _ _ lo (read_order xy hy)
    exact ⟨fun c => q.mp ⟨k.inc _ _ xy hy,k.mem _ hy,c⟩,fun a => (q.mpr a).2.2⟩
  have bad : BadAt 3 (fun x y => C i (f x) (f y)) :=
    pull_bad (b i) ⟨f,k,fun _ _ _ _ => Iff.rfl⟩
  obtain ⟨x,y,l,xy,hy,c⟩ := tail_hit bad i
  have le := cut_le (xy.trans hy) l
  have hp := ((u x y (by unfold A; omega) xy hy).mp c).1
  exact fun a d lo lt hd => (u a d lo lt hd).trans ⟨And.right,fun e => ⟨hp,e⟩⟩

def Trim (n : ℕ) (x y : O.{u}) := cut n ≤ x ∧ Standard x y

theorem trim_bad (n : ℕ) : BadAt 3 (Trim.{u} n) := by
  have b := standard_bad.{u}
  refine ⟨fun i j k ij jk hk a d e => b.1 i j k ij jk hk a.2 d.2 e.2,?_⟩
  intro U sub high
  have c := cut_lt.{u} n
  rw [height_eq] at c
  obtain ⟨x,hx,y,hy,xy,e⟩ := b.2 _ (inter_subset_left.trans sub) (tail_full high c)
  exact ⟨x,hx.1,y,hy.1,xy,hx.2,e⟩

theorem empty_meet (x y : O.{u}) (hx : x < height) : ¬ ∀ n, Trim n x y := by
  intro all
  exact Nat.not_succ_le_self _ (cut_le hx (all (fst x + 1)).1)

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.countable
#print axioms Particion592.Modelos.Cube.trim_bad
#print axioms Particion592.Modelos.Cube.empty_meet
