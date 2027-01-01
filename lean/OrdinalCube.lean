import CubeRows
import OrdinalQuad

/-! 三次幂中的逐行稀疏性。每个左点在每个 ω 行中只有有限个蓝后邻点就足够。 -/
noncomputable section
open Set Ordinal Filter Particion592.Rangos Particion592.Rangos.Anclaje
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u

def box (i j k : ℕ) : O.{u} := ω*ω*(i:O.{u}) + (ω*(j:O.{u}) + (k:O.{u}))
def height : O.{u} := ω*ω*ω

theorem height_eq : height.{u} = ω^(3:O.{u}) := by
  rw [show (3:O.{u}) = 1+1+1 by exact_mod_cast (show (3:ℕ) = 1+1+1 by decide),opow_add,opow_add,opow_one]
  rfl

theorem block_lt {δ t : O.{u}} (i : ℕ) (h : t < δ) : δ*(i:O.{u})+t < δ*ω := by
  have k : (i:O.{u})+1 < ω := by simpa using (natCast_lt_omega0 (i+1) : (↑(i+1):O.{u})<ω)
  apply lt_trans _ (mul_lt_mul_of_pos_left k (zero_le.trans_lt h))
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr h

theorem box_lt (i j k : ℕ) : box i j k < height.{u} :=
  block_lt i (block_lt j (natCast_lt_omega0 k))

theorem next_block {δ t z : O.{u}} {i j : ℕ} (ij : i < j) (h : t < δ) :
    δ*(i:O.{u})+t < δ*(j:O.{u})+z := by
  have e : (i:O.{u})+1 ≤ (j:O.{u}) := by exact_mod_cast (show i+1 ≤ j from ij)
  apply lt_of_lt_of_le _ ((mul_le_mul_of_nonneg_left e zero_le).trans le_self_add)
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr h

theorem box_order {i j k l m n : ℕ} (h : Lex3 i j k l m n) :
    box i j k < box.{u} l m n := by
  unfold box
  rcases h with p|⟨rfl,q⟩
  · exact next_block p (block_lt j (natCast_lt_omega0 k))
  apply (add_lt_add_iff_left _).mpr
  rcases q with p|⟨rfl,p⟩
  · exact next_block p (natCast_lt_omega0 k)
  exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr p)

def fst (x : O.{u}) := Anclaje.natural (x/(ω*ω))
def snd (x : O.{u}) := Anclaje.natural ((x%(ω*ω))/ω)
def thd (x : O.{u}) := Anclaje.natural ((x%(ω*ω))%ω)

theorem split_lt {x y δ : O.{u}} (p : 0 < δ) (xy : x < y) (hy : y < δ*ω) :
    Anclaje.natural (x/δ) < Anclaje.natural (y/δ) ∨ Anclaje.natural (x/δ) = Anclaje.natural (y/δ) ∧ x%δ < y%δ := by
  rcases (Ordinal.div_le_left xy.le δ).eq_or_lt with eq|lt
  · exact .inr ⟨congrArg Anclaje.natural eq,resto xy eq⟩
  left
  apply Nat.cast_lt (α:=O.{u}) |>.mp
  have r := (lt_mul_iff_div_lt p.ne').mp hy
  rwa [← natural_eq (lt.trans r),← natural_eq r]

theorem read_order {x y : O.{u}} (xy : x < y) (hy : y < height) :
    Lex3 (fst x) (snd x) (thd x) (fst y) (snd y) (thd y) := by
  have pos : (0:O.{u}) < ω*ω := mul_pos omega0_pos omega0_pos
  rcases split_lt pos xy hy with h|⟨r,t⟩
  · exact .inl h
  refine .inr ⟨r,?_⟩
  rcases split_lt omega0_pos t (mod_lt _ pos.ne') with h|⟨q,k⟩
  · exact .inl h
  refine .inr ⟨q,?_⟩
  apply Nat.cast_lt (α:=O.{u}) |>.mp
  unfold thd
  rwa [← natural_eq (mod_lt _ omega0_pos.ne'),← natural_eq (mod_lt _ omega0_pos.ne')]

def RowFinite (C : O.{u} → O.{u} → Prop) :=
  ∀ x < height, ∀ d e : ℕ, {t : ℕ | x < box d e t ∧ C x (box d e t)}.Finite

theorem red_cube {C : O.{u} → O.{u} → Prop} (tri : TriangleFreeAt height C)
    (fin : RowFinite C) : ∃ f, Inside height f ∧ ∀ i j, i < j → j < height → ¬ C (f i) (f j) := by
  let G := fun x y => x < y ∧ y < height ∧ C x y
  have t : ∀ x y z, G x y → G x z → G y z → False :=
    fun x y z p q r => tri x y z p.1 r.1 r.2.1 p.2.2 q.2.2 r.2.2
  have cap (a b c d e : ℕ) : ∀ᶠ n in semillas, ¬ G (box a b c) (box d e n) := by
    obtain ⟨k,hk⟩ := (fin _ (box_lt a b c) d e).bddAbove
    filter_upwards [(eventually_gt_atTop k).filter_mono libre] with n hn
    exact fun g => hn.not_ge (hk (show n ∈ {t : ℕ | box a b c < box d e t ∧
      C (box a b c) (box d e t)} from ⟨g.1,g.2.2⟩))
  obtain ⟨s,h,r⟩ := rows box t cap
  let f := fun x : O.{u} => box.{u} (s (A (fst x))) (s (B (fst x) (snd x)))
    (s (D (fst x) (snd x) (thd x)))
  have inside : Inside height f := ⟨fun _ _ => box_lt _ _ _,
    fun _ _ xy hy => box_order (path_order h (read_order xy hy))⟩
  exact ⟨f,inside,fun i j ij hj b => r _ _ _ _ _ _ (read_order ij hj)
    ⟨inside.inc i j ij hj,inside.mem j hj,b⟩⟩

theorem infinite_row {C : O.{u} → O.{u} → Prop} (bad : BadAt 3 C) : ¬ RowFinite C := by
  intro fin
  have tr := bad.1
  have hit := bad.2
  rw [← height_eq] at tr hit
  obtain ⟨f,k,r⟩ := red_cube tr fin
  let S := f '' Iio height
  have big : Alta (· < ·) 3 S := by
    apply Copia.alta
    rw [← height_eq]
    exact ⟨f,fun i hi => ⟨i,hi,rfl⟩,k.inc⟩
  obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lt,b⟩ := hit S (by
    rintro _ ⟨i,hi,rfl⟩
    exact k.mem i hi) big
  rcases lt_trichotomy i j with ij|eq|ji
  · exact r _ _ ij hj b
  · exact lt.ne (congrArg f eq)
  exact lt.asymm (k.inc _ _ ji hi)

theorem no_forward_cube {C : O.{u} → O.{u} → Prop} (bad : BadAt 3 C) :
    ¬ FiniteForward (ω^(3:O.{u})) C := by
  rw [← height_eq]
  intro fin
  apply infinite_row bad
  intro x hx d e
  have inj : StrictMono (box.{u} d e) := fun _ _ lt =>
    box_order (.inr ⟨rfl,.inr ⟨rfl,lt⟩⟩)
  apply Finite.of_finite_image (f := box d e) _ inj.injective.injOn
  apply (fin x hx).subset
  rintro _ ⟨n,⟨lt,b⟩,rfl⟩
  exact ⟨lt,box_lt _ _ _,b⟩

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.red_cube
#print axioms Particion592.Modelos.Cube.infinite_row
#print axioms Particion592.Modelos.Cube.no_forward_cube
