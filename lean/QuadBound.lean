import QuadRows
import CubeBoundary

/-! 四次幂上逐行有限的坏染色只有两种可能的超滤取值。 -/
noncomputable section
open Set Ordinal Filter Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Four
universe u
variable {G H J : O.{u} → O.{u} → Prop}

def height : O.{u} := Cube.height * ω

theorem height_eq : height.{u} = ω^(4:O.{u}) := by
  unfold height
  rw [Cube.height_eq,show (4:O.{u}) = 3+1 by exact_mod_cast (show (4:ℕ) = 3+1 by decide),opow_add,opow_one]

def box (i j k l : ℕ) : O.{u} := Cube.height * (i:O.{u}) + Cube.box j k l

theorem box_lt (i j k l : ℕ) : box.{u} i j k l < height := Cube.block_lt i (Cube.box_lt j k l)

theorem box_order {i j k l m n o p} (t : Lex4 i j k l m n o p) :
    box i j k l < box.{u} m n o p := by
  rcases t with h|⟨rfl,h⟩
  · exact Cube.next_block h (Cube.box_lt j k l)
  exact (add_lt_add_iff_left _).mpr (Cube.box_order h)

def fst (x : O.{u}) := Anclaje.natural (x / Cube.height)
def rem (x : O.{u}) := x % Cube.height

theorem read_order {x y : O.{u}} (xy : x < y) (hy : y < height) :
    Lex4 (fst x) (Cube.fst (rem x)) (Cube.snd (rem x)) (Cube.thd (rem x))
      (fst y) (Cube.fst (rem y)) (Cube.snd (rem y)) (Cube.thd (rem y)) := by
  have pos : (0:O.{u}) < Cube.height := by rw [Cube.height_eq]; exact opow_pos _ omega0_pos
  rcases Cube.split_lt pos xy hy with h|⟨r,t⟩
  · exact .inl h
  exact .inr ⟨r,Cube.read_order t (mod_lt _ pos.ne')⟩

def blue (G : O.{u} → O.{u} → Prop) (x y : O.{u}) := x < y ∧ y < height ∧ G x y
def LeftType (G : O.{u} → O.{u} → Prop) := grande (Txxyxyyyx box (blue G))
def RightType (G : O.{u} → O.{u} → Prop) := grande (Txyyyxyxx box (blue G))

theorem tri_blue (b : BadAt 4 G) : Tri (blue G) := by
  have t := b.1
  rw [← height_eq] at t
  exact fun x y z p q r => t x y z p.1 r.1 r.2.1 p.2.2 q.2.2 r.2.2

theorem one_type (b : BadAt 4 G) (c : Cap box (blue G)) : LeftType G ↔ ¬ RightType G := by
  refine ⟨fun h k => incompatible box (tri_blue b) h k,?_⟩
  intro no
  by_contra bad
  obtain ⟨s,u,r⟩ := rows box (tri_blue b) c bad no
  let f := fun x : O.{u} => box.{u} (s (A (fst x))) (s (B (fst x) (Cube.fst (rem x))))
    (s (C (fst x) (Cube.fst (rem x)) (Cube.snd (rem x))))
    (s (D (fst x) (Cube.fst (rem x)) (Cube.snd (rem x)) (Cube.thd (rem x))))
  have ins : Inside height f := ⟨fun _ _ => box_lt _ _ _ _,
    fun _ _ xy hy => box_order (path_order u (read_order xy hy))⟩
  have high : Alta (· < ·) 4 (f '' Iio height) := by
    apply Copia.alta
    rw [← height_eq]
    exact ⟨f,fun i hi => ⟨i,hi,rfl⟩,ins.inc⟩
  have hit := b.2
  rw [← height_eq] at hit
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,lt,e⟩ := hit _ (by
    rintro _ ⟨i,hi,rfl⟩
    exact ins.mem i hi) high
  rcases lt_trichotomy x y with h|eq|h
  · exact r _ _ _ _ _ _ _ _ (read_order h hy) ⟨lt,ins.mem _ hy,e⟩
  · exact lt.ne (congrArg f eq)
  exact lt.asymm (ins.inc _ _ h hx)

theorem bounded (fin : FiniteForward (ω^(4:O.{u})) G) : Cap box (blue G) := by
  rw [← height_eq] at fin
  intro a b c d i j k
  have inj : StrictMono (box.{u} i j k) := fun _ _ lt =>
    box_order (.inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,lt⟩⟩⟩)
  have finite : {t : ℕ | blue G (box a b c d) (box i j k t)}.Finite := by
    apply Finite.of_finite_image (f:=box i j k) _ inj.injective.injOn
    apply (fin _ (box_lt a b c d)).subset
    rintro _ ⟨t,h,rfl⟩
    exact h
  obtain ⟨n,h⟩ := finite.bddAbove
  filter_upwards [(eventually_gt_atTop n).filter_mono libre] with t ht
  exact fun e => ht.not_ge (h (show t ∈ {q | blue G (box a b c d) (box i j k q)} from e))

def Overlap (G H : O.{u} → O.{u} → Prop) := ∃ x y, blue G x y ∧ blue H x y

theorem same (g : BadAt 4 G) (h : BadAt 4 H) (a : Cap box (blue G)) (b : Cap box (blue H))
    (e : LeftType G ↔ LeftType H) : Overlap G H := by
  by_cases l : LeftType G
  · obtain ⟨s,_,r⟩ := extraer (conj (show grande (Txxyxyyyx box (blue G)) from l)
      (show grande (Txxyxyyyx box (blue H)) from e.mp l))
    exact ⟨_,_,r 0 1 2 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)⟩
  have u : RightType G := Classical.byContradiction fun n => l ((one_type g a).mpr n)
  have v : RightType H := Classical.byContradiction fun n => l (e.mpr ((one_type h b).mpr n))
  obtain ⟨s,_,r⟩ := extraer (conj (show grande (Txyyyxyxx box (blue G)) from u)
    (show grande (Txyyyxyxx box (blue H)) from v))
  exact ⟨_,_,r 0 1 2 3 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)⟩

theorem three (g : BadAt 4 G) (h : BadAt 4 H) (j : BadAt 4 J)
    (a : Cap box (blue G)) (b : Cap box (blue H)) (c : Cap box (blue J)) :
    Overlap G H ∨ Overlap G J ∨ Overlap H J := by
  by_cases e : LeftType G ↔ LeftType H
  · exact .inl (same g h a b e)
  by_cases f : LeftType G ↔ LeftType J
  · exact .inr (.inl (same g j a c f))
  exact .inr (.inr (same h j b c (by tauto)))

theorem forward_three (g : BadAt 4 G) (h : BadAt 4 H) (j : BadAt 4 J)
    (a : FiniteForward (ω^(4:O.{u})) G) (b : FiniteForward (ω^(4:O.{u})) H)
    (c : FiniteForward (ω^(4:O.{u})) J) :
    Overlap G H ∨ Overlap G J ∨ Overlap H J :=
  three g h j (bounded a) (bounded b) (bounded c)

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.one_type
#print axioms Particion592.Modelos.Four.same
#print axioms Particion592.Modelos.Four.three
#print axioms Particion592.Modelos.Four.forward_three
