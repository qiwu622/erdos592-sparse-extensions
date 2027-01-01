import OrdinalRowFree

/-!
可数多个目标集合只需同一正秩下界，允许重叠。
由逐行选点保留每个目标的秩，再对分层见证删去蓝前邻点有限的部分。
-/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a b α : O.{u}} {C H D : O.{u} → O.{u} → Prop} {h : O.{u} → ℕ}

def BackSmall (α : O.{u}) (D : O.{u} → O.{u} → Prop) :=
  ∀ y < α, {x | x < y ∧ D x y}.Finite

def OpenColumns (α : O.{u}) (H : O.{u} → O.{u} → Prop) :=
  BackSmall α (fun x y => ¬ H x y)

def Cut (C H : O.{u} → O.{u} → Prop) := fun x y => C x y ∧ H x y

namespace RowFree
theorem finite_adj (front : FiniteForward α D) (back : BackSmall α D)
    {x} (hx : x < α) : {y | y < α ∧ Adj D x y}.Finite := by
  apply ((front _ hx).union (back _ hx)).subset
  rintro y ⟨hy,⟨lt,t⟩|p⟩
  · exact .inl ⟨lt,hy,t⟩
  exact .inr p

theorem preserve (num : b.card ≤ ℵ₀) (pos : 0 < b)
    (front : FiniteForward α D) (back : BackSmall α D)
    (S : ℕ → Set O.{u}) (inc : ∀ i, S i ⊆ Iio α) (big : ∀ i, Alta (· < ·) b (S i)) :
    ∃ V ⊆ ⋃ i, S i, (∀ i, Alta (· < ·) b (V ∩ S i)) ∧ ¬ EdgeOn (· < ·) D V := by
  have copies (i) : Copia (· < ·) (S i) (ω^b) := ordinal_rank_iff.mp (big i)
  unfold Copia at copies
  choose f spec using copies
  let R := fun i x j y => f i x < f j y ∧ D (f i x) (f j y)
  have small : ∀ i x, x < ω^b → ∀ j y, y < ω^b → ∃ k : ℕ,
      ∀ n > k, ¬ R i x j (pt y n) ∧ ¬ R j (pt y n) i x := by
    intro i x hx j y hy
    let v := fun n => f j (pt y n)
    have vm (n) : v n < α := inc j ((spec j).1 _ (row_mem pos hy n))
    have mono : StrictMono v := fun _ _ lt =>
      (spec j).2 _ _ (step y lt) (row_mem pos hy _)
    have fin : {n | Adj D (f i x) (v n)}.Finite := by
      apply Set.Finite.of_finite_image (f:=v) _ mono.injective.injOn
      apply (finite_adj front back (inc i ((spec i).1 _ hx))).subset
      rintro _ ⟨n,hn,rfl⟩
      exact ⟨vm n,hn⟩
    obtain ⟨k,cap⟩ := fin.bddAbove
    exact ⟨k,fun _ gt => ⟨fun e => gt.not_ge (cap (.inl e)),fun e => gt.not_ge (cap (.inr e))⟩⟩
  obtain ⟨g,inside,_,avoid⟩ := simultaneous num pos R small
  let V := {z | ∃ i x, x < ω^b ∧ f i (g i x) = z}
  have member (i x) (hx : x < ω^b) : f i (g i x) ∈ S i :=
    (spec i).1 _ ((inside i).mem _ hx)
  refine ⟨V,?_,?_,?_⟩
  · rintro _ ⟨i,x,hx,rfl⟩
    exact mem_iUnion.mpr ⟨i,member _ _ hx⟩
  · intro i
    apply Copia.alta
    exact ⟨fun x => f i (g i x),fun x hx => ⟨⟨i,x,hx,rfl⟩,member _ _ hx⟩,
      fun x y xy hy => (spec i).2 _ _ ((inside i).inc _ _ xy hy) ((inside i).mem _ hy)⟩
  rintro ⟨_,⟨i,x,hx,rfl⟩,_,⟨j,y,hy,rfl⟩,lt,edge⟩
  apply avoid i j x y hx hy _ ⟨lt,edge⟩
  by_contra! eq
  obtain ⟨rfl,rfl⟩ := eq
  exact lt_irrefl _ lt

end RowFree

theorem FiniteForward.cut (s : FiniteForward α C) (H : O.{u} → O.{u} → Prop) :
    FiniteForward α (Cut C H) :=
  fun _ hx => (s _ hx).subset fun _ p => ⟨p.1,p.2.1,p.2.2.1⟩

theorem Layers.cut (s : Layers a b C h) (num : a.card ≤ ℵ₀)
    (front : FiniteForward (ω^a) C) (allowed : OpenColumns (ω^a) H) :
    Layers a b (Cut C H) h := by
  refine ⟨s.pos,s.small,fun x y z xy yz hz e f g => s.tri x y z xy yz hz e.1 f.1 g.1,
    s.mono,s.escape,fun x y xy hy eq c => s.diff _ _ xy hy eq c.1,?_,?_⟩
  · intro x hx
    obtain ⟨n,p⟩ := s.ceiling _ hx
    exact ⟨n,fun y xy hy c => p y xy hy c.1⟩
  intro U sub red
  by_contra! many
  choose k hi high using many
  let S := fun i => Fibra h U (k i)
  let D := fun x y => C x y ∧ ¬ H x y
  have back : BackSmall (ω^a) D := fun _ hy =>
    (allowed _ hy).subset (fun _ p => ⟨p.1,p.2.2⟩)
  have count := (Ordinal.card_le_card s.small.le).trans num
  obtain ⟨V,inc,big,no⟩ := RowFree.preserve count s.pos
    (front.cut (fun x y => ¬ H x y)) back S (fun _ _ h => sub h.1) high
  have into : V ⊆ U := by
    intro x hx
    obtain ⟨_,p⟩ := mem_iUnion.mp (inc hx)
    exact p.1
  have clean : ¬ EdgeOn (· < ·) C V := by
    rintro ⟨x,hx,y,hy,lt,c⟩
    exact no ⟨x,hx,y,hy,lt,c,fun edge => red ⟨x,into hx,y,into hy,lt,c,edge⟩⟩
  obtain ⟨n,bound⟩ := s.few _ (into.trans sub) clean
  exact bound (k n) (hi n) ((big n).subir fun _ p => ⟨p.1,p.2.2⟩)

end Particion592.Rangos
#print axioms Particion592.Rangos.RowFree.preserve
#print axioms Particion592.Rangos.Layers.cut
