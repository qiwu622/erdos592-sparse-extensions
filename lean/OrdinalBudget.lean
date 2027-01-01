import OrdinalThinCut
import RecordWitness

/-!
任给每点的自然数预算，只要求每个有界次水平集有限。把同一个见证限制在
任意每列仅缺有限条边的图内，可以同时保留分层阈值与最优区间长度。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a b α : O.{u}} {C H : O.{u} → O.{u} → Prop} {g h : O.{u} → ℕ}

def ProperBudget (α : O.{u}) (g : O.{u} → ℕ) :=
  ∀ n, {x | x < α ∧ g x ≤ n}.Finite

def Capped (α : O.{u}) (C : O.{u} → O.{u} → Prop) (g : O.{u} → ℕ) :=
  ∀ x < α, ∃ L : Finset O.{u}, L.card ≤ g x ∧ ∀ y, x < y → y < α → C x y → y ∈ L

def Robust (a : O.{u}) (C : O.{u} → O.{u} → Prop) :=
  ∀ H, OpenColumns (ω^a) H → BadAt a (Cut C H)

theorem Capped.finite (s : Capped α C g) : FiniteForward α C := by
  intro x hx
  obtain ⟨L,_,p⟩ := s x hx
  exact L.finite_toSet.subset (fun _ y => p _ y.1 y.2.1 y.2.2)

theorem enum_budget {e : ℕ → O.{u}} (enum : Tiene e α) :
    ProperBudget α (indice e) := by
  intro n
  apply ((Finset.range (n+1)).finite_toSet.image e).subset
  rintro x ⟨hx,h⟩
  exact ⟨indice e x,Finset.mem_range.mpr (Nat.lt_succ_of_le h),igual enum hx⟩

theorem budget_host {e : ℕ → O.{u}} (enum : Tiene e α) (p : ProperBudget α g) :
    ∃ H, OpenColumns α H ∧ ∀ C, Capped α (Cut C H) g := by
  classical
  refine ⟨fun x y => indice e y < g x,?_,?_⟩
  · intro y hy
    exact (p (indice e y)).subset fun _ t => ⟨t.1.trans hy,le_of_not_gt t.2⟩
  intro C x _
  refine ⟨(Finset.range (g x)).image e,Finset.card_image_le.trans (by rw [Finset.card_range]),?_⟩
  intro y _ hy c
  exact Finset.mem_image.mpr ⟨indice e y,Finset.mem_range.mpr c.2,igual enum hy⟩

theorem BadAt.robust (s : BadAt a C) (num : a.card ≤ ℵ₀) (front : FiniteForward (ω^a) C) :
    Robust a C := by
  intro H allowed
  refine ⟨fun x y z xy yz hz e f g => s.1 x y z xy yz hz e.1 f.1 g.1,?_⟩
  intro U sub big
  by_cases z : a = 0
  · subst a
    obtain ⟨x,hx,y,hy,xy,_⟩ := s.2 U sub big
    have lt : y < ω^(0:O.{u}) := sub hy
    rw [opow_zero,Order.lt_one_iff] at lt
    exact (xy.not_ge (lt.le.trans zero_le)).elim
  have pos : 0 < a := lt_of_le_of_ne zero_le (Ne.symm z)
  let D := fun x y => C x y ∧ ¬ H x y
  have back : BackSmall (ω^a) D := fun _ hy =>
    (allowed _ hy).subset (fun _ p => ⟨p.1,p.2.2⟩)
  obtain ⟨V,_,large,no⟩ := RowFree.preserve num pos
    (front.cut (fun x y => ¬ H x y)) back (fun _ => U) (fun _ => sub) (fun _ => big)
  obtain ⟨x,hx,y,hy,lt,c⟩ := s.2 _ (inter_subset_right.trans sub) (large 0)
  exact ⟨x,hx.2,y,hy.2,lt,c,by
    by_contra h
    exact no ⟨x,hx.1,y,hy.1,lt,c,h⟩⟩

theorem robust_iff (num : a.card ≤ ℵ₀) : (∃ C, Robust a C) ↔ ForwardBad a := by
  refine ⟨?_,fun ⟨C,s,k⟩ => ⟨C,s.robust num k⟩⟩
  rintro ⟨C,r⟩
  obtain ⟨e,he⟩ := count_power num
  obtain ⟨H,p,b⟩ := budget_host he (enum_budget he)
  exact ⟨_,r H p,(b C).finite⟩

theorem capped_iff (num : a.card ≤ ℵ₀) (p : ProperBudget (ω^a) g) :
    (∃ C, BadAt a C ∧ Capped (ω^a) C g) ↔ ForwardBad a := by
  refine ⟨fun ⟨C,s,k⟩ => ⟨C,s,k.finite⟩,?_⟩
  rintro ⟨C,s,k⟩
  obtain ⟨H,q,b⟩ := budget_host (count_power num).choose_spec p
  exact ⟨_,s.robust num k H q,b C⟩

end Particion592.Rangos

namespace Independent592
open Particion592.Rangos
universe u
variable {a α t : O.{u}} {C : O.{u} → O.{u} → Prop} {g : O.{u} → ℕ}

def AllCuts (a : O.{u}) :=
  ∃ b C h, Layers a b C h ∧ FiniteForward (ω^a) C ∧
    ∀ H, OpenColumns (ω^a) H → Layers a b (Cut C H) h ∧
      ∀ t, Avoiding (ω^a) (Cut C H) t ↔ LengthOK a t

theorem Avoiding.cut (p : Avoiding α C t) (H : O.{u} → O.{u} → Prop) :
    Avoiding α (Cut C H) t := by
  intro e k F sub l hl
  obtain ⟨i,hi,lt,red,free⟩ := p e k F sub l hl
  refine ⟨i,hi,lt,?_,fun x hx y hy => ⟨(free _ hx _ hy).1,fun c => (free _ hx _ hy).2 c.1⟩⟩
  rintro ⟨x,hx,y,hy,xy,c⟩
  exact red ⟨x,hx,y,hy,xy,c.1⟩

theorem optimal_all_cuts (num : a.card ≤ ℵ₀) (s : OptimalForward a) : AllCuts a := by
  obtain ⟨b,C,h,k,front,w⟩ := s
  refine ⟨b,C,h,k,front,?_⟩
  intro H op
  have q := k.cut num front op
  refine ⟨q,fun t => ⟨fun win => ?_,fun p => ((w _).mpr p).cut H⟩⟩
  exact length_required ((Order.one_le_iff_ne_zero.mpr q.pos.ne').trans_lt q.small)
    ⟨_,q.bad,avoiding_implies win⟩

theorem budget_witness (num : a.card ≤ ℵ₀) (bad : ¬ Classified a) (ne : a ≠ 3)
    (p : ProperBudget (ω^a) g) :
    ∃ b C h, Layers a b C h ∧ Capped (ω^a) C g ∧
      ∀ t, Avoiding (ω^a) C t ↔ LengthOK a t := by
  obtain ⟨_,C,_,_,_,all⟩ := optimal_all_cuts num (forward_universal num bad ne)
  obtain ⟨H,q,cap⟩ := budget_host (count_power num).choose_spec p
  exact ⟨_,_,_,(all H q).1,cap C,(all H q).2⟩

end Independent592
#print axioms Particion592.Rangos.BadAt.robust
#print axioms Particion592.Rangos.robust_iff
#print axioms Particion592.Rangos.capped_iff
#print axioms Independent592.optimal_all_cuts
#print axioms Independent592.budget_witness
