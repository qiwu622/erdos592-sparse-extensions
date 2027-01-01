import BudgetObstructions
import BudgetScales

/-!
后继指数反向。首层的秩若为极限，在一个格内使用 b+2 秩的副本。
首层的秩若为 c+1，格内以任意单调、纤维秩不足 c 的函数作第三标号。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje Particion592.Modelos.Cube
open BudgetObstructions
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a b c α : O.{u}} {e : ℕ → O.{u}} {g : O.{u} → ℕ}

theorem capped_of_lt (enum : Tiene e α) {C : O.{u} → O.{u} → Prop}
    (cut : ∀ x y, C x y → indice e y < g x) : Capped α C g := by
  intro x _
  refine ⟨(Finset.range (g x)).image e,Finset.card_image_le.trans (by rw [Finset.card_range]),?_⟩
  intro y _ hy s
  exact Finset.mem_image.mpr ⟨indice e y,Finset.mem_range.mpr (cut x y s),igual enum hy⟩

/-- 一张与预算无关的有限后邻图。只在最后以右端编号截边。 -/
def Template (a : O.{u}) (e : ℕ → O.{u}) (P : (O.{u} → ℕ) → Prop) :=
  ∃ C, TriangleFreeAt (ω^a) C ∧ FiniteForward (ω^a) C ∧
    ∀ g, P g → BadAt a (Cut C (fun x y => indice e y < g x))

theorem Template.build {P : (O.{u} → ℕ) → Prop} {C : O.{u} → O.{u} → Prop}
    (tri : TriangleFreeAt (ω^a) C) (front : FiniteForward (ω^a) C)
    (hit : ∀ g, P g → ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U →
      EdgeOn (· < ·) (Cut C (fun x y => indice e y < g x)) U) : Template a e P :=
  ⟨C,tri,front,fun g p => ⟨fun _ _ _ u v w l m n => tri _ _ _ u v w l.1 m.1 n.1,hit g p⟩⟩

theorem Template.bad {P : (O.{u} → ℕ) → Prop}
    (t : Template a e P) (enum : Tiene e (ω^a)) (p : P g) :
    ¬ Independent592.BudgetRamsey (ω^a) g := by
  obtain ⟨C,_,_,h⟩ := t
  exact (Independent592.budget_edges_iff _ _).mpr
    ⟨_,h g p,capped_of_lt enum (fun _ _ v => v.2)⟩

theorem escaping_grid {S : Set O.{u}} (big : Alta (· < ·) (b+2) S)
    (low : ∀ d, ¬ Alta (· < ·) b {x | x ∈ S ∧ g x ≤ d}) : Escaping (· < ·) g S := by
  obtain ⟨U,sub,high,sep⟩ := split_power big
  have lt (i j : ℕ) : ω*(i:O.{u})+(j:O.{u}) < ω^(2:O.{u}) := by
    rw [← one_add_one_eq_two,opow_add,opow_one]
    exact block_lt i (natCast_lt_omega0 j)
  let p (i j : ℕ) : Iio (ω^(2:O.{u})) := ⟨_,lt i j⟩
  have choosePt (i j : ℕ) : ∃ x ∈ U (p i j), i+j < g x := by
    by_contra! h
    exact low _ ((high (p i j)).subir fun _ m => ⟨sub _ m,h _ m⟩)
  choose v mem more using choosePt
  refine ⟨v,fun i j => ⟨sub _ (mem i j),more i j⟩,?_,?_⟩
  · intro i j l h
    exact sep (p i j) (p i l) ((add_lt_add_iff_left (ω*(i:O.{u}))).mpr (Nat.cast_lt.mpr h))
      _ (mem i j) _ (mem i l)
  intro i k h j l
  exact sep (p i j) (p k l) (next_block h (natCast_lt_omega0 j)) _ (mem i j) _ (mem k l)

namespace Slices
variable {s : Slices a}

theorem fail (q : ¬ s.Grid g) :
    ∃ N, ∀ i > N, ∃ b < a, ∃ m, ∀ j > m, ∀ d, ¬ Alta (· < ·) b {x | x ∈ s.cell i j ∧ g x ≤ d} := by
  unfold Grid good at q
  push Not at q
  exact q

theorem limit_template (s : Slices a) (lim : Limite a) (enum : Tiene e (ω^(a+1))) :
    Template (a+1) e (fun g => ¬ s.Grid g) := by
  let C := RecordGap.Blue (fun x y : O.{u} => x < y) e (indice e) s.row s.part
  refine Template.build (C:=C) (fun _ _ _ _ _ _ => RecordGap.triangle)
    (capped_of_lt (g:=RecordGap.stop s.row s.part (indice e))
      enum (fun _ _ t => RecordGap.index_lt t)).finite ?_
  intro g q U sub big
  obtain ⟨N,thin⟩ := fail q
  have o : RecordGap.OrderData (fun x y : O.{u} => x < y) :=
    ⟨wellFounded_lt,fun h k => lt_asymm h k,fun h k => h.trans k,lt_trichotomy⟩
  apply delay_hits (S:=U) (g:=g) (t:=s.part) (c:=indice e) (e:=e) o (fun _ hx _ hy => s.mono _ (sub hx) _ (sub hy))
    (fun _ hx _ y => enum _ ((le_of_not_gt y).trans_lt (sub hx))) (fun _ hx => igual enum (sub hx))
  intro n
  obtain ⟨i,ni,row⟩ := s.abundance sub big (max N n)
  obtain ⟨b,hb,m,low⟩ := thin i ((le_max_left _ _).trans_lt ni)
  refine ⟨i,(le_max_right _ _).trans_lt ni,?_⟩
  intro k
  have l : b+2 < a := by
    rw [← one_add_one_eq_two,← add_assoc]
    exact lim.gap _ (lim.gap _ hb)
  obtain ⟨j,r,chunk⟩ := s.inside sub row l (max m k)
  refine ⟨j,(le_max_right _ _).trans_lt r,escaping_grid (b:=b) ?_ ?_⟩
  · exact chunk.subir fun _ hx => ⟨hx.1.1,hx.1.2,hx.2⟩
  intro d h
  exact low j ((le_max_left _ _).trans_lt r) d
    (h.subir fun _ hx => ⟨⟨⟨sub hx.1.1,hx.1.2.1⟩,hx.1.2.2⟩,hx.2⟩)

theorem limit_blue (lim : Limite a) (enum : Tiene e (ω^(a+1))) (q : ¬ s.Grid g) :
    ¬ Independent592.BudgetRamsey (ω^(a+1)) g :=
  (limit_template s lim enum).bad enum q

theorem next_template {s : Slices (c+1)} (p : 1 < c) (enum : Tiene e (ω^(c+1+1)))
    (z : O.{u} → ℕ) (asc : ∀ i j, Sube z (s.cell i j))
    (small : ∀ i j k, ¬ Alta (· < ·) c (Fibra z (s.cell i j) k)) :
    Template (c+1+1) e (fun g => ¬ s.Grid g) := by
  let C := Fence (indice e) s.row s.part z z
  refine Template.build (C:=C) (fun _ _ _ _ _ _ => fence_tri)
    (capped_of_lt (g:=z) enum (fun _ _ t => t.2.2.2.1)).finite ?_
  intro g q U sub big
  obtain ⟨N,thin⟩ := fail q
  suffices EdgeOn (· < ·) (Fence (indice e) s.row s.part z g) U by
    obtain ⟨x,hx,y,hy,lt,i,j,k,l,m⟩ := this
    exact ⟨x,hx,y,hy,lt,⟨i,j,k,l,l⟩,m⟩
  apply fence_hits (S:=U)
  · intro x hx y hy f
    by_contra! l
    rcases l.eq_or_lt with rfl|t
    · exact (lt_irrefl _ f)
    exact f.not_ge (s.mono _ (sub hy) _ (sub hx) t)
  intro n
  obtain ⟨i,ni,row⟩ := s.abundance sub big (max N n)
  obtain ⟨b,hb,m,low⟩ := thin i ((le_max_left _ _).trans_lt ni)
  have le : b ≤ c := by rw [← Order.succ_eq_add_one] at hb; exact Order.le_of_lt_succ hb
  let V j := Fibra s.part (Fibra s.row U i) j
  have vs j : V j ⊆ s.cell i j := fun _ t => ⟨⟨sub t.1.1,t.1.2⟩,t.2⟩
  have many (d : ℕ) : ∃ j > d, Alta (· < ·) c (V j) :=
    s.inside sub row (lt_add_of_pos_right _ zero_lt_one) d
  refine ⟨i,(le_max_right _ _).trans_lt ni,?_,?_⟩
  · intro k
    obtain ⟨j,gt,h⟩ := many (max m k)
    refine ⟨j,(le_max_right _ _).trans_lt gt,?_⟩
    intro d
    have tail := h.above (vs j) (small i j) d
    have found : ∃ x ∈ above z (V j) d, d < g x := by
      by_contra! bounded
      exact low j ((le_max_left _ _).trans_lt gt) d
        ((tail.bajar le).subir fun x t => ⟨vs j t.1,bounded x t⟩)
    obtain ⟨x,⟨⟨⟨hx,f⟩,t⟩,z'⟩,u⟩ := found
    exact ⟨x,hx,f,t,z',u⟩
  obtain ⟨j,_,h⟩ := many 0
  obtain ⟨k,_,v⟩ := tail_from_high z (fun _ hx _ hy => asc i j _ (vs j hx) _ (vs j hy))
    (fun k r => small i j k (r.subir fun _ t => ⟨vs j t.1,t.2⟩)) h p 0
  refine ⟨k,?_⟩
  intro d
  obtain ⟨y,t,ct⟩ := ilimitado v enum (fun _ w => sub w.1.1.1) d
  exact ⟨y,t.1.1.1,t.1.1.2,t.2,ct⟩

theorem next_blue {s : Slices (c+1)} (p : 1 < c) (enum : Tiene e (ω^(c+1+1)))
    (z : O.{u} → ℕ) (asc : ∀ i j, Sube z (s.cell i j))
    (small : ∀ i j k, ¬ Alta (· < ·) c (Fibra z (s.cell i j) k)) (q : ¬ s.Grid g) :
    ¬ Independent592.BudgetRamsey (ω^(c+1+1)) g :=
  (next_template p enum z asc small).bad enum q
end Slices
end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.Slices.limit_blue
#print axioms Particion592.Rangos.BudgetRows.Slices.next_blue
