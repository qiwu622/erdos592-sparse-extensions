import BudgetGridBad
import BudgetPivot

/-!
可分解极限指数。若各次水平集都有同一个较小的秩界，可再把预算截到商块的编号。
在左侧保留一个有界的逃逸网格，在右侧保留任意晚的固定商块内无界编号的点。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a b : O.{u}} {e : ℕ → O.{u}} {g p f : O.{u} → ℕ}

theorem low_min (h : LowRank a g) (k : LowRank a p) :
    LowRank a (fun x => min (g x) (p x)) := by
  obtain ⟨b,hb,v⟩ := h
  obtain ⟨c,hc,w⟩ := k
  refine ⟨max b c,max_lt hb hc,?_⟩
  intro d q
  rcases q.dos_colores {x | g x ≤ d} with l|r
  · exact v d ((l.bajar (le_max_left _ _)).subir fun _ t => ⟨t.1.1,t.2⟩)
  exact w d ((r.bajar (le_max_right _ _)).subir fun x t =>
    ⟨t.1.1,(min_le_iff.mp t.1.2).resolve_left t.2⟩)

theorem bounded_grid (lim : Limite a) (low : LowRank a g)
    {U : Set O.{u}} (sub : U ⊆ Iio (ω^a)) (big : Alta (· < ·) a U) :
    ∃ u ∈ U, BudgetObstructions.Escaping (· < ·) g (fun x => x ∈ U ∧ x < u) := by
  obtain ⟨d,h,v⟩ := low
  have l : d+2 < a := by
    rw [← one_add_one_eq_two,← add_assoc]
    exact lim.gap _ (lim.gap _ h)
  cases big.bloques l 2 with
  | paso i j order k z =>
    cases z with
    | paso s _ _ w _ =>
      obtain ⟨u,hu⟩ := w.hay
      refine ⟨u,j (s hu),escaping_grid (k.subir fun x t => ⟨i t,order _ t u (s hu)⟩) ?_⟩
      exact fun n high => v n (high.subir fun _ t => ⟨sub t.1.1,t.2⟩)

theorem pivot_template (lim : Limite a) (enum : Tiene e (ω^a))
    (thin : LowRank a p) (mono : Sube f (Iio (ω^a)))
    (rich : ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U → BudgetPivot.Targets (indice e) f p U) :
    Template a e (LowRank a) := by
  let C := BudgetPivot.Edge (fun x y : O.{u} => x < y) e (indice e) f p p
  have o : RecordGap.OrderData (fun x y : O.{u} => x < y) :=
    ⟨wellFounded_lt,fun h k => lt_asymm h k,fun h k => h.trans k,lt_trichotomy⟩
  refine Template.build (C:=C) (fun _ _ _ _ _ _ => BudgetPivot.triangle o)
    (capped_of_lt (g:=p) enum (fun _ _ t => t.2.1)).finite ?_
  intro g low U sub big
  obtain ⟨x,hx,y,hy,lt,i,j,k,z⟩ := BudgetPivot.hits o (fun _ hx _ hy => mono _ (sub hx) _ (sub hy))
    (fun _ hx _ y => enum _ ((le_of_not_gt y).trans_lt (sub hx))) (rich U sub big)
    (bounded_grid lim (low_min low thin) sub big)
  exact ⟨x,hx,y,hy,lt,⟨i,j,j,z⟩,k⟩

theorem pivot_bad (lim : Limite a) (enum : Tiene e (ω^a)) (low : LowRank a g)
    (thin : LowRank a p) (mono : Sube f (Iio (ω^a)))
    (rich : ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U → BudgetPivot.Targets (indice e) f p U) :
    ¬ Independent592.BudgetRamsey (ω^a) g :=
  (pivot_template lim enum thin mono rich).bad enum low

theorem split_template (lim : Limite (a+b)) (hb : 2 ≤ b) (ab : 2+b ≤ a)
    (enum : Tiene e (ω^(a+b))) :
    Template (a+b) e (LowRank (a+b)) := by
  have pb : 0 < b := zero_lt_two.trans_le hb
  let q := fun x => x/(ω^a)
  let f := fun x => tramo e (ω^b) (q x)
  let p := fun x => indice e (q x)
  have asc : Sube f (Iio (ω^(a+b))) := fun _ _ _ hy v =>
    tramo_le (superior enum) (Ordinal.div_le_left v.le _) (cociente a hy)
  have gap : a+1 < a+b := (add_lt_add_iff_left a).mpr
    ((show (1:O.{u}) < 2 from one_lt_two).trans_le hb)
  have label x (hx : x < ω^(a+b)) : q x = e (p x) :=
    (igual (superior enum) (cociente a hx)).symm
  have thin : LowRank (a+b) p := by
    refine ⟨a+1,gap,?_⟩
    intro n h
    obtain ⟨k,_,w⟩ := h.pocos_colores p (n+1) (fun _ t => Nat.lt_succ_of_le t.2)
    have eq x (hx : x ∈ Fibra p {x | x < ω^(a+b) ∧ p x ≤ n} k) : q x = e k :=
      (label x hx.1.1).trans (congrArg e hx.2)
    have le := w.cota (fun x => x%(ω^a)) (ω^a) (fun _ _ => mod_lt _ (opow_pos _ omega0_pos).ne')
      (fun _ hx _ hy v => resto v ((eq _ hx).trans (eq _ hy).symm))
    exact ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right a zero_lt_one)).not_ge le
  have small (i) : ¬ Alta (· < ·) (a+b) (Fibra f (Iio (ω^(a+b))) i) := by
    intro h
    obtain ⟨x,hx,rfl⟩ := h.hay
    refine fibras pb ?_ (numTramo (superior enum) (cociente a hx)).2 h
    intro y hy
    exact (numTramo (superior enum) (cociente a hy.1)).1.trans_eq (congrArg e hy.2)
  refine pivot_template lim enum thin asc ?_
  intro U sub big n
  obtain ⟨i,hi,r⟩ := tail_from_high f (fun _ hx _ hy => asc _ (sub hx) _ (sub hy))
    (fun j h => small j (h.subir fun _ t => ⟨sub t.1,t.2⟩)) big gap n
  obtain ⟨x,hx,fx⟩ := r.hay
  have t : e i < ω^b := fx ▸ (show e (f x) < ω^b from
    (numTramo (superior enum) (cociente a (sub hx))).2)
  obtain ⟨o,w⟩ := many_rank (r.bajar (show a ≤ a+1 from le_self_add)) pb ab
    (fun y hy => by rw [← hy.2]; exact (numTramo (superior enum) (cociente a (sub hy.1))).1) t
  refine ⟨i,hi,indice e o,?_⟩
  intro m
  obtain ⟨y,h,l⟩ := ilimitado (w.bajar one_lt_two.le) enum (fun _ hy => sub hy.1.1) m
  exact ⟨y,h.1.1,h.1.2,congrArg (indice e) h.2,l⟩

theorem split_blue (lim : Limite (a+b)) (hb : 2 ≤ b) (ab : 2+b ≤ a)
    (enum : Tiene e (ω^(a+b))) (low : LowRank (a+b) g) :
    ¬ Independent592.BudgetRamsey (ω^(a+b)) g :=
  (split_template lim hb ab enum).bad enum low

end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.pivot_bad
#print axioms Particion592.Rangos.BudgetRows.split_blue
