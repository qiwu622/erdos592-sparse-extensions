import BudgetTemplate

/-! 每个可数指数都有一个固定的有限后邻图，同时检测一切逐点预算。
允许任意列删边，只要每列删去的源点预算有界。反向只取按单射编号截边。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a α : Ordinal.{u}} {g t : Ordinal.{u} → ℕ}
variable {C H : Ordinal.{u} → Ordinal.{u} → Prop}

def ColumnBound (α : Ordinal.{u}) (g : Ordinal.{u} → ℕ)
    (H : Ordinal.{u} → Ordinal.{u} → Prop) :=
  ∀ y < α, ∃ d, ∀ x < y, d < g x → H x y

def Universal (a : Ordinal.{u}) (C : Ordinal.{u} → Ordinal.{u} → Prop) :=
  TriangleFreeAt (ω^a) C ∧ FiniteForward (ω^a) C ∧
    ∀ g, ¬ BudgetRamsey (ω^a) g → ∀ H, ColumnBound (ω^a) g H → BadAt a (Cut C H)

theorem by_index (inj : InjOn t (Iio α)) (C : Ordinal.{u} → Ordinal.{u} → Prop)
    (g : Ordinal.{u} → ℕ) : Capped α (Cut C (fun x y => t y < g x)) g := by
  classical
  let u (i : ℕ) := if h : ∃ y < α, t y = i then h.choose else 0
  have inv (y) (hy : y < α) : u (t y) = y := by
    have w : ∃ z < α, t z = t y := ⟨y,hy,rfl⟩
    unfold u
    rw [dite_eq_left w]
    exact inj w.choose_spec.1 hy w.choose_spec.2
  intro x _
  refine ⟨(Finset.range (g x)).image u,Finset.card_image_le.trans (by rw [Finset.card_range]),?_⟩
  intro y _ hy v
  exact Finset.mem_image.mpr ⟨t y,Finset.mem_range.mpr v.2,inv y hy⟩

theorem universal_exists (num : a.card ≤ ℵ₀) : ∃ C, Universal a C := by
  classical
  obtain ⟨e,enum⟩ := count_power num
  obtain ⟨C,tri,front,all⟩ := fixed_template num enum
  refine ⟨C,tri,front,?_⟩
  intro g bad H h
  let t y := if v : y < ω^a then (h y v).choose else 0
  let f := BudgetReindex.shrink (t ∘ e)
  have small : ¬ BudgetRamsey (ω^a) (f ∘ g) := by
    apply budget_transfer num bad
    intro d
    obtain ⟨M,u⟩ := BudgetReindex.bounded (t ∘ e) d
    exact ⟨M,fun x hx => u (g x) hx⟩
  refine ⟨fun _ _ _ u v w l m n => tri _ _ _ u v w l.1 m.1 n.1,?_⟩
  intro U sub big
  obtain ⟨x,hx,y,hy,lt,ed,p⟩ := (all _ small).2 U sub big
  have ylt : y < ω^a := sub hy
  have ty : t y < g x :=
    BudgetReindex.change e (indice e) t y (igual enum ylt) (n:=g x) p
  rw [show t y = (h y ylt).choose from dite_eq_left ylt] at ty
  exact ⟨x,hx,y,hy,lt,ed,(h y ylt).choose_spec x lt ty⟩

theorem Universal.index (s : Universal a C) (g : Ordinal.{u} → ℕ) (inj : InjOn t (Iio (ω^a))) :
    BadAt a (Cut C (fun x y => t y < g x)) ↔ ¬ BudgetRamsey (ω^a) g :=
  ⟨fun b => (budget_edges_iff _ _).mpr ⟨_,b,by_index inj C g⟩,
    fun bad => s.2.2 _ bad _ (fun y _ => ⟨t y,fun _ _ => id⟩)⟩

theorem Universal.columns (s : Universal a C) (num : a.card ≤ ℵ₀) (g : Ordinal.{u} → ℕ) :
    (∀ H, ColumnBound (ω^a) g H → BadAt a (Cut C H)) ↔ ¬ BudgetRamsey (ω^a) g := by
  obtain ⟨e,enum⟩ := count_power num
  exact ⟨fun h => (s.index g (enum_inj enum)).mp (h _ (fun y _ => ⟨indice e y,fun _ _ => id⟩)),
    s.2.2 g⟩

theorem universal_test (num : a.card ≤ ℵ₀) :
    ∃ C, Universal a C ∧ ∀ (g t : Ordinal.{u} → ℕ), InjOn t (Iio (ω^a)) →
      (BadAt a (Cut C (fun x y => t y < g x)) ↔ ForwardBad a ∧ BudgetGap a g) := by
  obtain ⟨C,s⟩ := universal_exists num
  exact ⟨C,s,fun g _ h => (s.index g h).trans (all_budget_reduction num)⟩

end Independent592
#print axioms Independent592.universal_exists
#print axioms Independent592.Universal.columns
#print axioms Independent592.universal_test
