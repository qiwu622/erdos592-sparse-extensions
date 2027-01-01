import OrdinalOptimal

/-! 从任意无穷目标集合序列中同时选点。目标集无需共尾，但需要按序分离。 -/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {α a : O.{u}} {C : O.{u} → O.{u} → Prop}

theorem FiniteForward.pull (q : FiniteForward α C) {e} (k : Inside α e) :
    FiniteForward α (fun i j => C (e i) (e j)) := by
  intro x hx
  apply Set.Finite.of_finite_image (f := e)
  · apply (q _ (k.mem x hx)).subset
    rintro _ ⟨y,⟨xy,hy,c⟩,rfl⟩
    exact ⟨k.inc _ _ xy hy,k.mem _ hy,c⟩
  intro i hi j hj eq
  rcases lt_trichotomy i j with lt|t|lt
  · exact ((k.inc _ _ lt hj.2.1).ne eq).elim
  · exact t
  exact ((k.inc _ _ lt hi.2.1).ne eq.symm).elim

theorem FiniteForward.select (q : FiniteForward α C)
    (T : ℕ → Set O.{u}) (sub : ∀ n, T n ⊆ Iio α) (inf : ∀ n, (T n).Infinite)
    (sep : ∀ i j, i < j → ∀ x ∈ T i, ∀ y ∈ T j, x < y) :
    ∃ g : ℕ → O.{u}, StrictMono g ∧ (∀ i, g i ∈ T i) ∧ ∀ i j, i < j → ¬ C (g i) (g j) := by
  classical
  let N := fun x => {y | x < y ∧ y < α ∧ C x y}
  let A := {S : Set O.{u} // S.Finite}
  have pick (i : ℕ) (S : A) : ∃ x ∈ T i, x ∉ S.val := by
    by_contra! all
    exact inf i (S.property.subset (fun _ hx => all _ hx))
  choose f rule using pick
  let state : ℕ → A := Nat.rec ⟨∅,finite_empty⟩ fun i S =>
    ⟨S.val ∪ N (f i S),S.property.union (q _ (sub i (rule i S).1))⟩
  let g := fun i => f i (state i)
  have step (i : ℕ) : (state (i+1)).val = (state i).val ∪ N (g i) := rfl
  have grow : Monotone (fun i => (state i).val) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact subset_union_left
  have mem (i) : g i ∈ T i := (rule i (state i)).1
  have mono : StrictMono g := fun i j ij => sep i j ij _ (mem i) _ (mem j)
  refine ⟨g,mono,mem,?_⟩
  intro i j ij blue
  apply (rule j (state j)).2
  apply (show (state (i+1)).val ⊆ (state j).val from grow ij)
  rw [step]
  exact Or.inr ⟨mono ij,sub j (mem j),blue⟩

theorem forward_power {γ : O.{u}} (num : γ.card ≤ ℵ₀)
    (bad : ¬ Independent592.Classified (ω^γ)) :
    ∃ C, BadAt (ω^γ) C ∧ FiniteForward (ω^(ω^γ)) C ∧
      ∀ t, Independent592.Avoiding (ω^(ω^γ)) C t ↔ t < ω^(ω^γ) := by
  have no : ¬ Admisible γ := fun h =>
    bad ((Independent592.classified_candidate _).mpr (.inr (.inr ⟨_,rfl,h⟩)))
  have pos := lt_of_le_of_ne zero_le (Ne.symm (show γ ≠ 0 from fun eq => no (.inl eq)))
  have lim : Limite (ω^γ) := by
    refine ⟨(opow_pos _ omega0_pos).ne',?_⟩
    rintro ⟨b,eq⟩
    have lt : b < ω^γ := eq.symm ▸ lt_add_of_pos_right _ zero_lt_one
    exact (isPrincipal_add_omega0_opow _ lt (Independent592.Margin.unit_lt pos)).ne eq.symm
  obtain ⟨_,C,_,s,k⟩ := LayerProof.layers_of_inadmissible (de_cardinal num) no
  exact ⟨C,s.bad,k,fun _ => (Independent592.avoiding_iff s).trans
    ⟨window_lt,fun lt => s.limit_windows lim lt⟩⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.FiniteForward.select
#print axioms Particion592.Rangos.forward_power
