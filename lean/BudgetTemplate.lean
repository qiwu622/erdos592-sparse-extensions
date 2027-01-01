import BudgetUniform
import BudgetReindex

/-!
同一张有限后邻图同时适用于所有预算。首先固定枚举。若没有可行预算，
空图就满足全称命题。否则只需按指数分一次情形。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open Particion592.Rangos.BudgetRows
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}} {e : ℕ → Ordinal.{u}} {g h : Ordinal.{u} → ℕ}

theorem BudgetGap.transfer (s : BudgetGap a g)
    (sub : ∀ d : ℕ, ∃ m, ∀ x, h x ≤ d → g x ≤ m) : BudgetGap a h := by
  rcases s with ⟨lim,b,hb,q⟩|⟨c,rfl,p,q⟩
  · refine .inl ⟨lim,b,hb,?_⟩
    intro d high
    obtain ⟨m,u⟩ := sub d
    exact q m (high.subir (fun _ t => ⟨t.1,u _ t.2⟩))
  refine .inr ⟨c,rfl,p,?_⟩
  intro w
  apply q
  intro n
  obtain ⟨i,l,r⟩ := w n
  refine ⟨i,l,?_⟩
  intro b hb l hl
  obtain ⟨v,hv,d,big⟩ := r b hb l hl
  obtain ⟨m,u⟩ := sub d
  refine ⟨v,hv,m,big.subir ?_⟩
  rintro x ⟨k,j,t,o,z⟩
  exact ⟨k,j,t,o,u x z⟩

theorem budget_transfer (num : a.card ≤ ℵ₀) (bad : ¬ BudgetRamsey (ω^a) g)
    (sub : ∀ d : ℕ, ∃ m, ∀ x, h x ≤ d → g x ≤ m) : ¬ BudgetRamsey (ω^a) h := by
  obtain ⟨f,s⟩ := (all_budget_reduction num).mp bad
  exact (all_budget_reduction num).mpr ⟨f,s.transfer sub⟩

theorem principal_template (num : a.card ≤ ℵ₀) (absorb : ∀ b < a, b+a=a)
    (bad : ForwardBad a) (e : ℕ → Ordinal.{u}) : Template a e (LowRank a) := by
  obtain ⟨C,s,front⟩ := bad
  refine ⟨C,s.1,front,?_⟩
  rintro g ⟨b,lt,small⟩
  have pos : 0 < b := by
    by_contra! z
    have eq := le_antisymm z zero_le
    subst b
    apply small (g 0)
    rw [Alta]
    exact ⟨⟨0,opow_pos _ omega0_pos,le_rfl⟩,fun _ h => (h.not_ge zero_le).elim⟩
  apply s.rank_cut num front pos (absorb _ lt)
  intro y hy t
  exact small (indice e y) (t.subir fun _ u => ⟨u.1.trans hy,le_of_not_gt u.2⟩)

theorem limit_template (num : a.card ≤ ℵ₀) (lim : Limite a) (bad : ForwardBad a)
    (enum : Tiene e (ω^a)) : Template a e (LowRank a) := by
  rcases quitar a lim.1 with ⟨d,rfl⟩|⟨x,y,rfl,le⟩
  · exact principal_template num (fun _ t => add_omega0_opow t) bad e
  have nz : y ≠ 0 := by
    rintro rfl
    exact lim.2 ⟨x,by rw [opow_zero]⟩
  have big : ω ≤ ω^y := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr nz)
  have two : (2:Ordinal.{u}) < ω^y :=
    lt_of_lt_of_le (by simpa using (natCast_lt_omega0 2 : (↑(2:ℕ):Ordinal.{u}) < ω)) big
  exact split_template lim two.le (by rwa [add_omega0_opow two]) enum

theorem successor_template (ha : 2 < a) (enum : Tiene e (ω^(a+1))) :
    Template (a+1) e (fun g => ¬ Wide a g) := by
  by_cases s : ∃ c, a = c+1
  · obtain ⟨c,rfl⟩ := s
    have h : (1:Ordinal.{u}) < c := by
      by_contra! k
      apply ha.not_ge
      rw [← one_add_one_eq_two]
      gcongr
    let D := levels (zero_lt_one.trans h) (cabe (cabe enum))
    obtain ⟨C,tri,fin,q⟩ := Slices.next_template (s:=(quotient c).slice) h enum
      (third c D) (third_mono D) (third_thin D)
    exact ⟨C,tri,fin,fun g v => q g (fun t => v ((wide_iff (quotient c)).mpr t))⟩
  have p := zero_lt_two.trans ha
  let B := levels p (cabe enum)
  obtain ⟨C,tri,fin,q⟩ := Slices.limit_template B.slice ⟨p.ne',s⟩ enum
  exact ⟨C,tri,fin,fun g v => q g (fun t => v ((wide_iff B).mpr t))⟩

theorem fixed_template (num : a.card ≤ ℵ₀) (enum : Tiene e (ω^a)) :
    Template a e (fun g => ¬ BudgetRamsey (ω^a) g) := by
  by_cases existsBad : ∃ g, ¬ BudgetRamsey (ω^a) g
  · obtain ⟨_,miss⟩ := existsBad
    obtain ⟨f,⟨lim,_⟩|⟨d,rfl,p,_⟩⟩ := (all_budget_reduction num).mp miss
    · obtain ⟨C,tri,fin,q⟩ := limit_template num lim f enum
      refine ⟨C,tri,fin,fun g v => q g ((all_limit_budget num lim).mp v).2⟩
    obtain ⟨C,tri,fin,q⟩ := successor_template p enum
    exact ⟨C,tri,fin,fun g v => q g (fun w => v ((successor_budget num p).mpr w))⟩
  exact ⟨fun _ _ => False,fun _ _ _ _ _ _ h => h.elim,
    fun _ _ => Set.finite_empty.subset (fun _ h => h.2.2.elim),
    fun g v => (existsBad ⟨g,v⟩).elim⟩

end Independent592
#print axioms Independent592.budget_transfer
#print axioms Independent592.fixed_template
