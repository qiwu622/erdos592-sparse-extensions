import BudgetFamily

/-! 任意有限族可取逐点最小预算。即使每个有限前缀都可严格共用一张坏图，
可数全族也未必能在允许各项加常数的意义下共用。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open Particion592.Rangos.BudgetRows BudgetEnvelope
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}} {g h : Ordinal.{u} → ℕ}

theorem not_wide_min (p : ¬ Wide a g) (q : ¬ Wide a h) :
    ¬ Wide a (fun x => min (g x) (h x)) := by
  unfold Wide Stretch at p q
  push Not at p q
  obtain ⟨n,low⟩ := p
  obtain ⟨m,thin⟩ := q
  intro t
  obtain ⟨i,u,r⟩ := t (max n m)
  obtain ⟨b,hb,l,hl,w⟩ := low i ((le_max_left _ _).trans_lt u)
  obtain ⟨c,hc,j,hj,s⟩ := thin i ((le_max_right _ _).trans_lt u)
  obtain ⟨v,hv,d,big⟩ := r (max b c) (max_lt hb hc) (max l j) (max_lt hl hj)
  rcases big.dos_colores {x | g x ≤ d} with z|z
  · apply w v hv d
    apply (z.bajar (le_max_left _ _)).subir
    rintro x ⟨⟨xlt,i',xl,xv,_⟩,le⟩
    exact ⟨xlt,i',(le_max_left _ _).trans_lt xl,xv,le⟩
  apply s v hv d
  apply (z.bajar (le_max_right _ _)).subir
  rintro x ⟨⟨xlt,i',xl,xv,xg⟩,no⟩
  exact ⟨xlt,i',(le_max_right _ _).trans_lt xl,xv,(min_le_iff.mp xg).resolve_left no⟩

theorem bad_min (num : a.card ≤ ℵ₀) (p : ¬ BudgetRamsey (ω^a) g)
    (q : ¬ BudgetRamsey (ω^a) h) : ¬ BudgetRamsey (ω^a) (fun x => min (g x) (h x)) := by
  obtain ⟨bad,⟨lim,l⟩|⟨d,rfl,k,n⟩⟩ := (all_budget_reduction num).mp p
  · exact (all_limit_budget num lim).mpr ⟨bad,low_min l ((all_limit_budget num lim).mp q).2⟩
  exact fun r => not_wide_min n (fun s => q ((successor_budget num k).mpr s))
    ((successor_budget num k).mp r)

theorem finite_meet (num : a.card ≤ ℵ₀) (G : ℕ → Ordinal.{u} → ℕ)
    (bad : ∀ i, ¬ BudgetRamsey (ω^a) (G i)) (n : ℕ) :
    ∃ C, BadAt a C ∧ ∀ i ≤ n, Capped (ω^a) C (G i) := by
  have aux (m : ℕ) : ∃ f, ¬ BudgetRamsey (ω^a) f ∧ ∀ i ≤ m, ∀ x, f x ≤ G i x := by
    induction m with
    | zero => exact ⟨G 0,bad 0,fun i hi x => (congrArg (fun j => G j x) (Nat.eq_zero_of_le_zero hi)).ge⟩
    | succ m ih =>
      obtain ⟨f,v,l⟩ := ih
      refine ⟨_,bad_min num v (bad (m+1)),?_⟩
      intro i hi x
      by_cases e : i=m+1
      · subst i; exact min_le_right _ _
      exact (min_le_left _ _).trans (l i (by omega) x)
  obtain ⟨_,f,q⟩ := aux n
  obtain ⟨C,v,u⟩ := (budget_edges_iff _ _).mp f
  exact ⟨C,v,fun i hi => relax_cap u (q i hi)⟩

theorem bounded_initial (num : a.card ≤ ℵ₀)
    (bounded : ∀ y < ω^a, ∃ d, ∀ x < y, g x ≤ d) : BudgetRamsey (ω^a) g := by
  obtain ⟨C,s⟩ := universal_exists num
  by_contra no
  have h : ColumnBound (ω^a) g (fun _ _ => False) := by
    intro y hy
    obtain ⟨d,u⟩ := bounded y hy
    exact ⟨d,fun x lt t => t.not_ge (u x lt)⟩
  have big : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ lt _ => lt⟩
  obtain ⟨_,_,_,_,_,_,z⟩ := (s.2.2 _ no _ h).2 _ Subset.rfl big
  exact z

theorem failure_countable (num : a.card ≤ ℵ₀) (bad : ForwardBad a) :
    ∃ G : ℕ → Ordinal.{u} → ℕ,
      (∀ n, ∃ C, BadAt a C ∧ ∀ i ≤ n, Capped (ω^a) C (G i)) ∧ ¬ Shared a G := by
  classical
  obtain ⟨e,enum⟩ := count_power num
  obtain ⟨C,v,cap⟩ := (capped_iff num (enum_budget enum)).mpr bad
  let w i := if e i < ω^a then e i else 0
  let G (i : ℕ) (x : Ordinal.{u}) := if x < w i then 0 else indice e x
  refine ⟨G,finite_meet num G ?_,?_⟩
  · intro i
    have wi : w i < ω^a := by
      unfold w
      split
      · assumption
      exact opow_pos _ omega0_pos
    let D := Cut C (fun x _ => w i ≤ x)
    apply (budget_edges_iff _ _).mpr
    refine ⟨D,⟨fun _ _ _ t u l r s p => v.1 _ _ _ t u l r.1 s.1 p.1,?_⟩,?_⟩
    · intro U sub high
      obtain ⟨x,hx,y,hy,lt,m⟩ := v.2 _ (fun _ h => sub h.1) (tail_full high wi)
      exact ⟨x,hx.1,y,hy.1,lt,m,hx.2⟩
    intro x hx
    by_cases lt : x < w i
    · exact ⟨∅,by simp,fun _ _ _ t => (lt.not_ge t.2).elim⟩
    obtain ⟨L,l,p⟩ := cap _ hx
    exact ⟨L,by simpa only [G,ite_eq_right lt] using l,fun y t hy m => p y t hy m.1⟩
  intro possible
  apply (shared_iff num).mp possible
  apply bounded_initial num
  intro y hy
  obtain ⟨i,eq⟩ := enum y hy
  have wy : w i = y := by simp only [w,eq,ite_eq_left hy]
  refine ⟨i,fun x lt => level.mpr ⟨i,le_rfl,?_⟩⟩
  simp only [G,wy,ite_eq_left lt,Nat.zero_le]
end Independent592
#print axioms Independent592.bad_min
#print axioms Independent592.finite_meet
#print axioms Independent592.bounded_initial
#print axioms Independent592.failure_countable
