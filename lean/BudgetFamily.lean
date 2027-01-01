import BudgetEnvelope
import BudgetUniversal

/-! 同一张坏图满足可数族的每个预算，允许各自加常数。可把常数统一为下标，
并且第 i 个预算只需略去编号小于 i 的目标列。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje BudgetEnvelope
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a α : Ordinal.{u}} {G : ℕ → Ordinal.{u} → ℕ} {t : Ordinal.{u} → ℕ}
variable {C : Ordinal.{u} → Ordinal.{u} → Prop}

def Shared (a : Ordinal.{u}) (G : ℕ → Ordinal.{u} → ℕ) :=
  ∃ C, BadAt a C ∧ ∀ i, ∃ k : ℕ, Capped (ω^a) C (fun x => G i x+k)

def Skip (a : Ordinal.{u}) (G : ℕ → Ordinal.{u} → ℕ) (t : Ordinal.{u} → ℕ) :=
  ∃ C, BadAt a C ∧ ∀ i, Capped (ω^a) (Cut C (fun _ y => i ≤ t y)) (G i)

theorem relax_cap {f g : Ordinal.{u} → ℕ} (h : Capped α C f)
    (le : ∀ x, f x ≤ g x) : Capped α C g := by
  intro x hx
  obtain ⟨L,l,q⟩ := h x hx
  exact ⟨L,l.trans (le x),q⟩

theorem shared_iff (num : a.card ≤ ℵ₀) :
    Shared a G ↔ ¬ BudgetRamsey (ω^a) (joint G) := by
  constructor
  · rintro ⟨C,q,k⟩
    choose K cap using k
    let d x := joint G x + ceiling K (joint G x)
    have bound : Capped (ω^a) C d := by
      intro x hx
      obtain ⟨i,v,u⟩ := (level (G:=G) (x:=x) (k:=joint G x)).mp le_rfl
      obtain ⟨L,l,p⟩ := cap i x hx
      exact ⟨L,l.trans (Nat.add_le_add u (le_ceiling K v)),p⟩
    apply budget_transfer num ((budget_edges_iff _ _).mpr ⟨C,q,bound⟩)
    exact fun b => ⟨b+ceiling (ceiling K) b,fun _ h => Nat.add_le_add h (le_ceiling _ h)⟩
  intro no
  obtain ⟨C,q,u⟩ := (budget_edges_iff _ _).mp no
  exact ⟨C,q,fun i => ⟨i,relax_cap u (slack G i)⟩⟩

theorem Skip.shared (s : Skip a G t) (inj : InjOn t (Iio (ω^a))) : Shared a G := by
  classical
  obtain ⟨C,b,u⟩ := s
  refine ⟨C,b,fun i => ⟨i,?_⟩⟩
  intro x hx
  obtain ⟨L,l,p⟩ := u i x hx
  obtain ⟨M,m,q⟩ := by_index inj C (fun _ => i) x hx
  refine ⟨L ∪ M,(Finset.card_union_le _ _).trans (Nat.add_le_add l m),?_⟩
  intro y lt hy v
  rcases Nat.lt_or_ge (t y) i with k|k
  · exact Finset.mem_union.mpr (.inr (q y lt hy ⟨v,k⟩))
  exact Finset.mem_union.mpr (.inl (p y lt hy ⟨v,k⟩))

theorem Universal.skip (s : Universal a C) (num : a.card ≤ ℵ₀)
    (inj : InjOn t (Iio (ω^a))) (share : Shared a G) :
    BadAt a (Cut C (fun x y => t y < joint G x)) ∧
    ∀ i, Capped (ω^a) (Cut (Cut C (fun x y => t y < joint G x))
      (fun _ y => i ≤ t y)) (G i) := by
  refine ⟨(s.index _ inj).mpr ((shared_iff num).mp share),?_⟩
  intro i x hx
  obtain ⟨L,l,k⟩ := by_index inj C (G i) x hx
  exact ⟨L,l,fun y lt hy v => k y lt hy ⟨v.1.1,cut.mp v.1.2 i v.2⟩⟩

theorem skip_iff (num : a.card ≤ ℵ₀) (inj : InjOn t (Iio (ω^a))) :
    Skip a G t ↔ Shared a G := by
  obtain ⟨_,s⟩ := universal_exists num
  exact ⟨fun h => h.shared inj,fun h => ⟨_,s.skip num inj h⟩⟩

theorem joint_level {b : Ordinal.{u}} {U : Set Ordinal.{u}} :
    (∃ d, Alta (· < ·) b {x | x ∈ U ∧ joint G x ≤ d}) ↔
      ∃ i d, Alta (· < ·) b {x | x ∈ U ∧ G i x ≤ d} := by
  classical
  constructor
  · rintro ⟨d,h⟩
    let f (x) := if w : joint G x ≤ d then (level.mp w).choose else 0
    have eq x (w : joint G x ≤ d) : f x = (level.mp w).choose := dite_eq_left w
    obtain ⟨i,_,k⟩ := h.pocos_colores f (d+1) (by
      intro x hx
      rw [eq x hx.2]
      exact Nat.lt_succ_of_le (level.mp hx.2).choose_spec.1)
    refine ⟨i,d,k.subir ?_⟩
    rintro x ⟨⟨hx,w⟩,hi⟩
    rw [← hi,eq _ w]
    exact ⟨hx,(level.mp w).choose_spec.2⟩
  rintro ⟨i,d,u⟩
  refine ⟨d+i,u.subir ?_⟩
  exact fun x h => ⟨h.1,(slack G i x).trans (Nat.add_le_add_right h.2 i)⟩

theorem shared_limit (num : a.card ≤ ℵ₀) (lim : Limite a) :
    Shared a G ↔ ForwardBad a ∧
      ∃ b < a, ∀ i d, ¬ Alta (· < ·) b {x | x < ω^a ∧ G i x ≤ d} := by
  rw [shared_iff num,all_limit_budget num lim]
  apply and_congr_right
  intro _
  unfold LowRank
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  have h := not_congr (joint_level (G:=G) (b:=b) (U:=Iio (ω^a)))
  push Not at h
  exact h

theorem shared_successor (num : (a+1).card ≤ ℵ₀) (ha : 2 < a)
    (s : BudgetRows.Bands a) :
    Shared (a+1) G ↔ ∃ n, ∀ i > n, ∃ b < a, ∃ m, ∀ j > m, ∀ k d,
      ¬ Alta (· < ·) b {x | x ∈ s.slice.cell i j ∧ G k x ≤ d} := by
  rw [shared_iff num,BudgetRows.successor_grid num ha s]
  unfold BudgetRows.Slices.Grid BudgetRows.Slices.good
  simp only [joint_level]
  push Not
  rfl

end Independent592
#print axioms Independent592.shared_iff
#print axioms Independent592.Universal.skip
#print axioms Independent592.skip_iff
#print axioms Independent592.shared_limit
#print axioms Independent592.shared_successor
