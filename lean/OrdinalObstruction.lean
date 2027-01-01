import OrdinalCopies
import OrdinalSteps

/-! 坏着色的秩判据与带有限例外的拉回。Falla 沿用固定稿本 Negativo 的签名和定义。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe u w

def Falla (α : O.{w}) : Prop :=
  ∃ C : O.{w} → O.{w} → Prop,
    (∀ i j k, i < j → j < k → k < α → C i j → C i k → C j k → False) ∧
    (∀ U : Set O.{w}, U ⊆ Iio α → Copia (· < ·) U α →
      ∃ i ∈ U, ∃ j ∈ U, i < j ∧ C i j)

variable {X : Type u} {r C : X → X → Prop} {S T : Set X}
variable {a b d : O.{w}} {f : X → ℕ}

def EdgeOn (r C : X → X → Prop) (T : Set X) :=
  ∃ x ∈ T, ∃ y ∈ T, r x y ∧ C x y

theorem failure_iff_rank (a : O.{w}) :
    Falla (ω^a) ↔ ∃ B : O.{w} → O.{w} → Prop,
      (∀ i j k, i < j → j < k → k < ω^a → B i j → B i k → B j k → False) ∧
      ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U → EdgeOn (· < ·) B U := by
  constructor
  · rintro ⟨B,h,k⟩
    exact ⟨B,h,fun U inc high => k U inc (ordinal_rank_iff.mp high)⟩
  · rintro ⟨B,h,k⟩
    exact ⟨B,h,fun U inc cp => k U inc cp.alta⟩

theorem failure_of_rank (asym : ∀ {x y}, r x y → r y x → False)
    (cp : Copia r S (ω^a)) (tri : ∀ {x y z}, C x y → C x z → C y z → False)
    (hit : ∀ T ⊆ S, Alta r a T → EdgeOn r C T) : Falla (ω^a) := by
  obtain ⟨g,mem,inc⟩ := cp
  refine (failure_iff_rank a).mpr ⟨fun i j => C (g i) (g j),
    fun _ _ _ _ _ _ => tri,?_⟩
  intro U sub high
  have into : g '' U ⊆ S := by
    rintro _ ⟨i,hi,rfl⟩
    exact mem _ (sub hi)
  obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lt,edge⟩ :=
    hit _ into (high.imagen g (fun i _ j h ij => inc i j ij (sub h)))
  refine ⟨i,hi,j,hj,?_,edge⟩
  rcases lt_trichotomy i j with l | e | l
  · exact l
  · subst j
    exact (asym lt lt).elim
  · exact (asym lt (inc j i l (sub hi))).elim

def above (f : X → ℕ) (S : Set X) (N : ℕ) := {x | x ∈ S ∧ N < f x}

theorem Alta.above (h : Alta r a T) (inc : T ⊆ S)
    (small : ∀ j, ¬ Alta r a (Fibra f S j)) (N : ℕ) :
    Alta r a (Particion592.Rangos.above f T N) := by
  rcases h.dos_colores {x | f x ≤ N} with low | high
  · obtain ⟨j,_,q⟩ := low.pocos_colores f (N+1) fun _ hx => Nat.lt_succ_of_le hx.2
    exact (small j (q.subir (fun _ hx => ⟨inc hx.1.1,hx.2⟩))).elim
  exact high.subir fun _ hx => ⟨hx.1,lt_of_not_ge hx.2⟩

/-- 无界多条达到 b 的纤维就足以触发蓝边，故每个独立集的某一尾部达不到 b+1。 -/
theorem tail_bound (mono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x ≤ f y)
    (inc : T ⊆ S)
    (hit : (∀ N : ℕ, ∃ j > N, Alta r b (Fibra f T j)) → EdgeOn r C T)
    (red : ¬ EdgeOn r C T) : ∃ N, ¬ Alta r (b+1) (above f T N) := by
  by_contra! high
  apply red
  apply hit
  intro N
  obtain ⟨j,q⟩ := (high N).suma_numerable f
    (fun _ hx _ hy => mono _ (inc hx.1) _ (inc hy.1))
  obtain ⟨x,hx⟩ := q.hay
  exact ⟨j,hx.2 ▸ hx.1.2,q.subir (fun _ h => ⟨h.1.1,h.2⟩)⟩

theorem Perdida.threshold {P : Set X → Prop} (loss : Perdida r d S P) :
    ∃ b : O.{w}, 0 < b ∧ b < ω^d ∧ ∀ T ⊆ S, Alta r b T → P T := by
  obtain ⟨b,pos,lt,no⟩ := loss
  exact ⟨b,pos,lt,fun T i h => Classical.byContradiction fun bad => no T i bad h⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.failure_iff_rank
#print axioms Particion592.Rangos.failure_of_rank
#print axioms Particion592.Rangos.Alta.above
#print axioms Particion592.Rangos.tail_bound
#print axioms Particion592.Rangos.Perdida.threshold
