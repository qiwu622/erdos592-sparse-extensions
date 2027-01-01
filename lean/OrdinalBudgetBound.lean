import BoundedForward
import OrdinalBudget

/-!
统一有限上界强迫满秩红集。任意单射编号下均支持坏染色的预算序列，
必须最终越过每个常数。这里的编号无需满射。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a b α : O.{u}} {C : O.{u} → O.{u} → Prop} {g : O.{u} → ℕ}
variable {U : Set O.{u}} {d : ℕ} {v : ℕ → ℕ}

theorem Capped.red (num : a.card ≤ ℵ₀) (cap : Capped (ω^a) C g)
    (sub : U ⊆ Iio (ω^a)) (big : Alta (· < ·) b U) (low : ∀ x ∈ U, g x ≤ d) :
    ∃ V ⊆ U, Alta (· < ·) b V ∧ ¬ EdgeOn (· < ·) C V := by
  classical
  let E := fun x y => x ∈ U ∧ y ∈ U ∧ x < y ∧ C x y
  have bound : BoundedForward.Bounded E d := by
    intro x
    by_cases h : x ∈ U
    · obtain ⟨L,len,hit⟩ := cap _ (sub h)
      refine ⟨L.toList,by rw [Finset.length_toList]; exact len.trans (low x h),?_⟩
      rintro y ⟨_,hy,xy,e⟩
      exact Finset.mem_toList.mpr (hit y xy (sub hy) e)
    exact ⟨[],Nat.zero_le _,fun _ p => (h p.1).elim⟩
  obtain ⟨e,he⟩ := count_power num
  obtain ⟨f,hf,good⟩ := BoundedForward.countable (r:=fun x y : O.{u} => x < y)
    wellFounded_lt (fun _ _ p => p.2.2.1) bound e (indice e)
    (fun _ _ p => ⟨igual he (sub p.1),igual he (sub p.2.1)⟩)
  obtain ⟨i,_,high⟩ := big.pocos_colores f (d+1) (fun x _ => Nat.lt_succ_of_le (hf x))
  refine ⟨_,fun _ p => p.1,high,?_⟩
  rintro ⟨x,hx,y,hy,lt,c⟩
  exact good x y ⟨hx.1,hy.1,lt,c⟩ (hx.2.trans hy.2.symm)

theorem BadAt.low_small (s : BadAt a C) (num : a.card ≤ ℵ₀) (cap : Capped (ω^a) C g)
    (d : ℕ) : ¬ Alta (· < ·) a {x | x < ω^a ∧ g x ≤ d} := by
  intro big
  obtain ⟨V,inc,high,no⟩ := cap.red num (fun _ h => h.1) big (fun _ h => h.2)
  exact no (s.2 _ (fun _ h => (inc h).1) high)

/-- 每个有界次水平集都有限。 -/
def Escapes (v : ℕ → ℕ) := ∀ d, ∃ n, ∀ k > n, d < v k

def AnyIndex (a : O.{u}) (v : ℕ → ℕ) :=
  ∀ t : O.{u} → ℕ, InjOn t (Iio (ω^a)) → ∃ C, BadAt a C ∧ Capped (ω^a) C (v ∘ t)

theorem Escapes.proper (p : Escapes v) {t : O.{u} → ℕ} (inj : InjOn t (Iio α)) :
    ProperBudget α (v ∘ t) := by
  intro d
  obtain ⟨n,h⟩ := p d
  apply Set.Finite.of_finite_image (f:=t) _ (inj.mono (fun _ k => k.1))
  apply (Finset.range (n+1)).finite_toSet.subset
  rintro _ ⟨x,⟨_,hx⟩,rfl⟩
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt (fun gt => (h _ gt).not_ge hx)))

theorem enum_inj {e : ℕ → O.{u}} (enum : Tiene e α) :
    InjOn (indice e) (Iio α) :=
  fun _ hx _ hy eq => (igual enum hx).symm.trans ((congrArg e eq).trans (igual enum hy))

theorem any_index_iff (num : a.card ≤ ℵ₀) :
    AnyIndex a v ↔ ForwardBad a ∧ Escapes v := by
  refine ⟨?_,fun h _ inj => (capped_iff num (h.2.proper inj)).mpr h.1⟩
  intro any
  obtain ⟨e,he⟩ := count_power num
  obtain ⟨C,s,k⟩ := any _ (enum_inj he)
  refine ⟨⟨C,s,k.finite⟩,?_⟩
  by_contra! bad
  unfold Escapes at bad
  push Not at bad
  obtain ⟨d,low⟩ := bad
  choose f hf ub using low
  let r : ℕ → ℕ := Nat.rec 0 (fun _ i => f i)
  have mono : StrictMono r := strictMono_nat_of_lt_succ (fun i => hf (r i))
  let t := fun x => r (indice e x + 1)
  have inj : InjOn t (Iio (ω^a)) :=
    fun _ hx _ hy h => enum_inj he hx hy (Nat.succ.inj (mono.injective h))
  obtain ⟨D,w,cap⟩ := any _ inj
  apply w.low_small num cap d
  have high : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ lt _ => lt⟩
  exact high.subir fun x hx => ⟨hx,ub (r (indice e x))⟩

theorem monotone_budget (num : a.card ≤ ℵ₀) (mono : Monotone v)
    {t : O.{u} → ℕ} (inj : InjOn t (Iio (ω^a))) :
    (∃ C, BadAt a C ∧ Capped (ω^a) C (v ∘ t)) ↔ ForwardBad a ∧ ∀ n, ∃ k, n < v k := by
  constructor
  · rintro ⟨C,s,cap⟩
    refine ⟨⟨C,s,cap.finite⟩,?_⟩
    intro n
    by_contra! le
    apply s.low_small num cap n
    have high : Alta (· < ·) a (Iio (ω^a)) := Copia.alta ⟨id,fun _ => id,fun _ _ lt _ => lt⟩
    exact high.subir fun x hx => ⟨hx,le _⟩
  rintro ⟨s,unb⟩
  have p : Escapes v := by
    intro d
    obtain ⟨n,h⟩ := unb d
    exact ⟨n,fun _ gt => h.trans_le (mono gt.le)⟩
  exact (capped_iff num (p.proper inj)).mpr s

end Particion592.Rangos
#print axioms Particion592.Rangos.Capped.red
#print axioms Particion592.Rangos.BadAt.low_small
#print axioms Particion592.Rangos.any_index_iff
#print axioms Particion592.Rangos.monotone_budget
