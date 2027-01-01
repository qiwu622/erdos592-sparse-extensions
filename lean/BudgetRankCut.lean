import BudgetFusion
import BudgetEdges

/-!
逐列删边的秩版本。若 b+a=a，每列所删的前邻点集不含 ω^b，
那么任一有限后邻的坏染色删边后仍然坏。不使用候选指数的正向覆盖。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe u
variable {a b : O.{u}} {C D H : O.{u} → O.{u} → Prop} {g : O.{u} → ℕ}

/-- 所有有界次水平集共享同一个严格低于 a 的秩上界。 -/
def LowRank (a : O.{u}) (g : O.{u} → ℕ) :=
  ∃ b < a, ∀ d, ¬ Alta (· < ·) b {x | x < ω^a ∧ g x ≤ d}

def RankOpen (a b : O.{u}) (H : O.{u} → O.{u} → Prop) :=
  ∀ y < ω^a, ¬ Alta (· < ·) b {x | x < y ∧ ¬ H x y}

/-- 从满副本中取同样多个有序、互不相交的 b 秩块。 -/
theorem split_power {U : Set O.{u}} (big : Alta (· < ·) (b+a) U) :
    ∃ S : Iio (ω^a) → Set O.{u}, (∀ i, S i ⊆ U) ∧ (∀ i, Alta (· < ·) b (S i)) ∧
      ∀ i j, i < j → Antes (· < ·) (S i) (S j) := by
  obtain ⟨f,mem,ord⟩ := ordinal_rank_iff.mp big
  rw [opow_add] at mem ord
  let v (i : Iio (ω^a)) (t : O.{u}) := ω^b * i.val + t
  have less (i : Iio (ω^a)) {t k : O.{u}} (ht : t < ω^b) (h : i.val < k) :
      v i t < ω^b * k := by
    have le : i.val + 1 ≤ k := by
      rw [← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt h
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left le zero_le)
    rw [mul_add,mul_one]
    exact (add_lt_add_iff_left _).mpr ht
  refine ⟨fun i => (f ∘ v i) '' Iio (ω^b),?_,?_,?_⟩
  · rintro i _ ⟨t,ht,rfl⟩
    exact mem _ (less i ht i.property)
  · intro i
    exact Copia.alta ⟨f ∘ v i,fun t ht => ⟨t,ht,rfl⟩,
      fun t z tz hz => ord _ _ ((add_lt_add_iff_left _).mpr tz) (less i hz i.property)⟩
  rintro i j ij _ ⟨t,ht,rfl⟩ _ ⟨z,hz,rfl⟩
  exact ord _ _ ((less i ht ij).trans_le le_self_add) (less j hz j.property)

theorem avoid_columns (pos : 0 < b) (front : FiniteForward (ω^a) D)
    (back : ∀ y < ω^a, ¬ Alta (· < ·) b {x | x < y ∧ D x y})
    {S : Set O.{u}} (inc : S ⊆ Iio (ω^a)) (high : Alta (· < ·) b S) (l : List O.{u}) :
    ∃ x ∈ S, ∀ y ∈ l, ¬ (x < y ∧ y < ω^a ∧ D x y) ∧ ¬ (y < x ∧ x < ω^a ∧ D y x) := by
  induction l generalizing S with
  | nil =>
    obtain ⟨x,hx⟩ := high.hay
    exact ⟨x,hx,by simp⟩
  | cons y l ih =>
    let B := {x | x < y ∧ y < ω^a ∧ D x y}
    let F := {x | y < x ∧ x < ω^a ∧ D y x}
    have noB : ¬ Alta (· < ·) b B := by
      intro h
      obtain ⟨x,hx⟩ := h.hay
      exact back y hx.2.1 (h.subir fun _ t => ⟨t.1,t.2.2⟩)
    have noF : ¬ Alta (· < ·) b F := by
      intro h
      obtain ⟨x,hx⟩ := h.hay
      have fin : F.Finite := front y (hx.1.trans hx.2.1)
      obtain ⟨z,_,one⟩ := h.finite_cover (fun z => {z}) fin.toFinset
        (fun z hz => ⟨z,fin.mem_toFinset.mpr hz,rfl⟩)
      have le := one.cota (fun _ => 0) 1 (fun _ _ => zero_lt_one) (by
        intro i hi j hj lt
        have eq : i = j := (show i=z from hi).trans (show j=z from hj).symm
        exact (lt.ne eq).elim)
      exact (Independent592.Margin.unit_lt pos).not_ge le
    have big := (high.dos_colores (B ∪ F)).resolve_left (fun h =>
      (h.cover (A:=B) (B:=F) inter_subset_right).elim noB noF)
    obtain ⟨x,hx,t⟩ := ih (sdiff_subset.trans inc) big
    refine ⟨x,hx.1,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|h
    · exact ⟨fun p => hx.2 (.inl p),fun p => hx.2 (.inr p)⟩
    exact t z h

theorem rank_preserve (num : a.card ≤ ℵ₀) (pos : 0 < b) (absorb : b+a=a)
    (front : FiniteForward (ω^a) D)
    (back : ∀ y < ω^a, ¬ Alta (· < ·) b {x | x < y ∧ D x y})
    {U : Set O.{u}} (inc : U ⊆ Iio (ω^a)) (big : Alta (· < ·) a U) :
    ∃ V ⊆ U, Alta (· < ·) a V ∧ ¬ EdgeOn (· < ·) D V := by
  obtain ⟨e,he⟩ := count_power num
  obtain ⟨S,sub,high,sep⟩ := split_power (a:=a) (b:=b) (U:=U) (by rwa [absorb])
  let I := Iio (ω^a)
  let E := fun x y => x < y ∧ y < ω^a ∧ D x y
  let t (i : I) := indice e i.val
  have inj : ∀ i j, t i = t j → i = j := fun i j h =>
    Subtype.ext (enum_inj he i.property j.property h)
  obtain ⟨f,mem,free⟩ := BudgetFusion.transversal t inj (fun i x => x ∈ S i) E
    (fun i => avoid_columns pos front back ((sub i).trans inc) (high i))
  have into : range f ⊆ U := by
    rintro _ ⟨i,rfl⟩
    exact sub i (mem i)
  refine ⟨_,into,?_,?_⟩
  · let h (i : O.{u}) := if hi : i < ω^a then f ⟨i,hi⟩ else 0
    have atPt (i) (hi : i < ω^a) : h i = f ⟨i,hi⟩ := dite_eq_left hi
    apply Copia.alta
    refine ⟨h,fun i hi => ⟨_,(atPt i hi).symm⟩,?_⟩
    intro i j lt hj
    rw [atPt i (lt.trans hj),atPt j hj]
    exact sep ⟨i,lt.trans hj⟩ ⟨j,hj⟩ lt _ (mem _) _ (mem _)
  rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,lt,edge⟩
  exact free i j (fun h => lt.ne (congrArg f h)) ⟨lt,inc (sub j (mem _)),edge⟩

theorem BadAt.rank_cut (s : BadAt a C) (num : a.card ≤ ℵ₀)
    (front : FiniteForward (ω^a) C) (pos : 0 < b) (absorb : b+a=a)
    (allow : RankOpen a b H) : BadAt a (Cut C H) := by
  refine ⟨fun x y z xy yz hz e f g => s.1 _ _ _ xy yz hz e.1 f.1 g.1,?_⟩
  intro U inc big
  obtain ⟨V,sub,high,free⟩ := rank_preserve num pos absorb
    (front.cut (fun x y => ¬ H x y))
    (fun y hy h => allow _ hy (h.subir fun _ p => ⟨p.1,p.2.2⟩)) inc big
  obtain ⟨x,hx,y,hy,lt,c⟩ := s.2 V (sub.trans inc) high
  refine ⟨x,sub hx,y,sub hy,lt,c,?_⟩
  by_contra h
  exact free ⟨x,hx,y,hy,lt,c,h⟩

theorem low_cap (num : a.card ≤ ℵ₀) (absorb : ∀ b < a, b+a=a)
    (low : LowRank a g) (bad : ForwardBad a) :
    ∃ C, BadAt a C ∧ Capped (ω^a) C g := by
  classical
  obtain ⟨b,lt,small⟩ := low
  have pos : 0 < b := by
    by_contra! z
    have eq := le_antisymm z zero_le
    subst b
    apply small (g 0)
    rw [Alta]
    exact ⟨⟨0,opow_pos _ omega0_pos,le_rfl⟩,fun _ h => (h.not_ge zero_le).elim⟩
  obtain ⟨e,he⟩ := count_power num
  obtain ⟨C,s,front⟩ := bad
  let H := fun x y => indice e y < g x
  have allow : RankOpen a b H := by
    intro y hy h
    exact small (indice e y) (h.subir fun _ p => ⟨p.1.trans hy,le_of_not_gt p.2⟩)
  refine ⟨_,s.rank_cut num front pos (absorb _ lt) allow,?_⟩
  intro x _
  refine ⟨(Finset.range (g x)).image e,Finset.card_image_le.trans (by rw [Finset.card_range]),?_⟩
  intro y _ hy edge
  exact Finset.mem_image.mpr ⟨indice e y,Finset.mem_range.mpr edge.2,igual he hy⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.rank_preserve
#print axioms Particion592.Rangos.BadAt.rank_cut
#print axioms Particion592.Rangos.low_cap
