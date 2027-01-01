import OrdinalPattern

/-! 同一染色既在每个尾部有任意短于全长的连续红区间，又对每个红集有统一尾界。
上界通过禁止 ω^b 后面再多一个点来表示，截点允许依赖红集。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {a b l : O.{w}} {C : O.{w} → O.{w} → Prop}
variable {h : O.{w} → ℕ} {U : Set O.{w}}

def TriangleFreeAt (a : O.{w}) (C : O.{w} → O.{w} → Prop) :=
  ∀ i j k, i < j → j < k → k < a → C i j → C i k → C j k → False

def Spectrum (a : O.{w}) : Prop :=
  ∃ C : O.{w} → O.{w} → Prop, TriangleFreeAt (ω^a) C ∧
    (∀ l < ω^a, ∀ t < ω^a, ∃ i ≥ l, i+t < ω^a ∧ ¬ EdgeOn (· < ·) C (Ico i (i+t))) ∧
    ∃ b : O.{w}, 0 < b ∧ b+1 < a ∧ ∀ U ⊆ Iio (ω^a), ¬ EdgeOn (· < ·) C U →
      ∃ i < ω^a, ¬ Copia (· < ·) (U ∩ Ici i) (ω^b+1)

theorem tail_full (big : Alta (· < ·) a U) (hl : l < ω^a) :
    Alta (· < ·) a (U ∩ Ici l) := by
  rcases big.dos_colores (Ici l) with p|q
  · exact p
  exfalso
  exact (not_le_of_gt hl) (q.cota id l (fun _ hx => lt_of_not_ge hx.2)
    (fun _ _ _ _ => id))

theorem Spectrum.falla (s : Spectrum a) : Falla (ω^a) := by
  obtain ⟨B,tri,_,b,_,lt,up⟩ := s
  refine (failure_iff_rank a).mpr ⟨B,tri,?_⟩
  intro U inc high
  by_contra red
  obtain ⟨i,hi,low⟩ := up U inc red
  obtain ⟨g,mem,ord⟩ := ordinal_rank_iff.mp (tail_full high hi)
  have less : ω^b < ω^a := (opow_lt_opow_iff_right one_lt_omega0).mpr
    (lt_of_le_of_lt le_self_add lt)
  have bound : ω^b+1 ≤ ω^a := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt less
  exact low ⟨g,fun j hj => mem j (hj.trans_le bound),
    fun j k jk hk => ord j k jk (hk.trans_le bound)⟩

theorem red_interval (limit : ∀ b < a, b+1 < a) (ha : 0 < a) (mono : ∀ i j, i < j → j < ω^a → h i ≤ h j)
    (same : ∀ i j, i < j → j < ω^a → h i = h j → ¬ C i j)
    (hl : l < ω^a) {t : O.{w}} (ht : t < ω^a) :
    ∃ i ≥ l, i+t < ω^a ∧ ¬ EdgeOn (· < ·) C (Ico i (i+t)) := by
  obtain ⟨b,hb,n,short⟩ := (lt_omega0_opow ha.ne').mp ht
  have step : b+1+1 ≤ a := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (limit b hb)
  have full : Alta (· < ·) a (Ico l (ω^a)) := by
    apply window_iff.mpr
    exact (add_omega0_opow hl).le
  obtain ⟨j,q⟩ := (full.bajar step).suma_numerable h
    (fun i _ y hy lt => mono i y lt hy.2)
  have small : t < ω^(b+1) := short.trans (opow_mul_lt_opow (natCast_lt_omega0 n)
    (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨g,mem,ord⟩ := ordinal_rank_iff.mp q
  let i := g 0
  have hi : i ∈ Fibra h (Ico l (ω^a)) j := mem 0 (opow_pos _ omega0_pos)
  have ext : ∃ z ∈ Fibra h (Ico l (ω^a)) j, i+t ≤ z := by
    refine ⟨g t,mem t small,?_⟩
    have aux : ∀ u ≤ t, i+u ≤ g u := by
      intro u
      induction u using WellFoundedLT.induction with
      | ind u ih =>
        intro hu
        by_cases e : u = 0
        · simp [e,i]
        by_contra! bad
        obtain ⟨v,hv,ge⟩ := (Ordinal.lt_add_iff e).mp bad
        exact (not_le_of_gt (ord v u hv (hu.trans_lt small))) (ge.trans (ih v hv (hv.le.trans hu)))
    exact aux t le_rfl
  obtain ⟨z,hz,le⟩ := ext
  have eq : ∀ x ∈ Ico i (i+t), h x = j := by
    intro x hx
    have xz := hx.2.trans_le le
    apply le_antisymm ((mono x z xz hz.1.2).trans_eq hz.2)
    rw [← hi.2]
    rcases hx.1.eq_or_lt with e | lt
    · rw [e]
    exact mono i x lt (xz.trans hz.1.2)
  refine ⟨i,hi.1.1,le.trans_lt hz.1.2,?_⟩
  rintro ⟨x,hx,y,hy,lt,edge⟩
  exact same x y lt (hy.2.trans_le le |>.trans hz.1.2) ((eq x hx).trans (eq y hy).symm) edge

theorem bounded_tail (mono : ∀ i j, i < j → j < ω^a → h i ≤ h j)
    (inc : U ⊆ Iio (ω^a)) {N : ℕ} (low : ∀ j > N, ¬ Alta (· < ·) b (Fibra h U j))
    (hi : ∃ i < ω^a, N < h i) :
    ∃ i < ω^a, ¬ Copia (· < ·) (U ∩ Ici i) (ω^b+1) := by
  obtain ⟨i,hi,gt⟩ := hi
  refine ⟨i,hi,?_⟩
  rintro ⟨g,mem,ord⟩
  have last : ω^b < ω^b+1 := lt_add_of_pos_right _ zero_lt_one
  let V := (U ∩ Ici i) ∩ Iio (g (ω^b))
  have big : Alta (· < ·) b V := Copia.alta
    ⟨g,fun j hj => ⟨mem j (hj.trans last),ord _ _ hj last⟩,
      fun j k jk hk => ord j k jk (hk.trans last)⟩
  obtain ⟨j,_,q⟩ := big.pocos_colores h (h (g (ω^b))+1)
    (fun x hx => Nat.lt_succ_of_le (mono x _ hx.2 (inc (mem _ last).1)))
  obtain ⟨x,hx⟩ := q.hay
  have hix : h i ≤ h x := by
    rcases (show i ≤ x from hx.1.1.2).eq_or_lt with e | lt
    · rw [e]
    exact mono i x lt (inc hx.1.1.1)
  exact low j ((gt.trans_le hix).trans_eq hx.2) (q.subir fun _ z => ⟨z.1.1.1,z.2⟩)

end Particion592.Rangos
