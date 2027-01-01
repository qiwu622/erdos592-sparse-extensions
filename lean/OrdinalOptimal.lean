import OrdinalEdge

/-! 一个染色同时实现所有允许长度。允许先指定任意有限个必须避蓝的点。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a b α t : Ordinal.{u}} {C : Ordinal.{u} → Ordinal.{u} → Prop} {h : Ordinal.{u} → ℕ}

def LengthOK (a t : Ordinal.{u}) :=
  t < ω^a ∧ ∀ d, a = d+1 → t ≤ ω^d+1

def Avoiding (α : Ordinal.{u}) (C : Ordinal.{u} → Ordinal.{u} → Prop) (t : Ordinal.{u}) :=
  ∀ e, Inside α e → ∀ F : Finset Ordinal.{u}, (∀ x ∈ F, x < α) →
    ∀ l < α, ∃ i ≥ l, i+t < α ∧
      ¬ EdgeOn (· < ·) (fun x y => C (e x) (e y)) (Ico i (i+t)) ∧
      ∀ x ∈ F, ∀ y ∈ Ico i (i+t), x < e y ∧ ¬ C x (e y)

theorem avoiding_implies (p : Avoiding α C t) : PersistentWindow α C t := by
  intro e k l hl
  obtain ⟨i,hi,lt,r,_⟩ := p e k ∅ (by simp) l hl
  exact ⟨i,hi,lt,r⟩

theorem avoiding_iff (s : Layers a b C h) :
    Avoiding (ω^a) C t ↔ PersistentWindow (ω^a) C t := by
  refine ⟨avoiding_implies,?_⟩
  intro p e k F sub l hl
  obtain ⟨z,hz,w⟩ := s.finite_after F sub
  obtain ⟨j,hj,le⟩ := k.above hz
  obtain ⟨i,hi,lt,r⟩ := p e k (max j l) (max_lt hj hl)
  refine ⟨i,(le_max_right _ _).trans hi,lt,r,?_⟩
  intro x hx y hy
  have jy := ((le_max_left _ _).trans hi).trans hy.1
  have m := k.mem y (hy.2.trans lt)
  refine w (e y) ?_ m x hx
  rcases jy.eq_or_lt with eq | less
  · exact le.trans_eq (congrArg e eq)
  exact le.trans (k.inc j y less (hy.2.trans lt)).le

theorem length_required (large : 1 < a) (w : Attains a t) : LengthOK a t := by
  obtain ⟨C,⟨_,hit⟩,p⟩ := w
  refine ⟨window_lt p,?_⟩
  rintro d rfl
  have z : d ≠ 0 := by
    rintro rfl
    simp at large
  by_contra! lt
  apply Breaks.upper (lt_of_le_of_ne zero_le (Ne.symm z)) (Breaks.recur hit)
  apply p.shorten
  rw [← one_add_one_eq_two,← add_assoc,← Order.succ_eq_add_one (ω^d+1)]
  exact Order.succ_le_of_lt lt

theorem universal_witness (num : a.card ≤ ℵ₀) (bad : ¬ Classified a) :
    ∃ b C h, Layers a b C h ∧ ∀ t, Avoiding (ω^a) C t ↔ LengthOK a t := by
  obtain ⟨d,D,g,q⟩ := excluded_layers num bad
  by_cases succ : ∃ i, a = i+1
  · obtain ⟨i,rfl⟩ := succ
    have two : 2 ≤ i := by
      have le : d ≤ i := by
        have lt := q.small
        rw [← Order.succ_eq_add_one] at lt
        exact Order.lt_succ_iff.mp lt
      have one := Order.one_le_iff_ne_zero.mpr (q.pos.trans_le le).ne'
      have gt : 1 < i := lt_of_le_of_ne one fun eq =>
        bad ((classified_candidate _).mpr (.inr (.inl (by rw [← eq,one_add_one_eq_two]))))
      have ge := Order.succ_le_of_lt gt
      rwa [Order.succ_eq_add_one,one_add_one_eq_two] at ge
    obtain ⟨C,h,s,_,u⟩ := successor_exact two (count_power num)
    refine ⟨i,C,h,s,fun t => (avoiding_iff s).trans ⟨fun p => ?_,fun k => (u t).mpr (k.2 i rfl)⟩⟩
    exact length_required ((show 1 < i from lt_of_lt_of_le (by exact one_lt_two) two).trans (lt_add_of_pos_right _ zero_lt_one)) ⟨C,s.bad,p⟩
  have lim : Limite a := ⟨(q.pos.trans q.small).ne',succ⟩
  exact ⟨d,D,g,q,fun _ => (avoiding_iff q).trans
    ⟨fun p => length_required ((Order.one_le_iff_ne_zero.mpr q.pos.ne').trans_lt q.small) ⟨D,q.bad,p⟩,fun k => q.limit_windows lim k.1⟩⟩

end Independent592
#print axioms Independent592.universal_witness
