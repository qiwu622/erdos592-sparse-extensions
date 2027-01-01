import RecordSuccessor

/-!
非候选且不等于三的可数指数。一个见证同时具有有限蓝后邻点、
分层障碍和最优连续红区间。本文件的构造方向不用正向覆盖。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a : Ordinal.{u}}

def OptimalForward (a : Ordinal.{u}) :=
  ∃ b C h, Layers a b C h ∧ FiniteForward (ω^a) C ∧
    ∀ t, Avoiding (ω^a) C t ↔ LengthOK a t

theorem OptimalForward.bad (s : OptimalForward a) : ForwardBad a := by
  obtain ⟨_,C,_,l,k,_⟩ := s
  exact ⟨C,l.bad,k⟩

theorem record_at_limit (num : a.card ≤ ℵ₀) (bad : ¬ Classified a)
    (lim : Limite a) : ForwardLayers a := by
  have no : ¬ Candidato a := fun c => bad ((classified_candidate _).mpr c)
  rcases quitar a lim.1 with ⟨d,rfl⟩|⟨x,y,rfl,le⟩
  · apply LayerProof.layers_of_inadmissible
    · exact de_cardinal ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)
    exact fun ok => no (.inr (.inr ⟨_,rfl,ok⟩))
  have nz : y ≠ 0 := by
    rintro rfl
    exact lim.2 ⟨x,by rw [opow_zero]⟩
  have big : ω ≤ ω^y := by
    simpa only [opow_one] using
      (opow_le_opow_iff_right one_lt_omega0).mpr (Order.one_le_iff_ne_zero.mpr nz)
  have two : (2:Ordinal.{u}) < ω^y :=
    lt_of_lt_of_le (by simpa using (natCast_lt_omega0 2 : (↑(2:ℕ):Ordinal.{u}) < ω)) big
  obtain ⟨e,he⟩ := count_power num
  exact record_limit two.le (by rwa [add_omega0_opow two]) (e:=e) he

theorem forward_universal (num : a.card ≤ ℵ₀) (bad : ¬ Classified a)
    (ne : a ≠ 3) : OptimalForward a := by
  have no : ¬ Candidato a := fun c => bad ((classified_candidate _).mpr c)
  have nz : a ≠ 0 := fun eq => no (.inl eq)
  by_cases succ : ∃ d, a = d+1
  · obtain ⟨d,rfl⟩ := succ
    have dn : d ≠ 0 := by
      rintro rfl
      exact no (.inr (.inr ⟨0,by rw [opow_zero,zero_add],.inl rfl⟩))
    have l : 1 < d := lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr dn)
      (fun eq => no (.inr (.inl (by rw [← eq,one_add_one_eq_two]))))
    have two := Order.succ_le_of_lt l
    rw [Order.succ_eq_add_one,one_add_one_eq_two] at two
    have three := Order.succ_le_of_lt (lt_of_le_of_ne two (fun eq => ne (by
      rw [← eq]
      exact_mod_cast (show 2+1 = (3:ℕ) by decide))))
    rw [Order.succ_eq_add_one] at three
    obtain ⟨C,h,s,k,t⟩ := record_successor three (count_power num).choose_spec
    refine ⟨d,C,h,s,k,fun u => (avoiding_iff s).trans ⟨fun p => ?_,fun v => t.shorten (v.2 d rfl)⟩⟩
    exact length_required (l.trans (lt_add_of_pos_right _ zero_lt_one)) ⟨C,s.bad,p⟩
  have lim : Limite a := ⟨nz,succ⟩
  obtain ⟨b,C,h,s,k⟩ := record_at_limit num bad lim
  exact ⟨b,C,h,s,k,fun _ => (avoiding_iff s).trans
    ⟨fun p => length_required ((Order.one_le_iff_ne_zero.mpr s.pos.ne').trans_lt s.small) ⟨C,s.bad,p⟩,
     fun v => s.limit_windows lim v.1⟩⟩

theorem sparse_excludes (s : ForwardBad a) : ¬ Ramsey (ω^a) ∧ a ≠ 3 := by
  refine ⟨?_,fun eq => not_three (eq ▸ s)⟩
  obtain ⟨_,h,_⟩ := s
  exact bad_excludes h

end Independent592
#print axioms Independent592.record_at_limit
#print axioms Independent592.forward_universal
#print axioms Independent592.sparse_excludes
