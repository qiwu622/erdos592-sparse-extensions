import OrdinalAnchors
import OrdinalLayerPattern
import OrdinalExtension

/-! 不使用正向覆盖的必要条件。所有候选集以外的指数都给出分层障碍。 -/
noncomputable section
open Set Ordinal Cardinal
open scoped Ordinal Cardinal
namespace Particion592.Rangos
universe w
variable {a : O.{w}}

theorem count_power (num : a.card ≤ ℵ₀) : Numerable (ω^a) :=
  de_cardinal ((card_opow_le _ _).trans (max_le le_rfl (max_le card_omega0.le num)))

theorem not_candidate_layers (num : a.card ≤ ℵ₀) (bad : ¬ Candidato a) : Layered a := by
  rcases Anclaje.quitar a (fun z => bad (.inl z)) with ⟨d,rfl⟩|⟨u,v,rfl,le⟩
  · apply ForwardLayers.forget
    apply LayerProof.layers_of_inadmissible
    · exact de_cardinal ((Ordinal.card_le_card (right_le_opow _ one_lt_omega0)).trans num)
    exact fun t => bad (.inr (.inr ⟨_,rfl,t⟩))
  obtain ⟨e,he⟩ := count_power num
  by_cases z : v = 0
  · subst v
    rw [opow_zero] at le he bad ⊢
    have lt : 1 < u := lt_of_le_of_ne le (fun eq => bad (.inr (.inl (by rw [← eq,one_add_one_eq_two]))))
    have two := Order.succ_le_of_lt lt
    rw [Order.succ_eq_add_one,one_add_one_eq_two] at two
    obtain ⟨C,h,s,_⟩ := Anclaje.succ_sparse two (e := e) he
    exact ⟨u,C,h,s⟩
  have lt := Independent592.Margin.unit_lt (lt_of_le_of_ne zero_le (Ne.symm z))
  have two := Order.succ_le_of_lt lt
  rw [Order.succ_eq_add_one,one_add_one_eq_two] at two
  obtain ⟨C,h,s,_⟩ := Anclaje.limit_sparse two (a := u) (by rwa [add_omega0_opow lt]) (e := e) he
  exact ⟨u+1,C,h,s⟩

def BadAt (a : O.{w}) (C : O.{w} → O.{w} → Prop) :=
  TriangleFreeAt (ω^a) C ∧ ∀ U ⊆ Iio (ω^a), Alta (· < ·) a U → EdgeOn (· < ·) C U

def Attains (a t : O.{w}) :=
  ∃ C, BadAt a C ∧ PersistentWindow (ω^a) C t

theorem Layers.bad {b : O.{w}} {C : O.{w} → O.{w} → Prop} {h : O.{w} → ℕ} (s : Layers a b C h) : BadAt a C := ⟨s.tri,fun _ => s.hit⟩

theorem successor_bound (num : (a+1).card ≤ ℵ₀) (ha : 2 ≤ a) (t : O.{w}) :
    Attains (a+1) t ↔ t ≤ ω^a+1 := by
  constructor
  · rintro ⟨C,⟨_,hit⟩,p⟩
    by_contra! lt
    apply Breaks.upper (zero_lt_two.trans_le ha) (Breaks.recur hit)
    apply p.shorten
    rw [← one_add_one_eq_two,← add_assoc,← Order.succ_eq_add_one (ω^a+1)]
    exact Order.succ_le_of_lt lt
  intro le
  obtain ⟨C,_,s,_,k⟩ := successor_exact ha (count_power num)
  exact ⟨C,s.bad,(k t).mpr le⟩

theorem window_lt {C : O.{w} → O.{w} → Prop} {t : O.{w}} (p : PersistentWindow (ω^a) C t) :
    t < ω^a := by
  obtain ⟨_,_,lt,_⟩ := p id (.identity _) 0 (opow_pos _ omega0_pos)
  exact le_add_self.trans_lt lt

theorem limit_bound (num : a.card ≤ ℵ₀) (ha : Limite a) (bad : ¬ Candidato a) :
    ∃ C, BadAt a C ∧ ∀ t, PersistentWindow (ω^a) C t ↔ t < ω^a := by
  obtain ⟨b,C,h,s⟩ := not_candidate_layers num bad
  exact ⟨C,s.bad,fun _ => ⟨window_lt,fun ht => s.limit_windows ha ht⟩⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.not_candidate_layers
#print axioms Particion592.Rangos.successor_bound
#print axioms Particion592.Rangos.limit_bound
