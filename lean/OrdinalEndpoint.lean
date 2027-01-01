import OrdinalBreaks

/-! 若每个点只有有限多个蓝前邻点，则凸红块可以保留右端点。
用有限编号描述有限性，避免对序数全集作有限集转换。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {a b α t u : O.{w}} {C : O.{w} → O.{w} → Prop} {h : O.{w} → ℕ}

def FiniteBack (α : O.{w}) (C : O.{w} → O.{w} → Prop) :=
  ∃ code : O.{w} → ℕ, (∀ i j, i < j → j < α → code i ≠ code j) ∧
    ∀ y < α, ∃ n, ∀ x < y, C x y → code x < n

theorem FiniteBack.pull (k : FiniteBack α C) {e} (p : Inside α e) :
    FiniteBack α (fun i j => C (e i) (e j)) := by
  obtain ⟨f,inj,cap⟩ := k
  refine ⟨f ∘ e,fun i j ij hj => inj _ _ (p.inc _ _ ij hj) (p.mem j hj),?_⟩
  intro y hy
  obtain ⟨n,q⟩ := cap _ (p.mem y hy)
  exact ⟨n,fun x xy => q _ (p.inc _ _ xy hy)⟩

theorem FiniteBack.thin (k : FiniteBack α C) {y} (hy : y < α) {U : Set O.{w}}
    (sub : U ⊆ Iio y) (ha : 0 < a) (big : Alta (· < ·) a U) :
    ∃ x ∈ U, ¬ C x y := by
  obtain ⟨f,inj,cap⟩ := k
  obtain ⟨n,q⟩ := cap y hy
  by_contra! all
  obtain ⟨j,_,t⟩ := big.pocos_colores f n (fun i hi => q i (sub hi) (all _ hi))
  apply (Independent592.Margin.unit_lt ha).not_ge
  apply t.cota (fun _ => 0) 1 (fun _ _ => zero_lt_one)
  intro i hi l hl il
  exact (inj i l il ((show l < y from sub hl.1).trans hy) (hi.2.trans hl.2.symm)).elim

theorem PersistentWindow.shorten (p : PersistentWindow α C u) (le : t ≤ u) :
    PersistentWindow α C t := by
  intro e incl l hl
  obtain ⟨i,hi,lt,red⟩ := p e incl l hl
  have m : i+t ≤ i+u := add_le_add_right le _
  refine ⟨i,hi,m.trans_lt lt,?_⟩
  rintro ⟨x,hx,y,hy,xy,c⟩
  exact red ⟨x,⟨hx.1,hx.2.trans_le m⟩,y,⟨hy.1,hy.2.trans_le m⟩,xy,c⟩

theorem Layers.endpoint (s : Layers (a+1) b C h) (k : FiniteBack (ω^(a+1)) C) (ha : 0 < a) :
    PersistentWindow (ω^(a+1)) C (ω^a+1) := by
  intro e p l hl
  have m := s.pull p
  let B := fun i j => C (e i) (e j)
  have back : FiniteBack (ω^(a+1)) B := k.pull p
  have full : Alta (· < ·) (a+1) (Ico l (ω^(a+1))) := window_iff.mpr (add_omega0_opow hl).le
  obtain ⟨j,big⟩ := full.suma_numerable (h ∘ e) (fun x _ y hy => fun xy => m.mono x y xy hy.2)
  obtain ⟨x,hx,minimal⟩ := wellFounded_lt.has_min _ big.hay
  let z := x+ω^a
  have lt : ω^a < ω^(a+1) := (opow_lt_opow_iff_right one_lt_omega0).mpr
    (lt_add_of_pos_right _ zero_lt_one)
  have hz : z < ω^(a+1) := isPrincipal_add_omega0_opow _ hx.1.2 lt
  have const : ∀ y ∈ Ico x z, (h ∘ e) y = j := by
    intro y hy
    have left : j ≤ (h ∘ e) y := by
      rw [← hx.2]
      rcases hy.1.eq_or_lt with eq | less
      · exact (congrArg _ eq).le
      exact m.mono _ _ less (hy.2.trans hz)
    apply le_antisymm _ left
    by_contra! gap
    apply hy.2.not_ge
    apply big.medir id x y _ (fun _ _ _ _ => id)
    intro u hu
    refine ⟨le_of_not_gt (minimal u hu),?_⟩
    by_contra! le
    have g : (h ∘ e) y ≤ (h ∘ e) u := by
      rcases le.eq_or_lt with eq | less
      · exact (congrArg _ eq).le
      exact m.mono _ _ less hu.1.2
    exact gap.not_ge (g.trans_eq hu.2)
  have xz : x < z := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have clean : ∃ i ∈ Ico x z, ∀ y ∈ Ico i z, ¬ B y z := by
    by_contra! bad
    obtain ⟨f,inj,cap⟩ := back
    obtain ⟨n,q⟩ := cap z hz
    have stop : ∀ N : ℕ, ∃ i ∈ Ico x z, ∀ y ∈ Ico i z, B y z → N ≤ f y := by
      intro N
      induction N with
      | zero => exact ⟨x,⟨le_rfl,xz⟩,fun _ _ _ => Nat.zero_le _⟩
      | succ N ih =>
        obtain ⟨i,hi,r⟩ := ih
        by_cases hit : ∃ y ∈ Ico i z, B y z ∧ f y = N
        · obtain ⟨y,hy,_,eq⟩ := hit
          have step : y+1 < z := by
            obtain ⟨d,hd,le⟩ := (Ordinal.lt_add_iff (opow_pos a omega0_pos).ne').mp hy.2
            apply (add_le_add_left le 1).trans_lt
            rw [add_assoc]
            exact (add_lt_add_iff_left x).mpr
              (isPrincipal_add_omega0_opow _ hd (Independent592.Margin.unit_lt ha))
          refine ⟨y+1,⟨hi.1.trans (hy.1.trans le_self_add),step⟩,?_⟩
          intro u hu edge
          have yu : y < u := (lt_add_of_pos_right _ zero_lt_one).trans_le hu.1
          exact Nat.succ_le_of_lt (lt_of_le_of_ne (r u ⟨hy.1.trans yu.le,hu.2⟩ edge)
            (fun e => inj y u yu (hu.2.trans hz) (eq.trans e)))
        refine ⟨i,hi,fun u hu edge => Nat.succ_le_of_lt (lt_of_le_of_ne (r u hu edge)
          (fun eq => hit ⟨u,hu,edge,eq.symm⟩))⟩
    obtain ⟨i,hi,r⟩ := stop n
    obtain ⟨y,hy,c⟩ := bad i hi
    exact (q y hy.2 c).not_ge (r y hy c)
  obtain ⟨i,hi,no⟩ := clean
  have endeq : i+ω^a = z := by
    have eq := Ordinal.add_sub_cancel_of_le hi.1
    have short : i-x < ω^a := (add_lt_add_iff_left x).mp (eq.le.trans_lt hi.2)
    calc
      i+ω^a = x+(i-x)+ω^a := by rw [eq]
      _ = z := by rw [add_assoc,add_omega0_opow short]
  refine ⟨i,hx.1.1.trans hi.1,?_,?_⟩
  · rw [← add_assoc,endeq]
    exact isPrincipal_add_omega0_opow _ hz ((Independent592.Margin.unit_lt ha).trans lt)
  rw [← add_assoc,endeq]
  rintro ⟨u,hu,y,hy,uy,c⟩
  have le : y ≤ z := by rw [← Order.succ_eq_add_one] at hy; exact Order.lt_succ_iff.mp hy.2
  have uz := uy.trans_le le
  rcases le.eq_or_lt with rfl | less
  · exact no _ ⟨hu.1,uz⟩ c
  exact m.diff _ _ uy (less.trans hz)
    ((const _ ⟨hi.1.trans hu.1,uz⟩).trans (const _ ⟨hi.1.trans hy.1,less⟩).symm) c

theorem Layers.exact_windows (s : Layers (a+1) b C h) (k : FiniteBack (ω^(a+1)) C)
    (ha : 0 < a) (t : O.{w}) : PersistentWindow (ω^(a+1)) C t ↔ t ≤ ω^a+1 := by
  refine ⟨fun p => le_of_not_gt fun lt => ?_,fun le => (s.endpoint k ha).shorten le⟩
  apply Breaks.upper ha (Breaks.recur (fun _ => s.hit))
  apply p.shorten
  rw [← one_add_one_eq_two,← add_assoc,← Order.succ_eq_add_one (ω^a+1)]
  exact Order.succ_le_of_lt lt

end Particion592.Rangos
#print axioms Particion592.Rangos.Layers.exact_windows
