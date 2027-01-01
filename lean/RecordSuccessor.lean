import RecordOrdinal

/-!
在后继指数的固定首层内，能关联到给定末点的左点都落在有限个二级纤维。
只要求二级编号在本层单调，各纤维秩严格不足。区间选取沿用 OrdinalEndpoint。
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos.Anclaje
universe u
variable {a b : O.{u}} {e : ℕ → O.{u}} {C : O.{u} → O.{u} → Prop}
variable {h g : O.{u} → ℕ}

theorem bounded_endpoint (s : Layers (a+1) b C h) (ha : 0 < a)
    (mon : ∀ i, Sube g (Fibra h (Iio (ω^(a+1))) i))
    (thin : ∀ i j, ¬ Alta (· < ·) a (Fibra g (Fibra h (Iio (ω^(a+1))) i) j))
    (bound : ∀ x y, C x y → g x < h y) :
    PersistentWindow (ω^(a+1)) C (ω^a+1) := by
  intro e p l hl
  have m := s.pull p
  let B := fun i j => C (e i) (e j)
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
  have member (u : O.{u}) (hu : u ∈ Ico x z) :
      e u ∈ Fibra h (Iio (ω^(a+1))) j :=
    ⟨p.mem _ (hu.2.trans hz),const u hu⟩
  have found : ∃ i ∈ Ico x z, h (e z) ≤ g (e i) := by
    by_contra! low
    have high : Alta (· < ·) a (Ico x z) := full_window a x
    obtain ⟨t,_,u⟩ := high.pocos_colores (g ∘ e) (h (e z)) low
    apply thin j t
    apply (u.imagen (s:=(· < ·)) e (fun _ _ _ hv ij => p.inc _ _ ij (hv.1.2.trans hz))).subir
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨member v hv.1,hv.2⟩
  obtain ⟨i,hi,above⟩ := found
  have no : ∀ y ∈ Ico i z, ¬ B y z := by
    intro y hy edge
    apply (bound _ _ edge).not_ge
    apply above.trans
    rcases hy.1.eq_or_lt with eq|less
    · exact (congrArg (g ∘ e) eq).le
    exact mon j _ (member _ hi) _ (member _ ⟨hi.1.trans hy.1,hy.2⟩)
      (p.inc _ _ less (hy.2.trans hz))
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


/-- 这里 2+1≤a 同时包含有限、极限及任意后继的情形。 -/
theorem record_successor (p : 2+1 ≤ a) (enum : Tiene e (ω^(a+1))) :
    ∃ C h, Layers (a+1) a C h ∧ FiniteForward (ω^(a+1)) C ∧
      PersistentWindow (ω^(a+1)) C (ω^a+1) := by
  have pa : 0 < a := lt_of_lt_of_le (zero_lt_two : (0:O.{u})<2) (le_self_add.trans p)
  have ac (x) (hx : x ∈ Iio (ω^(a+1))) : x/(ω^a)<ω := by
    simpa using (cociente a (b:=1) hx)
  let f := fun x => natural (x/(ω^a))
  let g := fun x => tramo e (ω^a) (x%(ω^a))
  have asc : Sube f (Iio (ω^(a+1))) := by
    intro x hx y hy t
    apply Nat.cast_le (α:=O.{u}) |>.mp
    have h := Ordinal.div_le_left t.le (ω^a)
    rw [natural_eq (ac x hx),natural_eq (ac y hy)] at h
    exact h
  have small (i : ℕ) : ¬ Alta (· < ·) (a+1) (Fibra f (Iio (ω^(a+1))) i) := by
    apply fibras (d:=(i:O.{u})) zero_lt_one _ (by rw [opow_one];exact natCast_lt_omega0 _)
    intro x hx
    exact ((natural_eq (ac x hx.1)).trans (congrArg (fun l : ℕ => (l:O.{u})) hx.2)).le
  have inside (S : Set O.{u}) (inc : S ⊆ Iio (ω^(a+1))) (i : ℕ) :
      Sube g (Fibra f S i) ∧ ∀ j, ¬ Alta (· < ·) a (Fibra g (Fibra f S i) j) := by
    let S₁ := Fibra f S i
    have igualF (x y) (hx : x ∈ S₁) (hy : y ∈ S₁) : x/(ω^a) = y/(ω^a) :=
      (natural_eq (ac x (inc hx.1))).trans
        ((congrArg (fun l : ℕ => (l:O.{u})) (hx.2.trans hy.2.symm)).trans
          (natural_eq (ac y (inc hy.1))).symm)
    have creciente : Creciente (· < ·) S₁ (fun x => x%(ω^a)) :=
      fun _ hx _ hy lt => resto lt (igualF _ _ hx hy)
    have sub : Sube g S₁ := fun _ hx _ hy z =>
      tramo_le (cabe enum) (creciente _ hx _ hy z).le (mod_lt _ (opow_pos _ omega0_pos).ne')
    have corte (x) (_hx : x ∈ S₁) : x%(ω^a) ≤ e (g x) ∧ e (g x) < ω^a :=
      numTramo (cabe enum) (mod_lt _ (opow_pos _ omega0_pos).ne')
    have no₁ : ∀ j, ¬ Alta (· < ·) a (Fibra g S₁ j) := by
      intro j u
      obtain ⟨x,hx,k⟩ := u.hay
      refine no_cabe (fun y => y%(ω^a))
        (fun _ hy _ hz => creciente _ hy.1 _ hz.1) pa (corte x hx).2 ?_ u
      intro y hy
      rw [k,← hy.2]
      exact (corte y hy.1).1
    exact ⟨sub,no₁⟩
  have step (S) (inc : S ⊆ Iio (ω^(a+1))) (i : ℕ)
      (t : Alta (· < ·) a (Fibra f S i)) (n : ℕ) :
      ∃ j > n, Alta (· < ·) (2:O.{u}) (Fibra g (Fibra f S i) j) :=
    grande t (inside S inc i).2 (inside S inc i).1 p n
  obtain ⟨s,k⟩ := record_layers enum f g asc pa (lt_add_of_pos_right _ zero_lt_one) small step
  refine ⟨Recorded e f g,f,s,k,bounded_endpoint s pa (g:=g)
    (fun i => (inside _ Subset.rfl i).1) (fun i => (inside _ Subset.rfl i).2) ?_⟩
  exact fun x _ h => lt_of_le_of_lt (Nat.le_add_left (g x) (f x)) h.1

end Particion592.Rangos.Anclaje
#print axioms Particion592.Rangos.Anclaje.bounded_endpoint
#print axioms Particion592.Rangos.Anclaje.record_successor
