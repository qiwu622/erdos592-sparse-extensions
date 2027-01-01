import OrdinalDichotomy
import Problem592Statement

/-! 直接在题面的边上验证坏染色。两个方向都不需要正向覆盖、图论接口或可数性。 -/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos
open scoped Ordinal Cardinal
namespace Independent592
universe u
variable {a α : Ordinal.{u}} {C : Ordinal.{u} → Ordinal.{u} → Prop}

theorem classified_candidate (a : Ordinal.{u}) : Classified a ↔ Candidato a :=
  (cantor_form_iff a).symm.trans (Erdos592.Canon.respuesta a)

def idxOf (i : α.ToType) : Ordinal.{u} := i.toOrd.val

theorem idx_mem (i : α.ToType) : idxOf i < α := i.toOrd.property

theorem idx_strict (α : Ordinal.{u}) : StrictMono (idxOf (α := α)) :=
  fun _ _ h => ToType.mk.symm.strictMono h

def point (i : Ordinal.{u}) (hi : i < α) : α.ToType := ToType.mk ⟨i,hi⟩

theorem point_idx (i : Ordinal.{u}) (hi : i < α) : idxOf (point i hi) = i :=
  congrArg Subtype.val (ToType.mk.symm_apply_apply ⟨i,hi⟩)

theorem idx_point (i : α.ToType) : point (idxOf i) (idx_mem i) = i :=
  ToType.mk.apply_symm_apply i

theorem bad_excludes (b : BadAt a C) : ¬ Ramsey (ω^a) := by
  classical
  let α := ω^a
  let c : Edge α → Colour := fun p =>
    if C (idxOf p.val.1) (idxOf p.val.2) then .blue else .red
  intro r
  rcases r c with ⟨f,hf,red⟩ | ⟨i,j,k,ij,jk,u,v,w⟩
  · let g := fun x : α.ToType => idxOf (f x)
    have sg : StrictMono g := (idx_strict α).comp hf
    have full : Alta (· < ·) a (range g) := by
      let e := fun i => if hi : i < α then g (point i hi) else 0
      apply Copia.alta
      refine ⟨e,?_,?_⟩
      · intro i hi
        exact ⟨point i hi,(show e i = g (point i hi) from dite_eq_left hi).symm⟩
      intro i j lt hj
      rw [show e i = _ from dite_eq_left (lt.trans hj),show e j = _ from dite_eq_left hj]
      exact sg (ToType.mk.strictMono (show (⟨i,lt.trans hj⟩ : Iio α) < ⟨j,hj⟩ from lt))
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,lt,edge⟩ := b.2 _ (by
      rintro _ ⟨i,rfl⟩
      exact idx_mem (f i)) full
    have h := red i j (sg.lt_iff_lt.mp lt)
    change C (idxOf (f i)) (idxOf (f j)) at edge
    simp [c,edge] at h
  have blue (p : Edge α) (h : c p = .blue) : C (idxOf p.val.1) (idxOf p.val.2) := by
    by_contra no
    simp [c,no] at h
  exact b.1 _ _ _ (idx_strict α ij) (idx_strict α jk) (idx_mem k)
    (blue _ u) (blue _ v) (blue _ w)

theorem bad_iff_failure (a : Ordinal.{u}) : (∃ C, BadAt a C) ↔ ¬ Ramsey (ω^a) := by
  classical
  refine ⟨fun ⟨_,b⟩ => bad_excludes b,?_⟩
  intro h
  rw [edge_form_iff_bool] at h
  obtain ⟨c,hc⟩ := not_forall.mp h
  let α := ω^a
  let d := point 0 (show 0 < α from opow_pos _ omega0_pos)
  let g := fun i => if hi : i < α then point i hi else d
  have sg (i j) (lt : i < j) (hj : j < α) : g i < g j := by
    rw [show g i = _ from dite_eq_left (lt.trans hj),show g j = _ from dite_eq_left hj]
    exact ToType.mk.strictMono (show (⟨i,lt.trans hj⟩ : Iio α) < ⟨j,hj⟩ from lt)
  refine ⟨fun i j => c (g i) (g j) = true,?_,?_⟩
  · intro i j k ij jk hk u v w
    exact hc (.inr ⟨_,_,_,sg _ _ ij (jk.trans hk),sg _ _ jk hk,u,v,w⟩)
  intro U sub big
  obtain ⟨e,mem,ord⟩ := ordinal_rank_iff.mp big
  let f := fun i : α.ToType => g (e (idxOf i))
  have lt {i j : α.ToType} (ij : i < j) : e (idxOf i) < e (idxOf j) :=
    ord _ _ (idx_strict α ij) (idx_mem j)
  by_contra no
  apply hc
  refine .inl ⟨f,fun _ j ij => sg _ _ (lt ij) (sub (mem _ (idx_mem j))),?_⟩
  intro i j ij
  cases eq : c (f i) (f j) with
  | false => rfl
  | true => exact (no ⟨_,mem _ (idx_mem i),_,mem _ (idx_mem j),lt ij,eq⟩).elim

theorem excluded_layers (num : a.card ≤ ℵ₀) (bad : ¬ Classified a) : Layered a :=
  not_candidate_layers num (fun p => bad ((classified_candidate a).mpr p))

theorem edge_necessary (num : a.card ≤ ℵ₀) : Ramsey (ω^a) → Classified a := by
  intro h
  by_contra bad
  obtain ⟨_,_,_,s⟩ := excluded_layers num bad
  exact bad_excludes s.bad h

end Independent592
#print axioms Independent592.bad_iff_failure
#print axioms Independent592.edge_necessary
