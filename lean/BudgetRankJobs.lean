import BudgetArray
import BudgetCofinal

/-!
把一个正秩副本拆为 ω 行。每行任意靠后的取点要求合成可数请求表。
满足全部请求的子集仍含原秩的副本。
-/
noncomputable section
open Set Ordinal Cardinal Particion592.Rangos.Anclaje
open scoped Ordinal Cardinal
namespace Particion592.Rangos.BudgetRows
universe u
variable {a b α : O.{u}} {c : O.{u} → ℕ} {S : Set O.{u}}

def name (α : O.{u}) (e : ℕ → O.{u}) (x : O.{u}) :=
  if x < α then indice e x + 1 else 0

theorem unique_name {e : ℕ → O.{u}} (enum : Tiene e α) {x y} (hx : x < α)
    (eq : name α e x = name α e y) : x = y := by
  unfold name at eq
  rw [ite_eq_left hx] at eq
  by_cases hy : y < α
  · rw [ite_eq_left hy] at eq
    exact enum_inj enum hx hy (Nat.succ.inj eq)
  rw [ite_eq_right hy] at eq
  omega

theorem reach (p : 0 < b) (h : Alta (· < ·) b S)
    (inj : InjOn c S) (m : ℕ) : ∃ x ∈ S, m < c x := by
  by_contra! z
  obtain ⟨k,_,t⟩ := h.pocos_colores c (m+1) (fun x hx => Nat.lt_succ_of_le (z x hx))
  cases t.bloques p 2 with
  | paso u v s l q =>
    cases q with
    | paso w _ _ r _ =>
      obtain ⟨x,hx⟩ := l.hay
      obtain ⟨y,hy⟩ := r.hay
      exact (s _ hx _ (w hy)).ne (inj (u hx).1 (v (w hy)).1 ((u hx).2.trans (v (w hy)).2.symm))

theorem jobs (p : 0 < b) (h : Alta (· < ·) b S) (inj : InjOn c S) :
    BudgetFusion.Requests c (fun T => Alta (· < ·) b T) S := by
  classical
  obtain ⟨f,mem,lt⟩ := ordinal_rank_iff.mp h
  have top (i : O.{u}) (hi : i < ω^b) (k : ℕ) : i+(k:O.{u}) < ω^b :=
    isPrincipal_add_omega0_opow _ hi
      ((natCast_lt_omega0 _).trans_le (by
        simpa only [opow_one] using (opow_le_opow_iff_right one_lt_omega0).mpr
          (show (1:O.{u}) ≤ b from Order.one_le_iff_ne_zero.mpr p.ne')))
  have line (i : O.{u}) (hi : i < ω^b) (m : ℕ) :
      ∃ x ∈ S, (∃ k : ℕ, x = f (i+(k:O.{u}))) ∧ m < c x := by
    let R := {x | ∃ k : ℕ, x = f (i+(k:O.{u}))}
    have inside : R ⊆ S := by
      rintro _ ⟨k,rfl⟩; exact mem _ (top _ hi k)
    have high : Alta (· < ·) (1:O.{u}) R := by
      apply Copia.alta
      rw [opow_one]
      refine ⟨fun j => f (i+j),fun j hj => ⟨natural j,?_⟩,?_⟩
      · rw [← natural_eq hj]
      intro j l t hl
      exact lt _ _ ((add_lt_add_iff_left _).mpr t) (by
        simpa only [← natural_eq hl] using top _ hi (natural l))
    obtain ⟨x,hx,u⟩ := reach zero_lt_one high (inj.mono inside) m
    exact ⟨x,inside hx,hx,u⟩
  let J (n : ℕ) (x : O.{u}) := ∀ i < ω^b, c (f i) = n → ∃ k : ℕ, x = f (i+(k:O.{u}))
  refine ⟨J,?_,?_⟩
  · intro n m
    by_cases q : ∃ i < ω^b, c (f i) = n
    · obtain ⟨i,hi,rfl⟩ := q
      obtain ⟨x,hx,e,u⟩ := line i hi m
      refine ⟨x,hx,?_,u⟩
      intro j hj eq
      have a := inj (mem _ hj) (mem _ hi) eq
      rcases lt_trichotomy j i with v|rfl|v
      · exact ((lt _ _ v hi).ne a).elim
      · exact e
      exact ((lt _ _ v hj).ne a.symm).elim
    obtain ⟨x,hx,u⟩ := reach p h inj m
    exact ⟨x,hx,fun i hi eq => (q ⟨i,hi,eq⟩).elim,u⟩
  intro T _ hit
  have more (i : O.{u}) (hi : i < ω^b) (n : ℕ) :
      ∃ k : ℕ, n < k ∧ T (f (i+(k:O.{u}))) := by
    obtain ⟨x,hx,w⟩ := hit (c (f (i+((n+1:ℕ):O.{u}))))
    obtain ⟨k,rfl⟩ := w _ (top _ hi _) rfl
    exact ⟨n+1+k,by omega,by rwa [Nat.cast_add,← add_assoc]⟩
  let take (i : O.{u}) (n : ℕ) := if q : i < ω^b then (more i q n).choose else 0
  let t (i : O.{u}) : ℕ → ℕ := Nat.rec (take i 0) (fun _ x => take i x)
  have step i (hi : i < ω^b) n : n < take i n ∧ T (f (i+(take i n:O.{u}))) := by
    unfold take; rw [dite_eq_left hi]; exact (more i hi n).choose_spec
  have rise i (hi : i < ω^b) : StrictMono (t i) :=
    strictMono_nat_of_lt_succ fun n => (step _ hi (t i n)).1
  have useT (i : O.{u}) (hi : i < ω^b) (n : ℕ) : T (f (i+(Nat.cast (R:=O.{u}) (t i n)))) := by
    cases n with
    | zero => exact (step _ hi 0).2
    | succ n => exact (step _ hi (t i n)).2
  let r (x : O.{u}) := ω*(x/ω)
  let l (x : O.{u}) := natural (x%ω)
  have leR x : r x ≤ x := by
    have z := Ordinal.div_add_mod x (ω:O.{u})
    exact (le_self_add.trans_eq z)
  let F x := f (r x + (Nat.cast (R:=O.{u}) (t (r x) (l x))))
  apply Copia.alta
  refine ⟨F,fun i hi => useT (r i) ((leR i).trans_lt hi) (l i),?_⟩
  intro x y xy hy
  have hr := (leR y).trans_lt hy
  unfold F
  refine lt _ _ ?_ (top _ hr _)
  rcases (Ordinal.div_le_left xy.le ω).eq_or_lt with eq|u
  · have v : l x < l y := by
      apply Nat.cast_lt (α:=O.{u}) |>.mp
      unfold l
      rw [← natural_eq (mod_lt _ omega0_pos.ne'),← natural_eq (mod_lt _ omega0_pos.ne')]
      exact resto xy eq
    have rr : r x = r y := congrArg (ω * ·) eq
    rw [rr]
    exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (rise _ hr v))
  have s : x/ω + 1 ≤ y/ω := by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt u
  refine lt_of_lt_of_le ?_ ((mul_le_mul_of_nonneg_left s zero_le).trans le_self_add)
  rw [mul_add,mul_one]
  exact (add_lt_add_iff_left _).mpr (natCast_lt_omega0 _)

end Particion592.Rangos.BudgetRows
#print axioms Particion592.Rangos.BudgetRows.jobs
