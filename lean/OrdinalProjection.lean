import OrdinalRank

/-! 中间存在高秩块时才要求严格分离。2n+1 个块足够投影出 n+1 个块。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe u v w
variable {X : Type u} {Y : Type v} {r : X → X → Prop} {s : Y → Y → Prop}
variable {P : Set X → Prop} {Q : Set Y → Prop} {S T : Set X} {a b : Ordinal.{w}}

def GapStrict (r : X → X → Prop) (s : Y → Y → Prop) (f : X → Y)
    (S : Set X) (P : Set X → Prop) :=
  ∀ x ∈ S, ∀ z ∈ S, r x z → ∀ U ⊆ S, P U → (∀ y ∈ U, r x y ∧ r y z) → s (f x) (f z)

variable {f : X → Y}

theorem GapStrict.restrict (g : GapStrict r s f S P) (inc : T ⊆ S) : GapStrict r s f T P :=
  fun x hx z hz rel U u => g x (inc hx) z (inc hz) rel U (u.trans inc)

theorem Cadena.spaced {n : ℕ} (c : Cadena r P S (2*n+1))
    (gap : GapStrict r s f S P) (map : ∀ A ⊆ S, P A → Q (f '' A)) :
    Cadena s Q (f '' S) (n+1) := by
  induction n generalizing S with
  | zero =>
    cases c with
    | paso i _ _ p _ =>
      exact .paso (image_mono i) (empty_subset _) (fun _ _ _ h => h.elim) (map _ i p) (.cero _)
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega] at c
    cases c with
    | @paso _ A B _ u v l p rest =>
      cases rest with
      | @paso _ C D _ i j m q tail =>
        have d := j.trans v
        refine .paso (image_mono u) (image_mono d) ?_ (map _ u p)
          (ih tail (gap.restrict d) (fun U h => map U (h.trans d)))
        rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
        exact gap x (u hx) z (d hz) (l x hx z (j hz)) C (i.trans v) q
          (fun y hy => ⟨l x hx y (i hy),m y hy z hz⟩)

theorem Alta.project_gap (h : Alta r (a+b) S) (gap : GapStrict r s f S (Alta r a)) :
    Alta s b (f '' S) := by
  induction b using WellFoundedLT.induction generalizing S with
  | ind b ih =>
    rw [Alta]
    refine ⟨h.hay.image f,?_⟩
    intro d lt n
    cases n with
    | zero => exact .cero _
    | succ n =>
      apply (h.bloques ((add_lt_add_iff_left a).mpr lt) (2*n+1)).spaced
      · exact fun x hx z hz rel U sub big => gap x hx z hz rel U sub (big.bajar le_self_add)
      · exact fun U sub big => ih d lt big (gap.restrict sub)

/-- 弱保序只需在同一像的两端之间能推出常值。 -/
theorem gap_of_flat
    (mono : ∀ x ∈ S, ∀ z ∈ S, r x z → f x = f z ∨ s (f x) (f z))
    (flat : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x y → r y z → f x = f z → f y = f x)
    (thin : ∀ y, ¬ Alta r a (Fibra f S y)) : GapStrict r s f S (Alta r a) := by
  intro x hx z hz rel U inc big inside
  apply (mono x hx z hz rel).resolve_left
  intro e
  apply thin (f x)
  exact big.subir fun y hy => ⟨inc hy,flat x hx y (inc hy) z hz (inside y hy).1 (inside y hy).2 e⟩

theorem Alta.producto (h : Alta r (a+b) S) (f : X → Y)
    (asym : ∀ {y z}, s y z → s z y → False)
    (mono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x = f y ∨ s (f x) (f y))
    (noc : ∀ y, ¬ Alta r a (Fibra f S y)) : Alta s b (f '' S) := by
  refine h.project_gap (gap_of_flat mono ?_ noc)
  intro x hx y hy z hz xy yz eq
  apply (mono y hy z hz yz).elim (fun e => e.trans eq.symm)
  intro right
  rw [← eq] at right
  exact ((mono x hx y hy xy).resolve_right (fun left => asym left right)).symm

theorem Alta.imagen (h : Alta r a S) (f : X → Y)
    (fi : ∀ x ∈ S, ∀ y ∈ S, r x y → s (f x) (f y)) : Alta s a (f '' S) := by
  have h' : Alta r (0+a) S := by simpa using h
  exact h'.project_gap fun x hx y hy xy _ _ _ _ => fi x hx y hy xy

end Particion592.Rangos
#print axioms Particion592.Rangos.Cadena.spaced
#print axioms Particion592.Rangos.Alta.project_gap
#print axioms Particion592.Rangos.Alta.producto
#print axioms Particion592.Rangos.Alta.imagen
