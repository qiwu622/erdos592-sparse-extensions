import OrdinalLayers

/-! 奇数段交织的最后一段在左侧。右词的所有整数都被左词的一个整数严格控制。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {p : Patron} {m : ℕ} {d α : O.{w}} {f : Descenso.{w}} {g : Pintor}

def FiniteForward (α : O.{w}) (C : O.{w} → O.{w} → Prop) :=
  ∀ x < α, {y | x < y ∧ y < α ∧ C x y}.Finite

theorem last_cap {x y : Palabra} (form : Formato p m) (blue : Paint p g x y) :
    ∃ a ∈ x, ∀ b ∈ y, b < a := by
  obtain ⟨e⟩ := blue
  have len := form.2.1
  have last : e.t (2*m) ∈ x := by
    have t := e.ultimo (2*m) (by omega)
    simp only [lado,Nat.mul_mod_right,↓reduceIte] at t
    exact t
  refine ⟨_,last,?_⟩
  intro b hb
  obtain ⟨i,hi,le⟩ := e.cubre b (.inr hb)
  have mono : StrictMono e.t := strictMono_nat_of_lt_succ e.crece
  have bound := le.trans (mono.monotone (show i ≤ 2*m by omega))
  exact lt_of_le_of_ne bound (fun eq => e.distintos _ last (eq ▸ hb))

theorem finite_words (n : ℕ) :
    {x : Palabra | x.Pairwise (· < ·) ∧ ∀ b ∈ x, b < n}.Finite := by
  classical
  let S := {x : Palabra | x.Pairwise (· < ·) ∧ ∀ b ∈ x, b < n}
  have inj : InjOn (fun x : Palabra => x.toFinset) S := by
    intro x hx y hy eq
    change x.toFinset = y.toFinset at eq
    apply List.Perm.eq_of_pairwise (l₁ := x) (l₂ := y) (le := (· < ·)) (by
      intro a b _ _ h k
      exact (h.asymm k).elim) hx.1 hy.1
    apply (List.perm_ext_iff_of_nodup hx.1.nodup hy.1.nodup).mpr
    intro b
    exact List.mem_toFinset.symm.trans (by rw [eq,List.mem_toFinset])
  apply Finite.of_finite_image _ inj
  apply (Finset.powerset (Finset.range n)).finite_toSet.subset
  rintro _ ⟨x,hx,rfl⟩
  exact Finset.mem_powerset.mpr (fun b hb => Finset.mem_range.mpr
    (hx.2 b (List.mem_toFinset.mp hb)))

theorem pattern_forward {w : O.{w} → Palabra} (form : Formato p m)
    (mem : ∀ i < α, w i ∈ Fisicos f d 0)
    (ord : ∀ i j, i < j → j < α → lexN (w i) (w j)) :
    FiniteForward α (fun i j => Paint p g (w i) (w j)) := by
  intro i _
  let A := {j | i < j ∧ j < α ∧ Paint p g (w i) (w j)}
  have inj : InjOn w A := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with lt|e|lt
    · have h := ord j k lt hk.2.1
      rw [eq] at h
      exact (lex_asim h h).elim
    · exact e
    have h := ord k j lt hj.2.1
    rw [eq] at h
    exact (lex_asim h h).elim
  apply Finite.of_finite_image _ inj
  apply (finite_words (w i).sum).subset
  rintro _ ⟨j,hj,rfl⟩
  obtain ⟨a,ha,lt⟩ := last_cap form hj.2.2
  have le (v : List ℕ) (u : ℕ) (hu : u ∈ v) : u ≤ v.sum := by
    induction v with
    | nil => simp at hu
    | cons z t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hu with rfl|h
      · omega
      exact (ih h).trans (Nat.le_add_left _ _)
  exact ⟨(mem _ hj.2.1).2.1,fun b hb => (lt b hb).trans_le (le _ _ ha)⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.pattern_forward
