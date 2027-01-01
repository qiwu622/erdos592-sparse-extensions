import OrdinalProjection

/-! 序数半开区间的秩刻画。先在序数本身证明，再经间隔投影转移到任意关系。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe u w
variable {X : Type u} {r : X → X → Prop} {S : Set X}
variable {a b l h : Ordinal.{w}}

private theorem front (d : Ordinal.{w}) (n : ℕ) :
    d * ((n+1 : ℕ) : Ordinal.{w}) = d + d * n := by
  rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

theorem windows {P : Set Ordinal.{w} → Prop} (block : ∀ i, P (Ico i (i+b)))
    (n : ℕ) (fits : l+b*n ≤ h) : Cadena (fun x y : Ordinal.{w} => x < y) P (Ico l h) n := by
  induction n generalizing l with
  | zero => exact .cero _
  | succ n ih =>
    rw [front, ← add_assoc] at fits
    have bound : l+b ≤ h := le_self_add.trans fits
    refine Cadena.paso (A := Ico l (l+b)) (B := Ico (l+b) h) (fun _ hx => ⟨hx.1,hx.2.trans_le bound⟩)
      (fun _ hx => ⟨le_self_add.trans hx.1,hx.2⟩)
      (fun _ hx _ hy => hx.2.trans_le hy.1) (block l) (ih fits)

theorem full_window (a l : Ordinal.{w}) : Alta (fun x y : Ordinal.{w} => x < y) a (Ico l (l+ω^a)) := by
  induction a using WellFoundedLT.induction generalizing l with
  | ind a ih =>
    rw [Alta]
    refine ⟨⟨l,le_rfl,lt_add_of_pos_right _ (opow_pos _ omega0_pos)⟩,?_⟩
    intro b hb n
    exact windows (ih b hb) n ((add_lt_add_iff_left l).mpr
      (opow_mul_lt_opow (natCast_lt_omega0 n) hb)).le

theorem Copia.alta (e : Copia r S (ω^a)) : Alta r a S := by
  obtain ⟨f,mem,ord⟩ := e
  have src := full_window a 0
  rw [zero_add] at src
  refine (src.imagen (s := r) f (fun i _ j hj ij => ord i j ij hj.2)).subir ?_
  rintro _ ⟨i,hi,rfl⟩
  exact mem i hi.2

theorem chain_width {P : Set Ordinal.{w} → Prop} {U : Set Ordinal.{w}} {n : ℕ}
    (size : ∀ A, P A → ∀ i j, A ⊆ Ico i j → i+b ≤ j)
    (c : Cadena (fun x y : Ordinal.{w} => x < y) P U n) (nonneg : l ≤ h) (inc : U ⊆ Ico l h) :
    l+b*n ≤ h := by
  induction c generalizing l with
  | cero => simpa using nonneg
  | @paso _ A B n i j sep p _ ih =>
    rw [front, ← add_assoc]
    refine ih (size A p l h (i.trans inc)) ?_
    intro y hy
    exact ⟨size A p l y (fun x hx => ⟨(inc (i hx)).1,sep x hx y hy⟩),(inc (j hy)).2⟩

theorem window_iff : Alta (fun x y : Ordinal.{w} => x < y) a (Ico l h) ↔ l+ω^a ≤ h := by
  refine ⟨?_,fun fits => (full_window a l).subir
    (fun _ hx => ⟨hx.1,hx.2.trans_le fits⟩)⟩
  induction a using WellFoundedLT.induction generalizing l h with
  | ind a ih =>
    intro big
    obtain ⟨x,hx⟩ := big.hay
    have pos : l < h := hx.1.trans_lt hx.2
    by_cases e : a = 0
    · rw [e,opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt pos
    by_contra! small
    obtain ⟨d,hd,up⟩ := (Ordinal.lt_add_iff (opow_pos _ omega0_pos).ne').mp small
    obtain ⟨b,hb,n,ex⟩ := (lt_omega0_opow e).mp hd
    have low := chain_width (b := ω^b) (P := Alta (fun x y : Ordinal.{w} => x < y) b) (fun _ p _ _ sub => ih b hb (p.subir sub))
      (big.bloques hb n) pos.le Subset.rfl
    exact (not_lt_of_ge (low.trans up)) ((add_lt_add_iff_left l).mpr ex)

theorem Alta.gap_width (big : Alta r (b+a) S) (f : X → Ordinal.{w})
    (inc : ∀ x ∈ S, f x ∈ Ico l h) (gap : GapStrict r (fun x y : Ordinal.{w} => x < y) f S (Alta r b)) :
    l+ω^a ≤ h := by
  apply window_iff.mp
  apply (big.project_gap gap).subir
  rintro _ ⟨x,hx,rfl⟩
  exact inc x hx

theorem Alta.medir (big : Alta r a S) (f : X → Ordinal.{w}) (lo hi : Ordinal.{w})
    (ext : ∀ x ∈ S, lo ≤ f x ∧ f x < hi) (crece : Creciente r S f) : lo+ω^a ≤ hi := by
  have src : Alta r (0+a) S := by simpa using big
  exact src.gap_width f ext fun x hx y hy xy _ _ _ _ => crece x hx y hy xy

theorem Alta.cota (big : Alta r a S) (f : X → Ordinal.{w}) (hi : Ordinal.{w})
    (ext : ∀ x ∈ S, f x < hi) (crece : Creciente r S f) : ω^a ≤ hi := by
  simpa using big.medir f 0 hi (fun x hx => ⟨zero_le,ext x hx⟩) crece

end Particion592.Rangos
#print axioms Particion592.Rangos.window_iff
#print axioms Particion592.Rangos.Copia.alta
#print axioms Particion592.Rangos.Alta.gap_width
#print axioms Particion592.Rangos.Alta.cota
