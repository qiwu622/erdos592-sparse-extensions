import Necesidad

/-! 沿用固定研究稿 Cuatro 与 Necesidad 的实例和分情况，将结论加强至同一染色上的双重性质。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
namespace Cuatro
variable {a b c d γ θ κ : O.{w}} {g : Saltos.{w}} {f : Descenso.{w}}

theorem spectrum_result (num : Numerable (a+b+c+d)) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (b2 : ∀ i < a, i+b≤a) (b3 : ∀ i < a+b, i+c≤a+b)
    (b4 : ∀ i < a+b+c, i+d≤a+b+c) : Spectrum (ω^(a+b+c+d)) := by
  obtain ⟨f,p,q,r,cof⟩ := existe num
  have u := perdida_cortes ha (by decide : 0<3) (bosque_codigos f a)
  have v := reunir_en_banda p ha hb b2 u 1
  have w := reunir_en_banda q (add_pos_of_right hb _) hc b3 v 2
  have j := reunir_en_banda r (add_pos_of_right hc _) hd b4 w 1
  have e : (cuatro a b c).grado (a+b+c+d) < cuarto.banda 0 := by
    rw [cuarta a b c d _ hd le_rfl]
    decide
  exact pattern_spectrum formato4 x4 y4 noTrianguloCuarto (copia_fisica cof le_rfl 0)
    (add_pos_of_right hd _) e j (encaje p q r izquierda (by decide))
      (encaje p q r derecha (by decide))

end Cuatro

/-- Si la suma en el exponente superior tiene al menos cuatro términos,
basta conocer los cuatro últimos y una cota de numerabilidad. -/
theorem spectrum_four (τ ξ η ζ υ : Ordinal.{w}) (p : η ≤ ξ) (q : ζ ≤ η) (r : υ ≤ ζ)
    (num : Numerable (τ+ω^ξ+ω^η+ω^ζ+ω^υ)) :
    Spectrum (ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ)) := by
  exact Cuatro.spectrum_result num (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr p))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr q))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr r))

theorem spectrum_of_inadmissible {γ : O.{w}} (num : Numerable γ) (no : ¬Admisible γ) :
    Spectrum (ω^γ) := by
  cases forma γ with
  | vacia => exact (no (.inl rfl)).elim
  | uno ξ => exact (no (.inr (.inl ⟨ξ,rfl⟩))).elim
  | dos ξ η p => exact (no (.inr (.inr (.inl ⟨ξ,η,p,rfl⟩)))).elim
  | tres ξ η ζ p q =>
    apply spectrum_three ξ η ζ p q num
    by_contra e
    have ok (i : O.{w}) (n : ¬Ordinario i) : i=0 ∨ ω^i=i := by
      by_cases h : i=0
      · exact .inl h
      exact .inr (by_contra fun t => n ⟨h,t⟩)
    exact no (.inr (.inr (.inr ⟨ξ,η,ζ,p,q,rfl,
      ok ξ (fun t => e (.inl t)),ok η (fun t => e (.inr (.inl t))),
      ok ζ (fun t => e (.inr (.inr t)))⟩)))
  | cuatro τ ξ η ζ υ p q r => exact spectrum_four τ ξ η ζ υ p q r num

end Particion592.Rangos
#print axioms Particion592.Rangos.spectrum_four
#print axioms Particion592.Rangos.spectrum_of_inadmissible
