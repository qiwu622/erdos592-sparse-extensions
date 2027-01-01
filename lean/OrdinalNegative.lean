import OrdinalPullback

/-! 三个位置的模式实例、Ordinario 定义和分情况取自固定稿本 Negativo.lean。
将原先的 Falla 目标统一加强为 Spectrum，再以 Spectrum.falla 导出原接口。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {f : Descenso.{w}} {ξ η ζ d : O.{w}}
variable {p : Patron} {m : ℕ} {X Y : Meta}
theorem falla_general {esc : Escala.{w}} {γ : O.{w}} {q : Prueba}
    (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (prohibido : ∀ {a b c : Vertice}, Azul p a b → Azul p a c → Azul p b c → False)
    (c : ∀ n, Copia lexN (Fisicos f γ n) (H γ))
    (pos : 0 < γ) (hesc : esc.grado γ < p.banda 0)
    (perdida : Perdida lexN γ (cod f γ) q) (px : Pide f esc γ q X) (py : Pide f esc γ q Y) :
    Falla (H γ) := by
  exact (pattern_spectrum form iz der prohibido (c 0) pos hesc perdida px py).falla

theorem de_patron (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (prohibido : ∀ {a b c : Vertice}, Azul p a b → Azul p a c → Azul p b c → False)
    (pat : ∀ f, TresBandas f ξ η ζ → ∃ q : Prueba,
      Perdida lexN (Exponente ξ η ζ) (cod f (Exponente ξ η ζ)) q ∧
      Pide f (tres ξ η) (Exponente ξ η ζ) q X ∧ Pide f (tres ξ η) (Exponente ξ η ζ) q Y) :
    Spectrum (ω^(Exponente ξ η ζ)) := by
  obtain ⟨f,bandas,_,c⟩ := representacion num le lt
  obtain ⟨q,perdida,px,py⟩ := pat f bandas
  have b : (tres ξ η).grado (Exponente ξ η ζ) ≤ 3 := by
    simp only [tres,escalaTres];split <;> first | decide | (split <;> decide)
  exact pattern_spectrum form iz der prohibido (c 0) (add_pos_of_right (opow_pos _ omega0_pos) _)
    (b.trans_lt (lt_of_lt_of_le (by decide : 3<4) form.2.2.1)) perdida px py

private theorem ancho_a (h : η ≤ ξ) : ∀ b < ω^ξ, b+ω^η ≤ ω^ξ := by
  intro b hb
  simpa using intervalo (θ:=0) (by simpa using hb : b < 0+ω^ξ)
    ((opow_le_opow_iff_right one_lt_omega0).mpr h)

private theorem ancho_b (h : ζ ≤ η) (ξ : O.{w}) :
    ∀ b < ω^ξ + ω^η, b+ω^ζ ≤ ω^ξ + ω^η :=
  fun _ hb => intervalo hb ((opow_le_opow_iff_right one_lt_omega0).mpr h)

theorem por_primero (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<ξ) (hn : ξ < ω^ξ) : Spectrum (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato1 suficiente_x1 suficiente_y1 noTrianguloPrimero ?_
  intro f e
  refine ⟨Primero f ξ η ζ,?_,primer_encaje e x1 aptas1.1,primer_encaje e y1 aptas1.2⟩
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho_a le) (sistema_inicial f h hn 4) 2
  exact reunir_en_banda e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (ancho_b lt ξ) v 1

theorem por_segundo (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<η) (hn : η < ω^η) : Spectrum (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato2 suficiente_x2 suficiente_y2 noTrianguloSegundo ?_
  intro f e
  refine ⟨Segundo f ξ η ζ,?_,segundo_encaje e x2 aptas2.1,segundo_encaje e y2 aptas2.2⟩
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<3) (bosque_codigos f (ω^ξ))
  have v := sistema_superior e.medio (opow_pos _ omega0_pos) h hn (ancho_a le) u 3
  exact reunir_en_banda e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (ancho_b lt ξ) v 2

theorem por_tercero (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<ζ) (hn : ζ < ω^ζ) : Spectrum (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato3 suficiente_x3 suficiente_y3 noTrianguloTercero ?_
  intro f e
  refine ⟨Tercero f ξ η ζ,?_,tercer_encaje e x3 aptas3.1,tercer_encaje e y3 aptas3.2⟩
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<16) (bosque_codigos f (ω^ξ))
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho_a le) u 15
  exact sistema_superior e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    h hn (ancho_b lt ξ) v 5

def Ordinario (i : O.{w}) : Prop := i ≠ 0 ∧ ω^i ≠ i

private theorem ordinario_lt (h : Ordinario d) : 0 < d ∧ d < ω^d :=
  ⟨lt_of_le_of_ne zero_le h.1.symm,lt_of_le_of_ne (right_le_opow _ one_lt_omega0) h.2.symm⟩

theorem spectrum_three (ξ η ζ : Ordinal.{w}) (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : Numerable (ω^ξ + ω^η + ω^ζ))
    (h : Ordinario ξ ∨ Ordinario η ∨ Ordinario ζ) :
    Spectrum (ω^(ω^ξ + ω^η + ω^ζ)) := by
  rcases h with h | h | h
  · exact por_primero num le lt (ordinario_lt h).1 (ordinario_lt h).2
  · exact por_segundo num le lt (ordinario_lt h).1 (ordinario_lt h).2
  · exact por_tercero num le lt (ordinario_lt h).1 (ordinario_lt h).2

theorem negativo_tres (ξ η ζ : Ordinal.{w}) (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : Numerable (ω^ξ + ω^η + ω^ζ))
    (h : Ordinario ξ ∨ Ordinario η ∨ Ordinario ζ) :
    Falla (ω^(ω^(ω^ξ + ω^η + ω^ζ))) := by
  exact (spectrum_three ξ η ζ le lt num h).falla

end Particion592.Rangos
#print axioms Particion592.Rangos.spectrum_three
#print axioms Particion592.Rangos.negativo_tres
