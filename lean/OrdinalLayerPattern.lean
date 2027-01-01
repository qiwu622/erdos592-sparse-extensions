import OrdinalForward
import Necesidad

/-! 将模式的三个性质在同一个序数染色上实现。只需下界为零的一份物理副本。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {f : Descenso.{w}} {d : O.{w}} {p : Patron} {m : ℕ} {X Y : Meta}
variable {esc : Escala.{w}} {q : Prueba}

theorem head_cap {x y : Palabra} {g : Pintor} (form : Formato p m)
    (hy : y ∈ Fisicos f d 0) (blue : Paint p g x y) : cabecera y ≤ x.sum := by
  obtain ⟨e⟩ := blue
  have hn := form.1
  have len := form.2.1
  have a : e.t 1 ∈ y := e.ultimo 1 (by omega)
  have b : e.t 2 ∈ x := e.ultimo 2 (by omega)
  have l : cabecera y ≤ e.t 1 := by
    have ord := hy.2.1
    obtain ⟨c,v,rfl⟩ := List.exists_cons_of_ne_nil (no_vacia hy.1)
    change c ≤ _
    rcases List.mem_cons.mp a with q|q
    · exact q.ge
    exact ((List.pairwise_cons.mp ord).1 _ q).le
  have bound (v : List ℕ) (k : ℕ) (hk : k ∈ v) : k ≤ v.sum := by
    induction v with
    | nil => simp at hk
    | cons z u ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hk with rfl|hu
      · omega
      exact (ih hu).trans (Nat.le_add_left _ _)
  exact l.trans ((e.crece 1).le.trans (bound x _ b))

def ForwardLayers (a : O.{w}) :=
  ∃ b C h, Layers a b C h ∧ FiniteForward (ω^a) C

theorem ForwardLayers.forget {a : O.{w}} (q : ForwardLayers a) : Layered a := by
  obtain ⟨b,C,h,s,_⟩ := q
  exact ⟨b,C,h,s⟩

theorem pattern_layers
    (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (tri : ∀ {a b c : Vertice}, Azul p a b → Azul p a c → Azul p b c → False)
    (cp : Copia lexN (Fisicos f d 0) (H d))
    (pos : 0 < d) (hesc : esc.grado d < p.banda 0)
    (loss : Perdida lexN d (cod f d) q) (px : Pide f esc d q X) (py : Pide f esc d q Y) :
    ForwardLayers (ω^d) := by
  obtain ⟨w,mem,ord⟩ := cp
  let h := fun i => cabecera (w i)
  let g := nivelesCodigo f esc d
  let C := fun i j => Paint p g (w i) (w j)
  have mono : ∀ i j, i < j → j < H d → h i ≤ h j :=
    fun i j ij hj => por_cabecera (mem _ (ij.trans hj)).1 (mem _ hj).1 (ord i j ij hj)
  obtain ⟨b,hb,lt,good⟩ := loss.threshold
  refine ⟨b,C,h,⟨hb,lt,fun _ _ _ _ _ _ => tri,mono,?_,
    fun _ _ ij hj => head_red (mem _ (ij.trans hj)).1 (mem _ hj).1,
    fun i _ => ⟨(w i).sum,fun j _ hj => head_cap form (mem j hj)⟩,?_⟩,pattern_forward form mem ord⟩
  · intro N
    let V := w '' Iio (H d)
    have full : Copia lexN V (H d) := ⟨w,fun i hi => ⟨i,hi,rfl⟩,ord⟩
    have into : V ⊆ cod f d := by
      rintro _ ⟨i,hi,rfl⟩
      exact (mem _ hi).1
    obtain ⟨_,⟨i,hi,rfl⟩,gt⟩ := (full.alta.above into (fibra_pequena f pos) N).hay
    exact ⟨i,hi,gt⟩
  intro U inc red
  have sub : w '' U ⊆ Fisicos f d 0 := by
    rintro _ ⟨i,hi,rfl⟩
    exact mem i (inc hi)
  have finite : ∃ N, ∀ j > N, ¬ Alta (· < ·) b (Fibra h U j) := by
    by_contra! many
    have rich : ∀ N : ℕ, ∃ j > N, q (Fibra cabecera (w '' U) j) := by
      intro N
      obtain ⟨j,hj,high⟩ := many N
      refine ⟨j,hj,good _ (fun _ hx => (sub hx.1).1) ?_⟩
      apply (high.imagen (s:=lexN) w (fun i _ k hk ik => ord i k ik (inc hk.1))).subir
      rintro _ ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi.1,rfl⟩,hi.2⟩
    obtain ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,lex,edge⟩ := trigger form iz der hesc px py sub rich
    apply red
    refine ⟨i,hi,j,hj,?_,edge⟩
    rcases lt_trichotomy i j with l | e | l
    · exact l
    · subst j
      exact (lex_asim lex lex).elim
    exact (lex_asim lex (ord _ _ l (inc hi))).elim
  exact finite

/- 下列实例与分支沿用 OrdinalNegative 和 OrdinalFour 的稿本构造，只改变结论和拉回接口。 -/
namespace LayerProof
variable {ξ η ζ : O.{w}}
theorem de_patron (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (prohibido : ∀ {a b c : Vertice}, Azul p a b → Azul p a c → Azul p b c → False)
    (pat : ∀ f, TresBandas f ξ η ζ → ∃ q : Prueba,
      Perdida lexN (Exponente ξ η ζ) (cod f (Exponente ξ η ζ)) q ∧
      Pide f (tres ξ η) (Exponente ξ η ζ) q X ∧ Pide f (tres ξ η) (Exponente ξ η ζ) q Y) :
    ForwardLayers (ω^(Exponente ξ η ζ)) := by
  obtain ⟨f,bandas,_,c⟩ := representacion num le lt
  obtain ⟨q,perdida,px,py⟩ := pat f bandas
  have b : (tres ξ η).grado (Exponente ξ η ζ) ≤ 3 := by
    simp only [tres,escalaTres];split <;> first | decide | (split <;> decide)
  exact pattern_layers form iz der prohibido (c 0) (add_pos_of_right (opow_pos _ omega0_pos) _)
    (b.trans_lt (lt_of_lt_of_le (by decide : 3<4) form.2.2.1)) perdida px py

private theorem ancho_a (h : η ≤ ξ) : ∀ b < ω^ξ, b+ω^η ≤ ω^ξ := by
  intro b hb
  simpa using intervalo (θ:=0) (by simpa using hb : b < 0+ω^ξ)
    ((opow_le_opow_iff_right one_lt_omega0).mpr h)

private theorem ancho_b (h : ζ ≤ η) (ξ : O.{w}) :
    ∀ b < ω^ξ + ω^η, b+ω^ζ ≤ ω^ξ + ω^η :=
  fun _ hb => intervalo hb ((opow_le_opow_iff_right one_lt_omega0).mpr h)

theorem por_primero (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<ξ) (hn : ξ < ω^ξ) : ForwardLayers (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato1 suficiente_x1 suficiente_y1 noTrianguloPrimero ?_
  intro f e
  refine ⟨Primero f ξ η ζ,?_,primer_encaje e x1 aptas1.1,primer_encaje e y1 aptas1.2⟩
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho_a le) (sistema_inicial f h hn 4) 2
  exact reunir_en_banda e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (ancho_b lt ξ) v 1

theorem por_segundo (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<η) (hn : η < ω^η) : ForwardLayers (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato2 suficiente_x2 suficiente_y2 noTrianguloSegundo ?_
  intro f e
  refine ⟨Segundo f ξ η ζ,?_,segundo_encaje e x2 aptas2.1,segundo_encaje e y2 aptas2.2⟩
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<3) (bosque_codigos f (ω^ξ))
  have v := sistema_superior e.medio (opow_pos _ omega0_pos) h hn (ancho_a le) u 3
  exact reunir_en_banda e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (ancho_b lt ξ) v 2

theorem por_tercero (num : Numerable (Exponente ξ η ζ)) (le : η ≤ ξ) (lt : ζ ≤ η)
    (h : 0<ζ) (hn : ζ < ω^ζ) : ForwardLayers (ω^(Exponente ξ η ζ)) := by
  refine de_patron num le lt formato3 suficiente_x3 suficiente_y3 noTrianguloTercero ?_
  intro f e
  refine ⟨Tercero f ξ η ζ,?_,tercer_encaje e x3 aptas3.1,tercer_encaje e y3 aptas3.2⟩
  have u := perdida_cortes (opow_pos ξ omega0_pos) (by decide : 0<16) (bosque_codigos f (ω^ξ))
  have v := reunir_en_banda e.medio (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (ancho_a le) u 15
  exact sistema_superior e.final (add_pos_of_right (opow_pos _ omega0_pos) _)
    h hn (ancho_b lt ξ) v 5

private theorem ordinario_lt (h : Ordinario d) : 0 < d ∧ d < ω^d :=
  ⟨lt_of_le_of_ne zero_le h.1.symm,lt_of_le_of_ne (right_le_opow _ one_lt_omega0) h.2.symm⟩

theorem layers_three (ξ η ζ : Ordinal.{w}) (le : η ≤ ξ) (lt : ζ ≤ η)
    (num : Numerable (ω^ξ + ω^η + ω^ζ))
    (h : Ordinario ξ ∨ Ordinario η ∨ Ordinario ζ) :
    ForwardLayers (ω^(ω^ξ + ω^η + ω^ζ)) := by
  rcases h with h | h | h
  · exact por_primero num le lt (ordinario_lt h).1 (ordinario_lt h).2
  · exact por_segundo num le lt (ordinario_lt h).1 (ordinario_lt h).2
  · exact por_tercero num le lt (ordinario_lt h).1 (ordinario_lt h).2

open Particion592.Rangos.Cuatro
namespace Four
variable {a b c d γ θ κ : O.{w}} {g : Saltos.{w}} {f : Descenso.{w}}

theorem layers_result (num : Numerable (a+b+c+d)) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (b2 : ∀ i < a, i+b≤a) (b3 : ∀ i < a+b, i+c≤a+b)
    (b4 : ∀ i < a+b+c, i+d≤a+b+c) : ForwardLayers (ω^(a+b+c+d)) := by
  obtain ⟨f,p,q,r,cof⟩ := existe num
  have u := perdida_cortes ha (by decide : 0<3) (bosque_codigos f a)
  have v := reunir_en_banda p ha hb b2 u 1
  have w := reunir_en_banda q (add_pos_of_right hb _) hc b3 v 2
  have j := reunir_en_banda r (add_pos_of_right hc _) hd b4 w 1
  have e : (cuatro a b c).grado (a+b+c+d) < cuarto.banda 0 := by
    rw [cuarta a b c d _ hd le_rfl]
    decide
  exact pattern_layers formato4 x4 y4 noTrianguloCuarto (copia_fisica cof le_rfl 0)
    (add_pos_of_right hd _) e j (encaje p q r Cuatro.izquierda (by decide))
      (encaje p q r Cuatro.derecha (by decide))

end Four

/-- Si la suma en el exponente superior tiene al menos cuatro términos,
basta conocer los cuatro últimos y una cota de numerabilidad. -/
theorem layers_four (τ ξ η ζ υ : Ordinal.{w}) (p : η ≤ ξ) (q : ζ ≤ η) (r : υ ≤ ζ)
    (num : Numerable (τ+ω^ξ+ω^η+ω^ζ+ω^υ)) :
    ForwardLayers (ω^(τ+ω^ξ+ω^η+ω^ζ+ω^υ)) := by
  exact Four.layers_result num (add_pos_of_right (opow_pos _ omega0_pos) _)
    (opow_pos _ omega0_pos) (opow_pos _ omega0_pos) (opow_pos _ omega0_pos)
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr p))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr q))
    (fun _ k => intervalo k ((opow_le_opow_iff_right one_lt_omega0).mpr r))

theorem layers_of_inadmissible {γ : O.{w}} (num : Numerable γ) (no : ¬Admisible γ) :
    ForwardLayers (ω^γ) := by
  cases forma γ with
  | vacia => exact (no (.inl rfl)).elim
  | uno ξ => exact (no (.inr (.inl ⟨ξ,rfl⟩))).elim
  | dos ξ η p => exact (no (.inr (.inr (.inl ⟨ξ,η,p,rfl⟩)))).elim
  | tres ξ η ζ p q =>
    apply layers_three ξ η ζ p q num
    by_contra e
    have ok (i : O.{w}) (n : ¬Ordinario i) : i=0 ∨ ω^i=i := by
      by_cases h : i=0
      · exact .inl h
      exact .inr (by_contra fun t => n ⟨h,t⟩)
    exact no (.inr (.inr (.inr ⟨ξ,η,ζ,p,q,rfl,
      ok ξ (fun t => e (.inl t)),ok η (fun t => e (.inr (.inl t))),
      ok ζ (fun t => e (.inr (.inr t)))⟩)))
  | cuatro τ ξ η ζ υ p q r => exact layers_four τ ξ η ζ υ p q r num

end LayerProof
end Particion592.Rangos
#print axioms Particion592.Rangos.head_cap
#print axioms Particion592.Rangos.pattern_layers
#print axioms Particion592.Rangos.LayerProof.layers_of_inadmissible
