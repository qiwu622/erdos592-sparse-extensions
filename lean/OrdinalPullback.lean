import OrdinalSpectrum

/-! 将模式的三个性质在同一个序数染色上实现。只需下界为零的一份物理副本。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {f : Descenso.{w}} {d : O.{w}} {p : Patron} {m : ℕ} {X Y : Meta}
variable {esc : Escala.{w}} {q : Prueba}

theorem pattern_spectrum
    (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (tri : ∀ {a b c : Vertice}, Azul p a b → Azul p a c → Azul p b c → False)
    (cp : Copia lexN (Fisicos f d 0) (H d))
    (pos : 0 < d) (hesc : esc.grado d < p.banda 0)
    (loss : Perdida lexN d (cod f d) q) (px : Pide f esc d q X) (py : Pide f esc d q Y) :
    Spectrum (ω^d) := by
  obtain ⟨w,mem,ord⟩ := cp
  let h := fun i => cabecera (w i)
  let g := nivelesCodigo f esc d
  let C := fun i j => Paint p g (w i) (w j)
  have lim : ∀ b < ω^d, b+1 < ω^d :=
    fun _ lt => isPrincipal_add_omega0_opow _ lt (Independent592.Margin.unit_lt pos)
  have mono : ∀ i j, i < j → j < H d → h i ≤ h j :=
    fun i j ij hj => por_cabecera (mem _ (ij.trans hj)).1 (mem _ hj).1 (ord i j ij hj)
  refine ⟨C,fun _ _ _ _ _ _ => tri,?_,?_⟩
  · intro l hl t ht
    exact red_interval lim (opow_pos _ omega0_pos) mono
      (fun _ _ ij hj => head_red (mem _ (ij.trans hj)).1 (mem _ hj).1) hl ht
  obtain ⟨b,hb,lt,good⟩ := loss.threshold
  refine ⟨b,hb,lim b lt,?_⟩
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
  obtain ⟨N,low⟩ := finite
  apply bounded_tail mono inc low
  let V := w '' Iio (H d)
  have full : Copia lexN V (H d) := ⟨w,fun i hi => ⟨i,hi,rfl⟩,ord⟩
  have into : V ⊆ cod f d := by
    rintro _ ⟨i,hi,rfl⟩
    exact (mem _ hi).1
  obtain ⟨_,⟨i,hi,rfl⟩,gt⟩ := (full.alta.above into (fibra_pequena f pos) N).hay
  exact ⟨i,hi,gt⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.red_interval
#print axioms Particion592.Rangos.bounded_tail
#print axioms Particion592.Rangos.pattern_spectrum
#print axioms Particion592.Rangos.Spectrum.falla
