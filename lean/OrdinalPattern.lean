import OrdinalObstruction
import OrdinalMargin
import ParCompleto
import Triangulos

/-! 从无界多个首位纤维直接准备交织。准备步骤改写自固定稿本 Tramos.preparar，
交织引理 se_entrelazan 沿用 Negativo 的证明。 -/
noncomputable section
open Set Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
variable {f : Descenso.{w}} {d : O.{w}} {S : Set Palabra}
variable {p : Patron} {m : ℕ} {X Y : Meta} {g : Pintor}
variable {esc : Escala.{w}} {q : Prueba}

theorem ready_unbounded (ask : Pide f esc d q X) (pos : 0<X.n)
    (sub : S ⊆ cod f d) (many : ∀ N : ℕ, ∃ j > N, q (Fibra cabecera S j)) :
    Listo (nivelesCodigo f esc d) X S := by
  intro N
  obtain ⟨j,hj,hq⟩ := many N
  have inc : Fibra cabecera S j ⊆ cod f d := fun _ u => sub u.1
  let R : Senalado := fun x t => x ∈ Fibra cabecera S j ∧
    t.length=X.n ∧ Bien x.length t ∧ Ajuste (nivelesCodigo f esc d) X x t
  have elec : Guion X.n R :=
    Guion.valido (ask _ inc hq) (fun _ _ len bien v => ⟨v.1,len,bien,v.2⟩)
  obtain ⟨p,lp⟩ := elec.organizar
  have no_nil : p≠[] := by
    rintro rfl
    obtain ⟨k,hk⟩ : ∃ k, X.n=k+1 := ⟨X.n-1,by omega⟩
    rw [hk] at lp
    obtain ⟨a,ha,_,v⟩ := lp j
    obtain ⟨_,_,_,r,l⟩ := v.existe
    have w := r.1.2
    rw [← l.palabra] at w
    exact ha.ne (show a=j from w).symm
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil no_nil
  obtain ⟨_,_,_,u,v⟩ := lp.existe
  have w := u.1.2
  rw [← v.palabra] at w
  refine ⟨a,hj.trans_eq (show a=j from w).symm,t,lp.cambiar ?_⟩
  rintro l ⟨y,i,h,o⟩
  unfold Seleccion
  rw [←o.palabra] at h o
  exact ⟨h.1.1,i,h.2.1,h.2.2.1,h.2.2.2,o⟩

theorem se_entrelazan (form : Formato p m) (iz : Suficiente p m 0 X)
    (der : Suficiente p m 1 Y) (s : ∀ x ∈ S, Regular (p.banda 0) g x)
    (l : Listo g X S) (r : Listo g Y S) :
    ∃ a ∈ S, ∃ b ∈ S, lexN a b ∧ Azul p (vertice (p.banda 0) g a) (vertice (p.banda 0) g b) := by
  have k := form.1
  have x := iz.1
  have y := der.1
  obtain ⟨a,b,t,ha,hb,tr,sp⟩ := entrelazado l r (by omega)
  have ia : ∀ u ∈ a, u≠[] := fun u hu => sp.no_vacio u (tr.pertenencia.mpr (.inl hu))
  have ib : ∀ u ∈ b, u≠[] := fun u hu => sp.no_vacio u (tr.pertenencia.mpr (.inr hu))
  obtain ⟨v,hv⟩ := informar ha (s _ ha.1) iz (by omega) ia
  obtain ⟨w,hw⟩ := informar hb (s _ hb.1) der (by omega) ib
  have tb := hw.tramos
  have bne : b ≠ [] := by intro e;rw [e,List.length_nil] at tb;omega
  have ord := tr.interno (s _ ha.1).1 (s _ hb.1).1
  exact ⟨_,ha.1,_,hb.1,tr.primero sp bne,juntar_filas hv hw form tr sp ord⟩

def Paint (p : Patron) (g : Pintor) (x y : Palabra) :=
  Azul p (vertice (p.banda 0) g x) (vertice (p.banda 0) g y)

theorem head_red {x y : Palabra} (hx : x ∈ cod f d) (hy : y ∈ cod f d)
    (same : cabecera x = cabecera y) : ¬ Paint p g x y := by
  rintro ⟨e⟩
  obtain ⟨a,u,rfl⟩ := List.exists_cons_of_ne_nil (no_vacia hx)
  obtain ⟨b,v,rfl⟩ := List.exists_cons_of_ne_nil (no_vacia hy)
  change a = b at same
  subst b
  exact e.distintos a List.mem_cons_self List.mem_cons_self

theorem trigger (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (hesc : esc.grado d < p.banda 0) (px : Pide f esc d q X) (py : Pide f esc d q Y)
    (sub : S ⊆ Fisicos f d 0) (many : ∀ N : ℕ, ∃ j > N, q (Fibra cabecera S j)) :
    EdgeOn lexN (Paint p (nivelesCodigo f esc d)) S := by
  have km := form.1
  have x := iz.1
  have y := der.1
  have inc : S ⊆ cod f d := fun _ h => (sub h).1
  exact se_entrelazan form iz der (g:=nivelesCodigo f esc d) (S:=S)
    (fun x hs => ⟨(sub hs).2.1,_,hesc,
      (valores_correctos f esc _ x (sub hs).1 0 (libre (p.banda 0))).aumentar le_rfl le_rfl (by simp)⟩)
    (ready_unbounded px (by omega) inc many) (ready_unbounded py (by omega) inc many)

theorem pattern_tail (form : Formato p m) (iz : Suficiente p m 0 X) (der : Suficiente p m 1 Y)
    (pos : 0 < d) (hesc : esc.grado d < p.banda 0)
    (loss : Perdida lexN d (cod f d) q) (px : Pide f esc d q X) (py : Pide f esc d q Y) :
    ∃ b : O.{w}, 0 < b ∧ b+1 < ω^d ∧ ∀ T ⊆ Fisicos f d 0,
      ¬ EdgeOn lexN (Paint p (nivelesCodigo f esc d)) T →
      ∃ N, ¬ Alta lexN (b+1) (above cabecera T N) := by
  obtain ⟨b,hb,lt,good⟩ := loss.threshold
  refine ⟨b,hb,isPrincipal_add_omega0_opow _ lt (Independent592.Margin.unit_lt pos),?_⟩
  intro T sub red
  refine tail_bound (fun _ hx _ hy => por_cabecera hx.1 hy.1) sub ?_ red
  intro many
  apply trigger form iz der hesc px py sub
  intro N
  obtain ⟨j,hj,high⟩ := many N
  exact ⟨j,hj,good _ (fun _ h => (sub h.1).1) high⟩

end Particion592.Rangos
#print axioms Particion592.Rangos.ready_unbounded
#print axioms Particion592.Rangos.head_red
#print axioms Particion592.Rangos.pattern_tail
