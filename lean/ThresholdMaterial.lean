import CoordTwoCuts
import CoordBridge
import Cobertura

/-! 三项正向的接口。核心假设只涉及两个二值词的共同角色表。
直接把合并的物理记录送到三对选择树，不预设轮廓证书或上游分类定理。 -/
noncomputable section
open Particion592 Particion592.Reflejo Particion592.Prefijos
open Particion592.Interaccion Particion592.Interaccion.Arboles
namespace Audit592.Coord.Threshold

def Covers (D : ℕ) : Prop := ∀ w, WordOK w → Together w D

theorem Covers.realize {D : ℕ} (c : Covers D) {w : List ℕ} (hw : WordOK w) :
    realizable w D :=
  ((realizable_iff w D).mpr ((together_iff hw D).mp (c _ hw))).2

theorem exact_doubles {s : Diario} {w : List ℕ}
    (x : vista 0 1 w s) (y : vista 0 2 w s) (z : vista 1 2 w s) (c : cambios s) :
    dobles (anotar s) = Reflejo.coste w s := by
  have a := arranque x y z
  have r := recuento c a
  rw [medir_vista (by decide) x,medir_vista (by decide) y,medir_vista (by decide) z,
    vivos,← a.1,← a.1,← a.1] at r
  simp only [Prefijos.inicial,Bool.toNat_true] at r
  have := vista_length x
  unfold Reflejo.coste
  omega

theorem played {D : ℕ} {a b : Forma3} (h : (guia3 a).length = (guia3 b).length+1)
    (real : realizable (trenza (guia3 a) (guia3 b)) D) :
    ∃ s, Material D (some a) (some b) s := by
  obtain ⟨s,c,r,v,k⟩ := real
  have x := v 0 1 (by decide)
  have y := v 0 2 (by decide)
  have z := v 1 2 (by decide)
  exact ⟨s,arranque x y z,c,r,(exact_doubles x y z c).trans_le k,
    de_tres_pares (trenza_de_vista x (by decide) h)
      (trenza_de_vista y (by decide) h) (trenza_de_vista z (by decide) h)⟩

theorem Covers.material {D : ℕ} (c : Covers D) (d : 3 ≤ D)
    (x y : Forma) (h : cantidad (hojas x) (hojas y)) : ∃ s, Material D x y s := by
  have zero : hojas none = 0 := rfl
  unfold cantidad at h
  cases x with
  | none =>
    cases y with
    | none => exact ⟨_,vacio d⟩
    | some b => rw [zero,← largo3] at h; omega
  | some a =>
    cases y with
    | none =>
      rw [zero,← largo3] at h
      exact ⟨_,una_marca d (List.length_eq_zero_iff.mp (by omega))⟩
    | some b =>
      rw [← largo3,← largo3] at h
      rcases h with e|e
      · exact exterior d (by omega)
      have more : (guia3 a).length = (guia3 b).length+1 := by omega
      exact played more (c.realize ⟨trenza_impar more,trenza_terna (cifras a) (cifras b)⟩)

theorem Covers.forms {D : ℕ} (c : Covers D) (d : 3 ≤ D) :
    CubreFormas (reloj D) (ancho (reloj D)) := suficiente (c.material d)

end Audit592.Coord.Threshold
#print axioms Audit592.Coord.Threshold.exact_doubles
#print axioms Audit592.Coord.Threshold.played
#print axioms Audit592.Coord.Threshold.Covers.forms
