import SourceColumns
import CargarProdK
import VentanaK

/-! 因子的独立来源表与固定上游的局部产品证明之间的接口。 -/
namespace Audit592.SourceLanguage
open Particion592 Particion592.Nucleo Particion592.Verificador

def Packed.view (p : Packed) : Ventana := ⟨p.m,⟨p.a,p.b,p.c⟩⟩

theorem Packed.faithful {p : Packed} {A : Mundo} (h : Fidedigna p.view A) :
    Faithful p.win A.salto := h

theorem run_eq (A : Mundo) (q : Nat) (w : List Nat) : runDFA A.salto q w = A.acepta q w := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => exact ih _

theorem joint (us : List (List Nat)) : junta us = (us.intersperse [3]).flatten := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    cases us with
    | nil => simp [junta]
    | cons v us => rw [junta, ih, List.intersperse_cons_cons]; rfl

def HeadCover (z : Nat) (p : Pattern) : Prop :=
  ∀ us, Domains false true (some 1) (some z) p us → Cubre 15 (us.intersperse [3]).flatten

theorem covered {p : Pattern} {z : Nat} {v : Packed} {A : Mundo} {R : Cabecera}
    {qs : List Nat} {ds : List Graph} (law : Checked v.win z p qs ds = true)
    (hv : Fidedigna v.view A) (hq : (List.range R.cantidad).map (campo R.bases) = qs)
    (ha : Resuelto A R) : HeadCover z p := by
  intro us h
  have hs := (Checked.exact (Packed.faithful hv) law).mp h
  rw [← hq] at hs
  have n := hs.length
  simp only [List.length_map,List.length_range] at n
  have a : Particion592.Nucleo.Admite A R (atWord us) := by
    intro j hj
    obtain ⟨al,k⟩ := hs.lookup (i := j) (q := campo R.bases j) (by simp [hj])
    exact ⟨al,by rw [← run_eq]; exact k⟩
  have k := ha _ a
  rwa [Particion592.Nucleo.concatenar,n,atWord_range,joint] at k

theorem cover_product {ps : List Pattern} {z : Nat} {w : List Nat}
    (h : ∀ p ∈ ps, HeadCover z p) (a : Product ps 1 z w) : Cubre 15 w := by
  obtain ⟨p,hp,us,rfl,hd⟩ := a
  exact h p hp us hd

#print axioms covered
end Audit592.SourceLanguage
