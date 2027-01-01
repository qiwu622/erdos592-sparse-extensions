import CostProfiles
import SourceHeadBridge
import SourceEssential

/-! 把参数化的覆盖接回分段语义。允许正向或反向匹配。 -/
namespace Audit592.Cost
open SourceLanguage SourceLanguage.Residual.Lift
open Particion592 Particion592.Nucleo Particion592.Verificador

def HeadD (D z : Nat) (p : Pattern) : Prop :=
  ∀ us, Domains false true (some 1) (some z) p us → Cubre D (us.intersperse [3]).flatten

theorem coveredD {D z : Nat} {p : Pattern} {v : Packed} {A : Mundo} {R : Cabecera}
    {qs : List Nat} {ds : List Graph} (law : Checked v.win z p qs ds = true)
    (hv : Fidedigna v.view A) (hq : (List.range R.cantidad).map (campo R.bases) = qs)
    (ha : ResD D A R) : HeadD D z p := by
  intro us h
  have hs := (Checked.exact (Packed.faithful hv) law).mp h
  rw [← hq] at hs
  have n := hs.length
  simp only [List.length_map,List.length_range] at n
  have a : Nucleo.Admite A R (atWord us) := by
    intro j hj
    obtain ⟨al,k⟩ := hs.lookup (i := j) (q := campo R.bases j) (by simp [hj])
    exact ⟨al,by rw [← run_eq]; exact k⟩
  have k := ha _ a
  rwa [Nucleo.concatenar,n,atWord_range,joint] at k

theorem enlarge {D E : Nat} {w : List Nat} (h : D ≤ E) (a : Cubre D w) : Cubre E w := by
  obtain ⟨p,v,l,u⟩ := a
  exact ⟨p,v,by omega,u⟩

theorem head_product {D z : Nat} {p : Pattern} {w : List Nat}
    (h : HeadD D z p) (a : Product [p] 1 z w) : Cubre D w := by
  obtain ⟨q,m,us,rfl,hd⟩ := a
  obtain rfl := List.mem_singleton.mp m
  exact h us hd

theorem head_reads {D z : Nat} {p : Pattern} {w : List Nat}
    (h : HeadD D z p) (a : Reads z p w) : Cubre D w := by
  rcases a with a | a
  · exact head_product h a
  · exact (head_product h a).girar

#print axioms coveredD
#print axioms head_reads
end Audit592.Cost
