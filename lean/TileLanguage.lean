import TilePlay
import SourceHeadBridge
import SourceHeadData

/-! 每个头是一个有限三带覆盖。假集在列的笛卡尔积上定义，
其输入可独立选取；只要求三个输入都使同一子句为假。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage Coord Coord.Corner Coord.Threshold

abbrev Factors := List (List Nat)
def glue (us : Factors) := (us.intersperse [3]).flatten
def scope (z : Nat) (p : Pattern) (us : Factors) :=
  Domains false true (some 1) (some z) p us
def Cell (z : Nat) (p : Pattern) (f : Factors → Verdad) (c : Nat) (us : Factors) :=
  scope z p us ∧ WordOK (glue us) ∧ ¬disyuncion (f us) c

def Complete (z : Nat) (p : Pattern) : Prop :=
  ∃ (masks : List Nat) (f : Factors → Verdad),
    (∀ us, scope z p us → WordOK (glue us) → ∃ c ∈ masks, Cell z p f c us) ∧
    ∀ c ∈ masks, ∀ us vs ws, Cell z p f c us → Cell z p f c vs → Cell z p f c ws →
      JointPlay (glue us) (glue vs) (glue ws) 15

variable {A : Mundo} {R : Cabecera} {B : Banco} {z : Nat} {p : Pattern}
  {v : Packed} {qs : List Nat} {ds : List Graph}

theorem embed (law : Checked v.win z p qs ds = true)
    (hv : Fidedigna v.view A) (hq : (List.range R.cantidad).map (campo R.bases) = qs)
    {us : Factors} (h : scope z p us) :
    Admite A R (atWord us) ∧ concatenar R (atWord us) = glue us := by
  have hs := (Checked.exact (Packed.faithful hv) law).mp h
  rw [← hq] at hs
  have n := hs.length
  simp only [List.length_map,List.length_range] at n
  constructor
  · intro j hj
    obtain ⟨al,k⟩ := hs.lookup (i:=j) (q:=campo R.bases j) (by simp [hj])
    exact ⟨al,by rw [← run_eq]; exact k⟩
  rw [concatenar,n,atWord_range,joint]
  rfl

theorem complete (law : Checked v.win z p qs ds = true)
    (hv : Fidedigna v.view A) (hq : (List.range R.cantidad).map (campo R.bases) = qs)
    (chart : Chart A R B) : Complete z p := by
  classical
  let masks := (contenido B).filter (fun c => decide (Rectangle A R c))
  refine ⟨masks,fun us => valores A R (atWord us),?_,?_⟩
  · intro us s w
    obtain ⟨i,h⟩ := chart.2 _ (embed law hv hq s).1
    exact ⟨_,List.mem_filter.mpr ⟨miembro B i,decide_eq_true (chart.1 i)⟩,s,w,h⟩
  rintro c hc us vs ws ⟨a,x,j⟩ ⟨b,y,k⟩ ⟨d,w,l⟩
  have t : Rectangle A R c := of_decide_eq_true (List.mem_filter.mp hc).2
  obtain ⟨a',e⟩ := embed law hv hq a
  obtain ⟨b',g⟩ := embed law hv hq b
  obtain ⟨d',i⟩ := embed law hv hq d
  rw [← e] at x ⊢
  rw [← g] at y ⊢
  rw [← i] at w ⊢
  exact uniform t a' b' d' j k l x y w

theorem Complete.solo {w : List Nat} (h : Complete z p) (hw : WordOK w)
    (a : Product [p] 1 z w) : Solo w 15 := by
  obtain ⟨p',m,us,rfl,s⟩ := a
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨_,_,pick,play⟩ := h
  obtain ⟨c,hc,t⟩ := pick us s hw
  exact diagonal (play c hc us us us t t t) hw

end Audit592.Tile
#print axioms Audit592.Tile.complete
#print axioms Audit592.Tile.Complete.solo
