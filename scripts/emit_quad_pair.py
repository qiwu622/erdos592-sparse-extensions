"""复用四坐标的秩证明，分别指定两个反向交织，避免两次展开序数运算。"""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
q=(root/'lean/OrdinalQuad.lean').read_text()
s=q[:q.index('/-!')]+'''import OrdinalQuad

/-! 两个不相交的有限蓝后邻点坏染色。 -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos.Anclaje
universe u
variable {a d : O.{u}} {e : ℕ → O.{u}}

def Mirror (f g k r : O.{u} → ℕ) (x y : O.{u}) :=
  f x < f y ∧ f y + g y < f y + g y + k y + 1 ∧
  f y + g y + k y + 1 < f x + g x ∧ f x + g x < r y ∧
  r y < f x + g x + k x + 1 ∧ r y < r x

theorem mirror_hits {f g k r : O.{u} → ℕ} {S : Set O.{u}}
    (asc : Sube f S) (rich : RichFour f g k r S) :
    EdgeOn (· < ·) (Mirror f g k r) S := by
  obtain ⟨i,_,hi⟩ := rich 0
  obtain ⟨l,il,hl⟩ := rich i
  obtain ⟨m,_,hm⟩ := hl 0
  obtain ⟨u,_,hu⟩ := hm 0
  obtain ⟨j,_,hj⟩ := hi (l+m+u+1)
  obtain ⟨y,hy,fy,gy,ky,ry⟩ := hu (i+j)
  obtain ⟨t,_,ht⟩ := hj (r y)
  obtain ⟨x,hx,fx,gx,kx,rx⟩ := ht (r y)
  refine ⟨x,hx,y,hy,?_,?_⟩
  · by_contra! le
    rcases le.eq_or_lt with eq|lt
    · subst y
      omega
    have := asc y hy x hx lt
    omega
  unfold Mirror
  omega

def Apart (a : O.{u}) :=
  ∃ C D, BadAt a C ∧ BadAt a D ∧ FiniteForward (ω^a) C ∧ FiniteForward (ω^a) D ∧
    ∀ x y, C x y → D x y → False

'''
s+=q[q.index('theorem quad_layers'):q.index('    ForwardLayers a := by')].replace('quad_layers','pair_layers')
s+='''    Apart a := by
  let r := indice e
  obtain ⟨_,_,_,layers,fw⟩ := quad_layers enum f g k asc pos lt small step
  have rich (S) (sub : S ⊆ Iio (ω^a)) (high : Alta (· < ·) a S) :
      RichFour f g k r S := by
    intro n
    obtain ⟨i,hi,h⟩ := grande high (fun j big => small j (big.subir
      (fun _ hx => ⟨sub hx.1,hx.2⟩))) (fun _ hx _ hy => asc _ (sub hx) _ (sub hy))
      (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt lt) n
    exact ⟨i,hi,step S sub i h⟩
  have finite (C : O.{u} → O.{u} → Prop) (b : ∀ x y, C x y → r y < r x) :
      FiniteForward (ω^a) C := by
    intro x _
    apply ((Finset.range (r x)).finite_toSet.image e).subset
    rintro y ⟨_,hy,c⟩
    exact ⟨r y,Finset.mem_range.mpr (b _ _ c),igual enum hy⟩
  refine ⟨Quad f g k r,Mirror f g k r,⟨?_,?_⟩,⟨?_,?_⟩,
    finite _ (fun _ _ q => q.2.2.2),finite _ (fun _ _ q => q.2.2.2.2.2),?_⟩
  · rintro x y z _ _ _ ⟨_,_,h,_⟩ ⟨_,v,_⟩ ⟨u,_⟩
    exact (h.trans u).asymm v
  · exact fun _ sub big => quad_hits (fun _ hx _ hy => asc _ (sub hx) _ (sub hy)) (rich _ sub big)
  · rintro x y z _ _ _ ⟨_,_,p,_⟩ ⟨_,_,_,v,_⟩ ⟨_,_,_,_,q,_⟩
    exact (p.trans v).asymm q
  · exact fun _ sub big => mirror_hits (fun _ hx _ hy => asc _ (sub hx) _ (sub hy)) (rich _ sub big)
  rintro x y ⟨p,_⟩ ⟨_,_,v,_⟩
  omega

'''.replace('  obtain ⟨_,_,_,layers,fw⟩ := quad_layers enum f g k asc pos lt small step\n','')
s+=q[q.index('theorem quad_successor'):q.index('end Particion')].replace('quad_successor','pair_successor').replace('ForwardLayers','Apart').replace('apply quad_layers','apply pair_layers')
s+='''end Particion592.Rangos.Anclaje
#print axioms Particion592.Rangos.Anclaje.mirror_hits
#print axioms Particion592.Rangos.Anclaje.pair_layers
#print axioms Particion592.Rangos.Anclaje.pair_successor
'''
s=s.replace('import OrdinalFree\n\n','').replace('import OrdinalQuad','import OrdinalQuad')
s=s.replace('(pos : 0 < d) ', '').replace('k asc (add_pos_of_right zero_lt_one a) (lt_add_of_pos_right _ zero_lt_one)', 'k asc (d:=a+1) (lt_add_of_pos_right _ zero_lt_one)')
(root/'lean/QuadPair.lean').write_text(s)
