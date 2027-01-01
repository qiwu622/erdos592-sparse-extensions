"""以固定稿 RamseyCuatro 的自由超滤抽取为模板，生成六元抽取及五种三角见证。"""
from pathlib import Path
from itertools import combinations
from cube_patterns import table
root=Path(__file__).resolve().parents[1]
src=(root/'sources/joa-RamseyCuatro.lean').read_text()
def part(a,b):
    return src[src.index(a):src.index(b)]
s="""import Espacios
import Mathlib.Data.Nat.Pairing

/-! 固定稿 RamseyCuatro 的六元推广。见 scripts/emit_cube.py。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Cube

"""
s+=part('abbrev Pred','def ant').replace('ℕ → Prop','ℕ → ℕ → ℕ → Prop').replace('a b c d','a b c d e f').replace('∀ᶠ d in semillas,','∀ᶠ d in semillas, ∀ᶠ e in semillas, ∀ᶠ f in semillas,').replace('exact hc.and vc','''filter_upwards [hc,vc] with d hd vd
  filter_upwards [hd,vd] with e he ve
  exact he.and ve''')
s+=part('def ant','def paso')
s+='''def paso (P : Pred) (n : ℕ) (s : Fin n → ℕ) (t : ℕ) :=
'''
def prev(w):
    if len(w)==1: return w
    return '(ant '+w[0]+' '+prev(w[1:])+')'
for i in range(6):
    q=''.join('∀ᶠ '+v+' in semillas, ' for v in 'bcdef'[i:])
    pre='∀ '+ 'ijklm'[i-1]+' : Fin '+ ('n' if i==1 else 'ijklm'[i-2]+'.val')+', ' if i else ''
    if i==1:pre+='s i < t ∧ '
    args=' '.join(['(s '+prev('ijklm'[:j])+')' for j in range(i,0,-1)]+['t']+list('bcdef'[i:]))
    s+='  '+pre+'('+q+'P '+args+')'+(' ∧' if i<5 else '')+'\n'
s+=part('theorem se_puede','  exact ((r.2 j).2.2 k).1')
s+='''  refine ((r.2 j).2.2 k).1.and ?_
  rw [eventually_all]
  intro l
  refine (((r.2 j).2.2 k).2 l).1.and ?_
  rw [eventually_all]
  intro m
  exact ((((r.2 j).2.2 k).2 l).2 m).1

'''
s+=part('theorem extraer','  exact ⟨s,fun _ b lt').replace('a b c d, a<b → b<c → c<d → P (s a) (s b) (s c) (s d)','a b c d e f, a<b → b<c → c<d → d<e → e<f → P (s a) (s b) (s c) (s d) (s e) (s f)')
s+='''  exact ⟨s,fun _ b lt => ((q b).2 ⟨_,lt⟩).1,fun _ _ _ _ _ f ab bc cd de ef =>
    (((((q f).2 ⟨_,ef⟩).2.2 ⟨_,de⟩).2 ⟨_,cd⟩).2 ⟨_,bc⟩).2 ⟨_,ab⟩⟩

variable {V : Type*} {G : V → V → Prop}

def Safe (v : ℕ → ℕ → ℕ → V) (G : V → V → Prop) (n t : ℕ) :=
  ∀ a b c d e : Fin (n+1), ¬ G (v a b c) (v d e t)

theorem safe_large (v : ℕ → ℕ → ℕ → V)
    (cap : ∀ a b c d e, ∀ᶠ t in semillas, ¬ G (v a b c) (v d e t)) :
    grande (fun _ _ _ _ n t => Safe v G n t) := by
  unfold grande
  filter_upwards with a
  filter_upwards with b
  filter_upwards with c
  filter_upwards with d
  filter_upwards with n
  unfold Safe
  simp only [eventually_all]
  exact fun _ _ _ _ _ => cap _ _ _ _ _

theorem patterns (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False)
    (cap : ∀ a b c d e, ∀ᶠ t in semillas, ¬ G (v a b c) (v d e t)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      (∀ a b c d e f, a<b → b<c → c<d → d<e → e<f →
'''
ts=list(table(3).values())+[((0,1,6),(0,2,5),(0,3,4))]
def edge(t,sub):
    x,y,_=t
    w=sorted(set(x+y))
    def v(z):return '(v '+' '.join(sub('abcdef'[w.index(i)]) for i in z)+')'
    return 'G '+v(x)+' '+v(y)
s+=' ∧\n'.join('        ¬ '+edge(t,lambda x:'(s '+x+')') for t in ts)+''') ∧
      ∀ n t, 4 ≤ n → n < t → Safe v G (s n) (s t) := by
'''
for i,t in enumerate(ts):
    s+=f'  let P{i} : Pred := fun a b c d e '+('f' if i<4 else '_')+' => '+edge(t,str)+'\n'
s+='  obtain ⟨s,h,eq⟩ := extraer '+''.join(f'(conj (signo P{i}) ' for i in range(5))+'(safe_large v cap)))))'+')\n'
for i,t in enumerate(ts):
    s+=f'  have p{i} : ¬ grande P{i} := fun u => tri _ _ _\n'
    for x,y in combinations(t,2):
        w=sorted(set(x+y))
        if len(w)==5:w.append(7)
        s+='    ((eq '+' '.join(map(str,w))+' (by decide)'*5+')'+'.2'*i+'.1.mpr u)\n'
s+='''  refine ⟨s,h,?_,?_⟩
  · intro a b c d e f ab bc cd de ef
    obtain ⟨l,m,n,k,o,_⟩ := eq a b c d e f ab bc cd de ef
    exact ⟨fun u => p0 (l.mp u),fun u => p1 (m.mp u),fun u => p2 (n.mp u),
      fun u => p3 (k.mp u),fun u => p4 (o.mp u)⟩
  intro n t hn ht
  exact (eq 0 1 2 3 n t (by decide) (by decide) (by decide) hn ht).2.2.2.2.2

end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.patterns
'''
(root/'lean/CubeSix.lean').write_text(s)
