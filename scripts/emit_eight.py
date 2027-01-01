"""八元抽取。在二十个左端末位最大的型上同步指定颜色。"""
from quad_prefix import prefix_cases,triangle
from canonical_cube import root
from itertools import combinations
s=(root/'lean/CubeSix.lean').read_text().split('variable {V')[0].replace('六元推广。见 scripts/emit_cube.py','八元推广。见 scripts/emit_eight.py').replace('Modelos.Cube','Modelos.Four')
s=s.replace('ℕ → Prop','ℕ → ℕ → ℕ → Prop').replace('a b c d e f','a b c d e f g h').replace('∀ᶠ f in semillas,','∀ᶠ f in semillas, ∀ᶠ g in semillas, ∀ᶠ h in semillas,').replace('exact he.and ve','''filter_upwards [he,ve] with f hf vf
  filter_upwards [hf,vf] with g hg vg
  exact hg.and vg''')
s=s.replace('t f)', 't f g h)').replace('t e f)','t e f g h)').replace('t d e f)','t d e f g h)').replace('t c d e f)','t c d e f g h)').replace('t b c d e f)','t b c d e f g h)')
s=s.replace('∀ m : Fin l.val, (P','∀ m : Fin l.val, (∀ᶠ g in semillas, ∀ᶠ h in semillas, P').replace('(s i) t)\ntheorem','''(s i) t g h) ∧
  ∀ n : Fin m.val, (∀ᶠ h in semillas, P (s (ant i (ant j (ant k (ant l (ant m n)))))) (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t h) ∧
  ∀ o : Fin n.val, P (s (ant i (ant j (ant k (ant l (ant m (ant n o))))))) (s (ant i (ant j (ant k (ant l (ant m n)))))) (s (ant i (ant j (ant k (ant l m))))) (s (ant i (ant j (ant k l)))) (s (ant i (ant j k))) (s (ant i j)) (s i) t

theorem''')
s=s.replace('exact ((((r.2 j).2.2 k).2 l).2 m).1','''refine ((((r.2 j).2.2 k).2 l).2 m).1.and ?_
  rw [eventually_all]
  intro n
  refine (((((r.2 j).2.2 k).2 l).2 m).2 n).1.and ?_
  rw [eventually_all]
  intro o
  exact ((((((r.2 j).2.2 k).2 l).2 m).2 n).2 o).1''')
s=s.replace('e<f → P (s a) (s b) (s c) (s d) (s e) (s f)','e<f → f<g → g<h → P (s a) (s b) (s c) (s d) (s e) (s f) (s g) (s h)').replace('fun _ _ _ _ _ f ab bc cd de ef =>','fun _ _ _ _ _ _ _ z ab bc cd de ef fg gz =>').replace('(q f).2 ⟨_,ef⟩).2.2','(((q z).2 ⟨_,gz⟩).2.2 ⟨_,fg⟩).2 ⟨_,ef⟩).2')
s+='''end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.extraer
'''
(root/'lean/QuadEight.lean').write_text(s)
rev={p:t for p,t in prefix_cases() if p.endswith('x')}
sp=[p for p,t in rev.items() if not t]
order=[p for p in rev if rev[p]]+sp
s='''import QuadEight

/-! 四元路径的二十个型，末位取自左端。 -/
noncomputable section
open Filter
namespace Particion592.Modelos.Four
variable {V : Type*} {G : V → V → Prop}

abbrev Map4 (V : Type*) := ℕ → ℕ → ℕ → ℕ → V

def Safe (v : Map4 V) (G : V → V → Prop) (n t : ℕ) :=
  ∀ a b c d e f g : Fin (n+1), ¬ G (v a b c d) (v e f g t)

def Cap (v : Map4 V) (G : V → V → Prop) :=
  ∀ a b c d e f g, ∀ᶠ t in semillas, ¬ G (v a b c d) (v e f g t)

theorem safe_large {v : Map4 V} (cap : Cap v G) :
    grande (fun _ _ _ _ _ _ n t => Safe v G n t) := by
  unfold grande
  filter_upwards with a
  filter_upwards with b
  filter_upwards with c
  filter_upwards with d
  filter_upwards with e
  filter_upwards with f
  filter_upwards with n
  unfold Safe
  simp only [eventually_all]
  exact fun _ _ _ _ _ _ _ => cap _ _ _ _ _ _ _

'''
def edge(p,wrap):
    k=4-len(p)//2
    def vertex(c):return '(v '+' '.join(wrap('abcdefgh'[i]) for i in list(range(k))+[k+j for j,x in enumerate(p) if x==c])+')'
    return 'G '+vertex('x')+' '+vertex('y')
for p in order:
    k=4-len(p)//2
    s+='def T'+p+' (v : Map4 V) (G : V → V → Prop) : Pred := fun '+' '.join(list('abcdefgh'[:8-k])+['_']*k)+' => '+edge(p,str)+'\n'
s+='''
def Tri (G : V → V → Prop) := ∀ x y z, G x y → G x z → G y z → False

'''
for p in order[:-2]:
    s+=f'''theorem no_{p} (v : Map4 V) (tri : Tri G) : ¬ grande (T{p} v G) := by
  intro h
  obtain ⟨s,_,w⟩ := extraer h
  exact tri _ _ _
'''
    for a,b in combinations(rev[p],2):
        seq=sorted(set(a+b));seq+=list(range(12,12+8-len(seq)))
        s+='    (w '+' '.join(map(str,seq))+' (by decide)'*7+')\n'
    s+=chr(10)
x,y=sp
s+=f'''theorem incompatible (v : Map4 V) (tri : Tri G) (h : grande (T{x} v G))
    (k : grande (T{y} v G)) : False := by
  obtain ⟨s,_,w⟩ := extraer (conj h k)
  exact tri _ _ _
'''
for j,(a,b) in enumerate(combinations(triangle([x,x,y]),2)):
    s+='    ((w '+' '.join(map(str,sorted(a+b)))+' (by decide)'*7+')'+('.1' if j<2 else '.2')+')\n'
s+='''
theorem negative {P : Pred} (k : ¬ grande P) : grande (fun a b c d e f g h => ¬ P a b c d e f g h) := by
  unfold grande at *
  simpa only [Ultrafilter.eventually_not] using k

def Clean (v : Map4 V) (G : V → V → Prop) (s : ℕ → ℕ) :=
  ∀ a b c d e f g h : ℕ, a<b → b<c → c<d → d<e → e<f → f<g → g<h →
'''
s+=' ∧\n'.join('    ¬ '+edge(p,lambda a:'(s '+a+')') for p in order)+'\n'
s+=f'''
set_option maxHeartbeats 1200000 in
theorem clear (v : Map4 V) (tri : Tri G) (cap : Cap v G)
    (h : ¬ grande (T{x} v G)) (k : ¬ grande (T{y} v G)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ Clean v G s ∧ ∀ n t, 6 ≤ n → n < t → Safe v G (s n) (s t) := by
  obtain ⟨s,u,w⟩ := extraer (conj (safe_large cap)
    '''+''.join('(conj (negative (no_'+p+' v tri))\n    ' for p in order[:-2])+'(conj (negative h) (negative k))'+')'*19+'''
  refine ⟨s,u,fun _ _ _ _ _ _ _ _ a b c d e f g => (w _ _ _ _ _ _ _ _ a b c d e f g).2,?_⟩
  intro n t hn nt
  exact (w 0 1 2 3 4 5 n t (by decide) (by decide) (by decide) (by decide) (by decide) hn nt).1

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.clear
#print axioms Particion592.Modelos.Four.incompatible
'''
(root/'lean/QuadClean.lean').write_text(s)
