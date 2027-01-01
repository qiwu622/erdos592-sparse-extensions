"""生成所有交织的齐次化证明、逐型消去和穷尽分支。"""
from canonical_cube import alltypes,root
from itertools import combinations
s="""import OrdinalCube

/-! 三元组字典序上无蓝三角形染色的规范化。 -/
noncomputable section
open Set Ordinal Particion592.Rangos
open scoped Ordinal
namespace Particion592.Modelos.Cube
universe u
variable {V : Type*} {G : V → V → Prop}

set_option maxHeartbeats 2000000 in
theorem normalize (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p : Prop,
      ∀ a b c d e f : ℕ, a<b → b<c → c<d → d<e → e<f →
"""
types={p:t for n in [3,2,1] for p,t in alltypes(n).items()}
special='xxyxyy'
assert [p for p,t in types.items() if not t]==[special]
order=[p for p in types if p!=special]+[special]
def edge(p,wrap):
    k=3-len(p)//2
    def vertex(c):
        return '(v '+' '.join(wrap('abcdef'[i]) for i in list(range(k))+[k+j for j,x in enumerate(p) if x==c])+')'
    return 'G '+vertex('x')+' '+vertex('y')
s+=' ∧\n'.join('        '+('¬ ' if p!=special else '(')+edge(p,lambda i:f'(s {i})')+(' ↔ p)' if p==special else '') for p in order)+' := by\n'
for p in order:
    k=3-len(p)//2
    s+='  let P'+p+' : Pred := fun '+' '.join(list('abcdef'[:6-k])+['_']*k)+' => '+edge(p,str)+'\n'
s+='  obtain ⟨s,h,r⟩ := extraer '+''.join('(conj (signo P'+p+') ' for p in order[:-1])+'(signo P'+special+')'+')'*13+'\n'
for i,p in enumerate(order[:-1]):
    k=3-len(p)//2
    s+=f'  have no{i} : ¬ grande P{p} := fun t => tri _ _ _\n'
    for x,y in combinations(types[p],2):
        seq=list(range(k))+[a+k for a in sorted(x+y)]+list(range(9,9+k))
        s+='    ((r '+' '.join(map(str,seq))+' (by decide)'*5+')'+'.2'*i+'.1.mpr t)\n'
s+='  refine ⟨s,h,grande P'+special+',?_⟩\n  intro a b c d e f ab bc cd de ef\n  have q := r a b c d e f ab bc cd de ef\n  exact ⟨'+',\n    '.join('fun t => no'+str(i)+' (q'+'.2'*i+'.1.mp t)' for i in range(13))+',q'+'.2'*13+'⟩\n'
s+="""
def Cross (i j k l m : ℕ) :=
  B i j < A l ∧ A l < D i j k ∧ D i j k < B l m

set_option maxHeartbeats 2000000 in
theorem normal_rows (v : ℕ → ℕ → ℕ → V)
    (tri : ∀ x y z, G x y → G x z → G y z → False) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ p : Prop, ∀ i j k l m n, Lex3 i j k l m n →
      (G (v (s (A i)) (s (B i j)) (s (D i j k))) (v (s (A l)) (s (B l m)) (s (D l m n))) ↔
        p ∧ Cross i j k l m) := by
  obtain ⟨s,h,p,r⟩ := normalize v tri
  refine ⟨s,h,p,?_⟩
  intro i j k l m n u
  obtain ⟨ab,bc,_⟩ := path i j k
  obtain ⟨de,ef,_⟩ := path l m n
  unfold Cross
  rcases u with il|⟨rfl,jm|⟨rfl,kn⟩⟩
  · have ad : A i < A l := by unfold A; omega
    have bd : B i j ≠ A l := by unfold A B; omega
    have cd : D i j k ≠ A l := by unfold A D; omega
    have bf : B i j ≠ D l m n := by unfold B D; omega
    have ce : D i j k ≠ B l m := by unfold B D; omega
    have be : B i j ≠ B l m := by
      intro eq
      unfold B at eq
      exact il.ne (Nat.pair_eq_pair.mp (show Nat.pair i j = Nat.pair l m by omega)).1
    have cf : D i j k ≠ D l m n := by
      intro eq
      unfold D at eq
      exact il.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp
        (show Nat.pair (Nat.pair i j) k = Nat.pair (Nat.pair l m) n by omega)).1).1
"""
def emit(x,y,seq,indent):
    global s
    if x and y:
        a,b=x[0],y[0]
        s+=indent+f'rcases lt_or_gt_of_ne {a+b} with h{a+b}|h{b+a}\n'
        for xx,yy,t in [(x[1:],y,a),(x,y[1:],b)]:
            s+=indent+'·\n'
            emit(xx,yy,seq+t,indent+'  ')
        return
    seq+=x+y
    k=6-len(seq)
    p=''.join('x' if a in 'abc' else 'y' for a in seq[k:])
    i=order.index(p)
    args={'a':'(A i)','b':'(B i j)','c':'(D i j k)','d':'(A l)','e':'(B l m)','f':'(D l m n)'}
    if k:args['e']='(B i m)';args['f']='(D i m n)'
    if k==2:args['f']='(D i j n)'
    terms=[args[a] for a in seq]+['('+args[seq[-1]]+'+'+str(z+1)+')' for z in range(k)]
    q='(r '+' '.join(terms)+' (by omega)'*5+')'+'.2'*i+('.1' if i<13 else '')
    if p==special:s+=indent+'exact '+q+'.trans (iff_and_self.mpr (fun _ => by omega))\n'
    else:s+=indent+'exact iff_of_false '+q+' (by omega)\n'
emit('bc','def','a','    ')
s+="""
  · have := Nat.pair_lt_pair_right i jm
    have be : B i j < B i m := by unfold B; omega
    have ce : D i j k ≠ B i m := by unfold B D; omega
    have cf : D i j k ≠ D i m n := by
      intro eq
      unfold D at eq
      exact jm.ne (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp
        (show Nat.pair (Nat.pair i j) k = Nat.pair (Nat.pair i m) n by omega)).1).2
"""
emit('c','ef','ab','    ')
s+="""
  have := Nat.pair_lt_pair_right (Nat.pair i j) kn
  have cf : D i j k < D i j n := by unfold D; omega
"""
emit('','','abcf','  ')
s+="""
end Particion592.Modelos.Cube
#print axioms Particion592.Modelos.Cube.normalize
#print axioms Particion592.Modelos.Cube.normal_rows
"""
(root/'lean/CubeCanonical.lean').write_text(s.replace('iff_and_self.mpr (fun _ => by omega)','⟨fun h => ⟨h,by omega⟩,fun h => h.1⟩'))
