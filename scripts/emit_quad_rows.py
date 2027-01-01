"""按首次分歧深度生成严格排序，末位在右的情形一并处理。"""
from quad_prefix import prefix_cases
from canonical_cube import root
rev={p:t for p,t in prefix_cases() if p.endswith('x')}
order=[p for p in rev if rev[p]]+[p for p in rev if not rev[p]]
s='''import QuadClean

noncomputable section
namespace Particion592.Modelos.Four
variable {V : Type*} {G : V → V → Prop}

def A (i : ℕ) := 4*i+8
def B (i j : ℕ) := 4*Nat.pair i j+9
def C (i j k : ℕ) := 4*Nat.pair (Nat.pair i j) k+10
def D (i j k l : ℕ) := 4*Nat.pair (Nat.pair (Nat.pair i j) k) l+11
def Lex4 (i j k l m n o p : ℕ) :=
  i<m ∨ i=m ∧ (j<n ∨ j=n ∧ (k<o ∨ k=o ∧ l<p))

theorem path (i j k l : ℕ) : A i < B i j ∧ B i j < C i j k ∧ C i j k < D i j k l ∧ 8 ≤ D i j k l := by
  have := Nat.left_le_pair i j
  have := Nat.left_le_pair (Nat.pair i j) k
  have := Nat.left_le_pair (Nat.pair (Nat.pair i j) k) l
  unfold A B C D
  omega

theorem path_order {s : ℕ → ℕ} (h : StrictMono s) {i j k l m n o p : ℕ}
    (u : Lex4 i j k l m n o p) :
    Lex4 (s (A i)) (s (B i j)) (s (C i j k)) (s (D i j k l))
      (s (A m)) (s (B m n)) (s (C m n o)) (s (D m n o p)) := by
  rcases u with t|⟨rfl,t|⟨rfl,t|⟨rfl,t⟩⟩⟩
  · exact .inl (h (by unfold A; omega))
  · have := Nat.pair_lt_pair_right i t
    exact .inr ⟨rfl,.inl (h (by unfold B; omega))⟩
  · have := Nat.pair_lt_pair_right (Nat.pair i j) t
    exact .inr ⟨rfl,.inr ⟨rfl,.inl (h (by unfold C; omega))⟩⟩
  have := Nat.pair_lt_pair_right (Nat.pair (Nat.pair i j) k) t
  exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,h (by unfold D; omega)⟩⟩⟩

set_option maxHeartbeats 5000000 in
theorem rows (v : Map4 V) (tri : Tri G) (cap : Cap v G)
    (h : ¬ grande (Txxyxyyyx v G)) (k : ¬ grande (Txyyyxyxx v G)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ i j k l m n o p, Lex4 i j k l m n o p →
      ¬ G (v (s (A i)) (s (B i j)) (s (C i j k)) (s (D i j k l)))
        (v (s (A m)) (s (B m n)) (s (C m n o)) (s (D m n o p))) := by
  obtain ⟨s,u,r,q⟩ := clear v tri cap h k
  refine ⟨s,u,?_⟩
  intro i j k l m n o p t
  obtain ⟨ab,bc,cd,_⟩ := path i j k l
  obtain ⟨ef,fg,gh,lo⟩ := path m n o p
  rcases lt_trichotomy (D i j k l) (D m n o p) with dh|eq|hd
  · let z := D m n o p - 1
    have small (x) (hx : x < D m n o p) : s x < s z + 1 := Nat.lt_succ_of_le
      (u.monotone (show x ≤ z by unfold z; omega))
    exact q z _ (by unfold z; omega) (by unfold z; omega)
      ⟨_,small _ (ab.trans (bc.trans (cd.trans dh)))⟩ ⟨_,small _ (bc.trans (cd.trans dh))⟩
      ⟨_,small _ (cd.trans dh)⟩ ⟨_,small _ dh⟩
      ⟨_,small _ (ef.trans (fg.trans gh))⟩ ⟨_,small _ (fg.trans gh)⟩ ⟨_,small _ gh⟩
  · unfold D at eq
    obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp
      (show Nat.pair (Nat.pair (Nat.pair i j) k) l = Nat.pair (Nat.pair (Nat.pair m n) o) p by omega)
    obtain ⟨c,d⟩ := Nat.pair_eq_pair.mp a
    obtain ⟨e,f⟩ := Nat.pair_eq_pair.mp c
    unfold Lex4 at t
    omega
  rcases t with t|⟨rfl,t|⟨rfl,t|⟨rfl,t⟩⟩⟩
'''
def pair(v):
    return v if len(v)==1 else '(Nat.pair '+pair(v[:-1])+' '+v[-1]+')'
def emit(x,y,seq,indent):
    global s
    if x and y:
        a,b=x[0],y[0]
        s+=indent+f'rcases lt_or_gt_of_ne n{a+b} with l{a+b}|l{b+a}\n'
        for xx,yy,t in [(x[1:],y,a),(x,y[1:],b)]:
            s+=indent+'·\n'
            emit(xx,yy,seq+t,indent+'  ')
        return
    seq+=x+y+'d'
    p=''.join('x' if a in 'abcd' else 'y' for a in seq[k:])
    i=order.index(p)
    terms=[args[a] for a in seq]+['(D i j k l+'+str(z+1)+')' for z in range(k)]
    s+=indent+'exact (r '+' '.join(terms)+' (by omega)'*7+')'+'.2'*i+('.1' if i<19 else '')+'\n'
for k in range(3):
    L='ijkl';R=L[:k]+'mnop'[k:]
    args={c:'('+'ABCD'[i]+' '+' '.join(w[:i+1])+')' for letters,w in [('abcd',L),('efgh',R)] for i,c in enumerate(letters)}
    s+='  ·\n'
    if k:s+=f'    have := Nat.pair_lt_pair_right {pair(L[:k])} t\n'
    s+=f"    have start : {args['abcd'[k]]} < {args['efgh'[k]]} := by unfold {'ABCD'[k]}; omega\n"
    for a in 'bc'[k:]:
        for b in 'efgh'[k:]:
            i='abcd'.index(a);j='efgh'.index(b)
            s+=f'    have n{a+b} : {args[a]} ≠ {args[b]} := by\n'
            if i!=j:s+=f"      unfold {'ABCD'[i]} {'ABCD'[j]}\n      omega\n"
            else:
                s+='      intro eq\n      unfold '+'ABCD'[i]+' at eq\n'
                z=f'(show {pair(L[:i+1])} = {pair(R[:i+1])} by omega)'
                for _ in range(i-max(1,k)):z='(Nat.pair_eq_pair.mp '+z+').1'
                s+='      exact t.ne (Nat.pair_eq_pair.mp '+z+').'+('2' if k else '1')+'\n'
    emit('bc'[k:],'efgh'[k:],'abc'[:k+1],'    ')
s+='''  have := Nat.pair_lt_pair_right (Nat.pair (Nat.pair i j) k) t
  unfold D at hd
  omega

end Particion592.Modelos.Four
#print axioms Particion592.Modelos.Four.rows
'''
(root/'lean/QuadRows.lean').write_text(s)
