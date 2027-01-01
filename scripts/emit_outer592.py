"""从终点逆扫，计算所有高度的最少付费。输出四个位平面的非零列和内核归约。"""
from itertools import product
from hashlib import sha256
from pathlib import Path
from collections import Counter
from check_outer592 import W
from coord_planes import cursor_transition, PAIRS
from emit_coord_planes import generate
assert __debug__

def plane_data(w,limit):
    tape=[4,4,*map(int,w),4,4]
    n=2*len(tape)+2
    assert n==72 and limit==11
    transitions=[tuple(tuple(cursor_transition(tape,p,a,h,k) for k in range(n)) for p in PAIRS)
                 for a,h in product(range(3),range(1,4))]
    levels=[{} for _ in range(3*len(tape)+1)]
    levels[0][1,1,1]=limit
    sparse=[]
    for lev,states in enumerate(levels):
        for (x,y,z),v in states.items():
            sparse.append((x+n*y+n*n*z,v))
            for X,Y,Z in transitions:
                a,b,c=X[x],Y[y],Z[z]
                if None in (a,b,c):continue
                end=a//2+b//2+c//2
                if end==lev:continue
                assert lev<end<=lev+2
                value=v+1+lev-end
                if value>levels[end].get((a,b,c),0):
                    levels[end][a,b,c]=value
    assert not levels[-1].get((n-1,)*3)
    packed=[]
    prev=0
    planes=[0]*4
    for i,g in sorted(sparse):
        assert i>prev and 1<=g<=11
        packed.append(str((i-prev)*16+g))
        prev=i
        for j in range(4):
            if g>>j&1:planes[j]|=1<<i
    print('非零列',len(sparse),'势分布',sorted(Counter(g for i,g in sparse).items()))
    print('四面小端摘要',sha256(b''.join(x.to_bytes(n**3//8,'little') for x in planes)).hexdigest())
    return ' '.join(packed)

def main():
    p=Path(__file__).resolve().parents[1]/'lean'
    data=plane_data(W,11)
    text='''import CoordSized
import Lean.Elab.Term

/-! 由 scripts/emit_outer592.py 生成。相邻非零列下标差乘以 16 加势值。
展开器只产生自然数，所有不等式仍由内核归约。 -/
namespace Audit592.Coord.Outer31
open Lean Elab Term
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
def word : List Nat := [WORD]

private def packed : String := "DATA"

elab "outerPlanes%" : term => do
  let mut cols : Array Nat := #[0,0,0,0]
  let mut i := 0
  for s in packed.splitOn " " do
    let some k := s.toNat? | throwError "错误的列编码"
    i := i+k/16
    unless i < 72^3 do throwError "下标越界"
    for j in [:4] do
      if k.testBit j then cols := cols.set! j (cols[j]! ||| (1 <<< i))
  return cols.toList.foldr
    (fun x xs => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``Nat) (mkRawNatLit x) xs)
    (mkApp (mkConst ``List.nil [.zero]) (mkConst ``Nat))

noncomputable def planes : List Nat := outerPlanes%
noncomputable abbrev test := Sized.checkPlane 72 7 (pad word) planes

theorem init : 8+3 ≤ Sized.potential 72 planes start := by decide +kernel
theorem stop : Sized.potential 72 planes ⟨⟨35,true⟩,⟨35,true⟩,⟨35,true⟩,0⟩ = 0 := by
  decide +kernel
end Audit592.Coord.Outer31
'''.replace('WORD',','.join(W)).replace('DATA',data)
    (p/'CoordOuter31Data.lean').write_text(text)
    check='\n'.join(generate())
    block=check[check.index('private theorem enum3'):check.index('#print axioms')]
    block=block.replace('plane141','test').replace('PlaneOK (pad word141) reverseData','Sized.PlaneOK 72 7 (pad word) planes').replace('unfold PlaneOK','unfold Sized.PlaneOK')
    (p/'CoordOuter31.lean').write_text('''import CoordOuter31Data

/-! 由 scripts/emit_outer592.py 生成。每一组的输入都是同一份势。 -/
namespace Audit592.Coord.Outer31
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
set_option Elab.async false
'''+block+'''
theorem bound {s} (v : valid word s = true) : 8 ≤ cost word s :=
  Sized.lower (by decide) (by decide) checked_planes init stop v

#print axioms bound
end Audit592.Coord.Outer31
''')
if __name__=='__main__':main()
