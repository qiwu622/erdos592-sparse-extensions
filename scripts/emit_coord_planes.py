"""生成各自独立归约的 108 个证明。36 个零增量情形由定义立即化简。"""
from itertools import product
from pathlib import Path


def generate():
    yield '''import CoordReverseData
/-! 脚本 scripts/emit_coord_planes.py 生成。仅在专属 Colab 上归约。 -/
namespace Audit592.Coord
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536
'''
    for k in (3,4):
        proof = ' '.join(f'(a{i} : P {i})' for i in range(k))
        eq = ' ∨ '.join(f'i={i}' for i in range(k))
        split = '|'.join('rfl' for _ in range(k))
        yield f'''private theorem enum{k} {{P : Fin {k} → Prop}} {proof} : ∀ i, P i := by
  intro i
  rcases (show ∀ i : Fin {k}, {eq} by decide) i with {split} <;> assumption
'''
    names = []
    for i,h,m,n in product(range(3),range(1,4),range(4),range(4)):
        if m<2 and n<2:
            names.append('rfl')
            continue
        name = f'edge{i}{h}{m}{n}'
        names.append(name)
        yield f'private theorem {name} : plane141 {i} {h} {m} {n} = true := by decide +kernel'
    assert names.count('rfl')==36 and len(names)==144
    yield '''
theorem checked_planes : PlaneOK (pad word141) reverseData := by
  unfold PlaneOK
  apply enum3 <;> apply enum3 <;> apply enum4 <;> apply enum4'''
    for name in names:
        yield f'  · exact {name}'
    yield '''#print axioms checked_planes
end Audit592.Coord'''


if __name__=='__main__':
    Path('lean/CoordReverseCheck.lean').write_text('\n'.join(generate())+'\n')
