"""从物理表清单生成 Lean 证明项。输入不含任何 ConCaso、LigaCaso 源码或结论。"""
from pathlib import Path
import json,re
assert __debug__
root=Path(__file__).resolve().parents[1]
inv=json.loads((root/'verification/bridge592/inventory.json').read_text())
plan=json.loads((root/'verification/finish592/receipts/finish592/phase06/plan.json').read_text())
def tree(cmd,terms):
    assert terms
    if len(terms)==1:return terms[0]
    j=len(terms)//2
    return '('+cmd+' '+tree(cmd,terms[:j])+' '+tree(cmd,terms[j:])+')'
def gen(k,slots):
    imports=['TileCover','TileEntry','ResCaso'+str(k)]
    pages=[]; tests=[];banks=[];extra=[]
    assert [s[0] for s in slots]==list(range(slots[0][0],slots[0][0]+len(slots)))
    for i,n,flip in slots:
        m=f'ProCaso{k}N{i}'
        assert m in plan and n>0
        imports.append(m)
        def ref(z):return f'(table592% {m} Particion592.Nucleo.Caso{k}.{z})'
        p=f'pg{i}'
        mirror=f'({ref(p+"gira")} h)' if flip else '(no_gira _)'
        prove=tree('merge',[f'(sheet z a u {mirror} {ref(f"ok{p}Y{j}")})' for j in range(n)])
        pages.append(f'''private theorem paper{i} {{A : Mundo}} (z : Muerto A) (h : Coinciden {p}M A {i}) :
    Tiles A columnas {p}Banco := by
  have a := Lista.menu {ref("lista"+p+"F")} {ref("reglas"+p+"G")} (M:=A) h
  have u := Probada.correcta {ref("prod"+p+"T")} (M:=A) h z
  exact {prove}
''')
        extra.append(p+'extra');banks.append(p+'Banco')
        tests.append(f'(paper{i} sink ⟨rfl,rfl,rfl,rfl⟩)')
    return '\n'.join('import '+m for m in imports)+f'''

/-! 由 scripts/emit_tile592.py 生成。只读取底层表检查与空子句证明。 -/
open Particion592.Nucleo Particion592.Nucleo.Caso{k}
namespace Audit592.Tile.Case{k}
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
noncomputable def world := completar baseL bancosL [{','.join(extra)}]
noncomputable def book : Banco := {tree('Coleccion.rama',banks)}
private theorem sink : Muerto world := muerto (by decide +kernel)

'''+ '\n'.join(pages)+f'''
#trasladar bancoL iniciales localMap "datos/L{k}.cam" "datos/R{k}.locales"
#trasladar book condiciones tileMap "datos/P{k}.cam" "datos/R{k}.perfiles"

theorem chart : Chart world columnas book :=
  close refutacion tileMap
    (localMap _ (acreditaL (ampliar _ _ _)))
    {tree('merge',tests)}

end Audit592.Tile.Case{k}
#print axioms Audit592.Tile.Case{k}.chart
'''
assert len(inv)==20
for k,it in enumerate(inv):
    assert it['k']==k
    (root/'lean'/f'TileCase{k}.lean').write_text(gen(k,it['slots']))
