"""逐头连接来源语言与表证明。只从独立的列模拟定理读取模式和编号。"""
from pathlib import Path
import re,sys
base=Path(__file__).resolve().parents[1]/'lean'
def save(name,text):
    p=base/(name+'.lean')
    if '--check' in sys.argv:
        if p.read_text()!=text:raise ValueError(name)
    else:p.write_text(text)
pairs=re.findall(r'^theorem check(\d+) : Checked win\1.win ([12]) (⟨.*?⟩) \[.*?\] graphs\1 = true', (base/'SourceHeadData.lean').read_text(),re.M)
assert [(int(k),int(z)) for k,z,_ in pairs]==[(k,1+int(k>=12)) for k in range(20)]
for k,z,p in pairs:
    save('TileSheet'+k,f'''import TileLanguage
import TileCase{k}

/-! 由 scripts/emit_tile_heads.py 生成。第 {k} 个来源产品上的三带覆盖。 -/
namespace Audit592.Tile
open Particion592.Nucleo SourceLanguage.Heads
set_option maxRecDepth 131072
set_option maxHeartbeats 0
set_option Elab.async false

theorem head{k} : Complete {z} {p} :=
  complete check{k} (A := Case{k}.world) (R := Caso{k}.columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) Case{k}.chart

end Audit592.Tile
#print axioms Audit592.Tile.head{k}
''')
s=''.join(f'import TileSheet{i}\n' for i in range(20))
s+='''
/-! 由 scripts/emit_tile_heads.py 生成。所有头用相同的三输入量词。 -/
namespace Audit592.Tile
open SourceLanguage
'''
for z,ids in [(1,range(12)),(2,range(12,20))]:
    s+=f'''
theorem all1{z} : ∀ p ∈ heads1{z}, Complete {z} p := by
  intro p hp
  simp only [heads1{z},List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with '''+'|'.join('rfl' for _ in ids)+'\n'
    s+=''.join(f'  · exact head{i}\n' for i in ids)
s+='''
end Audit592.Tile
#print axioms Audit592.Tile.all11
#print axioms Audit592.Tile.all12
'''
save('TileSheets',s)
