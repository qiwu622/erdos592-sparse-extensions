"""依据已保存的 .ped 清单生成逐页加强证明。"""
from pathlib import Path
import re,json
root=Path(__file__).resolve().parent.parent
lean=root/'lean'
dest=lean/'cost'
dest.mkdir(exist_ok=True)
data=json.loads((root/'experiments/cost.json').read_text())
caps={key:max(int(c) for page in pages.values() for block in page.values()
              for c in block['histogram']) for key,pages in data.items()}
spec=re.findall(r'theorem head(\d+) : HeadCover (\d) (.*) :=',(lean/'SourceHeads.lean').read_text())
assert [int(i) for i,z,p in spec]==list(range(20))
assert caps['U']==11 and {k for k,v in caps.items() if v==15}=={'P4','P5','P8','P10'}

def tree(xs):
    n=len(xs)//2
    return xs[0] if not n else f'(acreditar {tree(xs[:n])}\n      {tree(xs[n:])})'

def emit(name,imports,body):
    file=dest/(name+'.lean')
    file.write_text(''.join(f'import {s}\n' for s in imports)+"""
/-! 由 scripts/emit_cost.py 生成。逐批检查长度，并复用同一批的投影证明。 -/
namespace Audit592.Cost
open SourceLanguage Particion592.Nucleo Particion592.Verificador
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false
"""+body+'\nend Audit592.Cost\n')

for key,pages in data.items():
    D=caps[key]
    if D==15:continue
    direct=key=='U'
    case='Superior' if direct else 'Caso'+key[1:]
    ns='Particion592.Nucleo.'+case
    mod='ULec' if direct else 'Pro'+case+'N'
    body=f'\nopen {ns}\n'
    proofs=[]
    for page in sorted(pages,key=int):
        pg='pg'+page
        parts=pages[page]
        def ref(name):return f'(usePrivate% {mod}{page} {ns}.{name})'
        mirror=any(v['mirrored'] for v in parts.values())
        flip=f'({ref(pg+"gira")} h)' if mirror else '(no_gira _)'
        leaves=[f'(acceptD (D := {D}) z a u {flip} {ref("ok"+pg+"Y"+str(i))} (by decide +kernel))'
                for i in range(len(parts))]
        body+=f"""
theorem {key}{pg} {{A : Mundo}} (z : Muerto A) (h : Coinciden {pg}M A {page}) :
    Acredita (ExD {D} A columnas) {pg}Banco := by
  have a := Lista.menu {ref('lista'+pg+'F')} {ref('reglas'+pg+'G')} (M:=A) h
  have u := Probada.correcta {ref('prod'+pg+'T')} (M:=A) h z
  exact {tree(leaves)}
"""
        proofs.append(f'({key}{pg} '+('base_nula' if direct else 'z')+' ⟨rfl,rfl,rfl,rfl⟩)')
    if direct:
        body+=f"""
theorem bank11 : Acredita (ExD 11 maestro columnas) todosP :=
  {tree(proofs)}

open SourceLanguage.Combined ProfileCover

theorem profile11 (i : Nat) (h : i < 1968) (w : List Nat) (hw : ternaria w)
    (hit : maestro.acepta (campo columnas.nombres i) w) : Cubre 11 w := by
  apply Classical.byContradiction
  intro no
  exact Bool.false_ne_true ((profilesD base_nula bank11 profile_links hw no i h).symm.trans hit)

def direct11 (q : Nat) := ∀ w, ternaria w → maestro.acepta q w → Cubre 11 w

theorem from11 (s : Table) (q links : Nat) (ok : Closed largeView s)
    (start : starts s (campo columnas.nombres) 1968 q links) : direct11 q := by
  intro w hw hit
  rw [← run_eq] at hit
  obtain ⟨i,hi,e⟩ := ProfileCover.covered largeFaithful ok start hw hit
  rw [run_eq] at e
  exact profile11 i hi w hw e
"""
        domains=[]
        for i in range(41):
            if i in (3,8):continue
            src=(lean/f'compact/CompactCase{i}.lean').read_text()
            q,term=re.search(r'Logrado maestro (\d+) :=\n  from_profiles (.*)',src).groups()
            domains.append(f'cap{i}')
            body+=f'\ntheorem cap{i} : direct11 {q} :=\n  from11 {term}\n'
        body+="""
theorem selected11 : ∀ q ∈ selected, direct11 q := by
  rw [chosen_eq]
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨"""+', '.join(domains)+""", fun _ h => h.elim⟩
#print axioms selected11
"""
        emit('CostDirect',['CostProfiles','CompactDomains'],body)
    else:
        i,z,p=spec[int(key[1:])]
        body+=f"""
theorem resolve{i} : ResD {D} universal columnas := by
  have z : Muerto universal := muerto (by decide +kernel)
  have h : Acredita (ExD {D} universal columnas) conjuntoP :=
    {tree(proofs)}
  exact concludeD refutacion (certificaL (ampliar _ _ _)) (ordenP _ h)

theorem bound{i} : HeadD {D} {z} {p} :=
  coveredD Heads.check{i} (A := universal) (R := columnas)
    (fidedigna (by decide +kernel)) (by decide +kernel) resolve{i}
#print axioms bound{i}
"""
        emit('Cost'+key,['CostBridge','SourceHeadData','Con'+case],body)
print(caps)
