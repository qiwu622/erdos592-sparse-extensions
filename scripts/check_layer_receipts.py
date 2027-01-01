"""本地只核对小型回执、导入闭包及与工作区源码的绑定。"""
from pathlib import Path
import json,hashlib,re,sys
root=Path(__file__).resolve().parents[1]
folder=root/'verification/colab/layers31'

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check(d,top=None):
    plan=json.loads((d/'plan.json').read_text())
    active=d/'active.json'
    finished=active.exists()
    ok=json.loads((active if finished else d/'verified.json').read_text())
    if finished:assert plan.keys()==ok.keys()
    if top:
        todo=[top]
        seen=set()
        while todo:
            m=todo.pop()
            if m not in seen:
                seen.add(m)
                todo.extend(plan[m]['deps'])
        assert seen==plan.keys()
    done=set()
    bound=0
    for m,s in plan.items():
        if m not in ok:continue
        assert set(s['deps'])<=done
        r=ok[m]
        assert r['source']==s['sha256']
        assert r['inputs']=={k:ok[k]['olean'] for k in s['deps']}
        assert all(re.fullmatch('[0-9a-f]{64}',r[k]) for k in ['source','olean'])
        if s['source'].startswith('independent/'):
            local=root/'lean'/Path(s['source']).name
            if m=="Triangulos":local=root/"lean/replacement"/local.name
            if m.startswith("CompactCase") or m=="CompactDomains":local=root/"lean/compact"/local.name
            if s['source'].startswith('independent/'+d.name+'/'):
                local=d/Path(s['source']).name
            if local.exists():
                if sha(local)!=r['source']:
                    if top or d.name!='necessary':raise AssertionError(local)
                    print('HISTORICAL_ONLY',d.name,m,r['source'],sha(local))
                else:bound+=1
            elif top:raise AssertionError(local)
        done.add(m)
    print(d.name,len(plan),len(done),'bound',bound,'finished',finished,sha(d/'plan.json'))
    return finished

def audit():
    d=folder/'layered'
    assert check(d,'LayerAudit')
    for r in ['data.rc','neg31.rc','heads31.rc','sequence31.rc','replay31.rc','layered/leanchecker.code','layered/lean4lean.code']:
        assert (folder/r).read_text().strip()=='0',r
    seen=set()
    for name,tag,marker in [('CompactAudit','AXIOMS','AXIOM_AUDIT_OK'),('LayerAudit','LAYER_AXIOMS','LAYER_AUDIT_OK')]:
        lines=(d/'logs'/(name+'.log')).read_text().splitlines()
        count=0
        for line in lines:
            if line.startswith(tag+' '):
                key=line.split()[1]
                assert key not in seen
                seen.add(key)
                axioms=line.split('[',1)[1].split(']',1)[0]
                assert set(axioms.split(', '))<={'','propext','Classical.choice','Quot.sound'},line
                count+=1
        assert f'{marker} {count}' in lines and count
        print(name,count)
    paths=(d/'paths31.log').read_text()
    assert 'COMPACT_PATHS_OK modules=592 roots=8 paths=1466' in paths
    assert 'LAYER_PATHS_OK modules=592 roots=17 paths=' in paths
    assert 'PATH_AUDIT_FINISHED' in paths
    tail=(folder/'receipts31/replay31.log.tail').read_text()
    for engine in ['leanchecker','lean4lean']:
        digest=(folder/f'receipts31/layered-{engine}.log.tail').read_text().split()[0]
        assert any('REPLAY_OK' in l and engine in l and l.endswith(digest) for l in tail.splitlines())
        print(engine,digest)
    print('RECEIPTS_OK',len(seen))
if __name__=='__main__':
    assert __debug__
    if not __debug__:raise RuntimeError('需要断言')
    for f in ['negative','necessary','early31','compact']:check(folder/f)
    if '--final' in sys.argv:audit()
