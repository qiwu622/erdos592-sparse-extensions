"""独立复核回执的依赖边、路径树、输入、已回收的公理及重放报告。
本脚本不调用 Lean，不会把日志一致性解释为对象已经重放。
"""
from pathlib import Path
import hashlib,json,re,sys
assert __debug__, '禁止禁用断言'
repo=Path(__file__).resolve().parents[1]
base=repo/'verification/finish592/receipts/finish592'
def lines(f):return f.read_text().splitlines()
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(f):return json.loads(f.read_text())
def rc(f):assert f.with_suffix('.rc').read_text().strip()=='0',f
def mods(name,root,n,tag='TILE',link=None):
    d=base/name;rc(d)
    p=read(d/'plan.json');a=read(d/'active.json')
    assert p.keys()==a.keys() and n==len(p)
    end=lines(d.with_suffix('.log'))[-1].split()
    if tag=='RAY':
        assert end[-4:]==['RAY_BUILD_OK',str(n),sha(d/'active.json'),sha(d/'plan.json')]
    else:
        assert end[-7]==tag+'_BUILD_OK' and int(end[-6])==n
        assert end[-4:]==[sha((base/link if link and k in ('excluded','inputs') else d)/(k+'.json')) for k in ('plan','active','excluded','inputs')]
        excluded=set(read((base/link if link else d)/'excluded.json'))
        assert not excluded.intersection(p)
        if (d/'excluded.txt').exists():assert lines(d/'excluded.txt')==sorted(excluded)
        if (d/'modules.txt').exists():assert lines(d/'modules.txt')==sorted(p)
    done=set();seen=set();local=set()
    def go(m):
        if m in done:return
        assert m not in seen,m
        seen.add(m)
        h=p[m];r=a[m]
        assert r['source']==h['sha256'],m
        assert re.fullmatch('[a-f0-9]{64}',r['olean'])
        assert len(h['deps'])==len(set(h['deps']))
        assert r['inputs']=={k:a[k]['olean'] for k in h['deps']},m
        for k in h['deps']:go(k)
        f=repo/'lean'/(m+'.lean')
        if not f.exists():f=repo/'verification/local_model'/(m+'.lean')
        if f.is_file() and sha(f)==r['source']:
            local.add(m)
            if m.startswith(('Tile','Box','Tensor','Ray')):
                assert sorted(set(re.findall(r'^import ([\w.]+)\s*$',f.read_text(),re.M))-{'Lean','Std','Init'})==sorted(h['deps']),m
        elif m.startswith(('Tile','Box','Tensor','Ray')):raise ValueError(m)
        if (d/(m+'.log')).exists():
            log=d/(m+'.log')
            assert r['log']==sha(log) and 'sorryAx' not in log.read_text() and 'error:' not in log.read_text(),log
        seen.remove(m);done.add(m)
    go(root)
    assert done==set(p),set(p)-done
    if 'TileCase0' in p:
        inventory=read(repo/'verification/bridge592/inventory.json')
        bank=read((base/link if link else d)/'inputs.json')
        for item in inventory:
            assert a['TileCase'+str(item['k'])]['data']==item['files']
        assert {q:v for h in inventory for q,v in h['files'].items()}=={q:v for q,v in bank.items() if q!='loop.bin'}
        assert len(inventory)==20
    print(f'{name} 根 {root}，模块 {n}，直接导入 {sum(len(v["deps"]) for v in p.values())}，可在本地逐字复核的源码 {len(local)}')
    return a
def check_tree(rows,first,must,paths,deny):
    table={};parent=[]
    for j,line in enumerate(rows):
        a,b,name=line.split('\t')
        i=int(b)
        assert str(j)==a and name not in table and name not in deny
        if j==0:assert name==first and i==0
        else:assert 0<=i<j
        table[name]=j;parent.append(i)
    assert must<=table.keys()
    for path in paths:
        assert path[0]==first
        assert all(parent[table[b]]==table[a] for a,b in zip(path,path[1:]))
    used={0}
    for target in must:
        x=table[target]
        while x not in used:used.add(x);x=parent[x]
    assert len(used)==len(rows)
def axiom_table(log,prefix):
    names=set()
    for l in lines(log):
        if not l.startswith(prefix+' '):continue
        _,name,s=l.split(' ',2)
        assert name not in names
        names.add(name)
        assert s[0]=='[' and s[-1]==']' and set(filter(None,s[1:-1].split(', ')))<={'propext','Classical.choice','Quot.sound'}
    return names
def tile():
    a=mods('tilefull01','TileOrdinal',625)
    t=mods('tilepath02','TilePaths',628,link='tilefull01')
    assert all(t[n]==v for n,v in a.items())
    d=base/'tilepath02'
    log=lines(d/'TilePaths.log')
    assert sha(base/'tileaudit01/TileAudit.log')==t['TileAudit']['log']
    audit=axiom_table(base/'tileaudit01/TileAudit.log','TILE_AXIOMS')
    main=[s[10:].split(' -> ') for s in log if s.startswith('TILE_PATH ')]
    assert len(main)==len(audit)==352 and {l[-1] for l in main}==audit
    private=set();skip=set()
    for m,name in map(str.split,lines(d/'need.txt')):
        assert m in a and m.startswith(('ProCaso','LocCaso'))
        private.add('_private.'+m+'.0.'+name)
    for m,name in map(str.split,lines(d/'avoid.txt')):
        assert m in a and name.endswith('Verificado')
        skip.add(name)
    deny={l.split()[1] for l in log if l.startswith('TILE_ABSENT ')}
    assert len(deny)==176 and len(skip)==114 and skip<=deny and len(private)==7125
    rows=lines(d/'tree.tsv')
    assert len(rows)==7618
    assert 'TILE_PATHS_OK modules=627 excluded=280 visited=273241 targets=7477 absent=176 edges=7617' in log
    check_tree(rows,'Audit592.Tile.triple',audit|private,main,deny)
    assert all('Audit592.Tile.head'+str(i) in audit and 'Audit592.Tile.Case'+str(i)+'.chart' in audit for i in range(20))
    for bad in (rows[:-1],rows[:1]+['1\t1\tAudit592.Tile.classification']+rows[2:],rows+rows[-1:]):
        try:check_tree(bad,'Audit592.Tile.triple',audit|private,main,deny)
        except AssertionError:pass
        else:raise ValueError('损坏树未被拒绝')
    print('路径树复核通过，352 个公开目标，7125 个底层目标，7617 条树边，176 个排除目标。三项破坏测试通过。')
def replay(old,new,root,engines):
    d=base/new;rc(d)
    a=read(base/old/'active.json')
    for eng in engines:
        rc(d/eng)
        r=read(d/(eng+'.json'))
        assert r['rc']==0 and r['root']==root and r['object']==a[root]['olean'] and r['reachable']==len(a) and r['engine']==eng
        assert all(r[k]==sha(base/old/(k+'.json')) for k in ('plan','active'))
        assert '4.34.1' in r['version'] and '5045d0056413266e57c625dcd7c365b10e377c52' in r['version']
        assert r['binary']=={'leanchecker':'ccef1bfe9bfeecea65137d94a69033c1a89f360711f50fa3178e7ba3e696fcbe','lean4lean':'ff531ea453aa83d42568475752cf4b6b47f8d4cbb32534bcde972d1fafc7ca60'}[eng]
        if eng=='leanchecker':
            assert r['tail'].strip()==f'replaying {root} with --fresh'
            assert hashlib.sha256(r['tail'].encode()).hexdigest()==r['log']
        else:assert re.search(r'checked [1-9][0-9]* declarations\s*$',r['tail'])
        print(new,eng,r['tail'].strip().splitlines()[-1])
if __name__=='__main__':
    tile()
    mods('tilecert01','BoxComplete',90)
    mods('raylean06','RaySharp',51,'RAY')
    replay('raylean06','rayfresh02','RaySharp',['leanchecker','lean4lean'])
    for arg in sys.argv[1:]:
        if arg=='boxfresh01':replay('tilecert01',arg,'BoxComplete',['leanchecker','lean4lean'])
        elif arg=='tilefresh01':replay('tilefull01',arg,'TileOrdinal',['leanchecker'])
        elif arg.startswith(('boxplan','boxaudit','boxproof')):
            f=base/arg
            roots={'boxplan':'BoxRange','boxaudit':'BoxAudit','boxproof':'BoxPaths'}
            mods(arg,next(v for k,v in roots.items() if arg.startswith(k)),len(read(f/'plan.json')),'BOX')
        else:raise ValueError(arg)
    print('RECEIPTS_OK')
