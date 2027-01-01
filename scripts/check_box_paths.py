"""脱离 Lean 检查 Box 回执、两棵有向树、选定的父子边及两处截断点。
日志不能独自证明用于生成日志的那次内核执行诚实。重放另外报告。
"""
from check_gateway_receipts import (mods,base,sha,lines,axiom_table,read,check_tree)
import re
assert __debug__
b=base/'boxproof01'
ledger=base/'tilepath02'
gw='Audit592.Box.Gateway.'
tile='Audit592.Tile.'
box='Audit592.Box.'
def inherit(a,b):
    for k,v in a.items():
        assert b[k]==v,k
def trace(tag,n,nn,nv,extras,forbid,root):
    log=lines(b.with_suffix('.log'))
    tabs={}
    for suffix in ('tsv','targets','absent'):
        f=b/(tag+'.'+suffix)
        tabs[suffix]=lines(f)
        assert sum(l.split()[1:]==['SEAL',f.name,str(len(tabs[suffix])),sha(f)] for l in log)==1
    rows=tabs['tsv']
    targets=set(tabs['targets'])
    deny=set(tabs['absent'])
    assert len(targets)==len(tabs['targets'])==n
    assert len(deny)==len(tabs['absent'])==nn and forbid<=deny
    msg=f'BOX_PATH_OK {tag} visited={nv} main={n} need={len(extras)} absent={nn} edges={len(rows)-1}'
    assert msg in lines(b/'BoxPaths.log') and any(l.endswith(' '+msg) for l in log)
    must=targets|extras
    assert len(must)==n+len(extras)
    check_tree(rows,root,must,[],deny)
    names=[r.split('\t')[2] for r in rows]
    parent={s:names[int(r.split('\t')[1])] for s,r in zip(names,rows,strict=True)}
    for bad in [rows[:-1],rows+[rows[-1]],[rows[0],'1\t1\t'+names[1]]+rows[2:],
                rows[:1]+['1\t0\t'+min(deny)]+rows[2:]]:
        try:check_tree(bad,root,must,[],deny)
        except AssertionError:pass
        else:raise ValueError('损坏树通过')
    print(tag,'目标',n,len(extras),'已访问',nv,'保留树边',len(rows)-1,'禁用',nn,'四项破坏拒绝')
    return targets,deny,parent

def chain(parent,*s):
    for x,y in zip(s,s[1:]):
        assert parent[y]==x,(x,y,parent[y])
def check():
    p=mods('boxplan01','BoxRange',681,'BOX')
    a=mods('boxaudit01','BoxAudit',682,'BOX')
    v=mods('boxproof01','BoxPaths',684,'BOX')
    inherit(p,a);inherit(a,v)
    assert len(read(b/'inputs.json'))==81
    assert len(read(b/'excluded.json'))==266
    assert not any(m.startswith(('ConCaso','LigaCaso')) or m in {
      'SourceHeads','PhasePositive','TileOrdinal','TilePaths','TileAudit'} for m in v)
    assert 'BOX_PATHS_OK modules=683 excluded=266' in lines(b/'BoxPaths.log')
    audit=axiom_table(base/'boxaudit01/BoxAudit.log','BOX_AXIOMS')
    assert len(audit)==437 and 'BOX_AUDIT_OK 437' in lines(base/'boxaudit01/BoxAudit.log')
    log=lines(b.with_suffix('.log'))
    for n,count in [('need',7125),('avoid',114)]:
        assert sum(l.split()[1:]==['LEDGER',n,str(count),sha(ledger/(n+'.txt'))] for l in log)==1
    private=set()
    for line in lines(ledger/'need.txt'):
        m,x=line.split()
        assert m in p and re.fullmatch(r'(Pro|Loc)Caso\d+(N\d+)?',m)
        private.add('_private.'+m+'.0.'+x)
    skip=set()
    for line in lines(ledger/'avoid.txt'):
        m,x=line.split()
        assert m in p and re.fullmatch(r'Particion592.Nucleo.Caso\d+.pg\d+Verificado',x)
        skip.add(x)
    assert len(private)==7125 and len(skip)==114
    cuts={l.split()[1] for l in lines(b/'BoxPaths.log') if l.startswith('BOX_CUT ')}
    assert cuts=={gw+'row',box+'certificate_iff'}
    o,od,op=trace('ordinal',402,213,273766,private,skip,gw+'triple')
    r,rd,rp=trace('price',37,187,1245,set(),skip,gw+'list_threshold')
    assert o|r|{gw+'products_threshold',gw+'products_iff'}==audit
    assert o&r==cuts|{box+'list_iff',box+'list_exact'}
    assert not cuts.intersection(rp.values()) and cuts<=set(op.values())
    assert r-o<=od and gw+'triple' in rd
    chain(op,gw+'triple',gw+'result',gw+'accepted',gw+'table',gw+'row',gw+'tiles')
    chain(op,gw+'table',box+'list_exact',box+'certificate_iff',box+'Build.total')
    chain(op,gw+'result',box+'classification','Audit592.PhaseProof.classification_of',
          'Audit592.PhaseProof.positive_of','Audit592.PhaseProof.coord_of')
    for i in range(20):
        head=tile+'head'+str(i)
        chain(op,gw+'tiles',tile+('all11' if i<12 else 'all12'),head,tile+f'Case{i}.chart')
        chain(op,head,'Audit592.SourceLanguage.Heads.check'+str(i))
    chain(rp,gw+'list_threshold',gw+'threshold',gw+'four',box+'certificate_iff')
    chain(rp,gw+'threshold',gw+'all_at',gw+'row')
    assert {tile+k for k in ('scan','chooseMask','readThree')}<=o
    assert 'Audit592.Coord.Mix.compile_sound' in o
    assert 'Audit592.Coord.Ray.checked_planes' in r
    print('审计 437 项。二十个头的 chart 与列检查均是直接子结点。预算两处截断已在分类树展开。')
    for tag,root,n in [('boxshort01','ShortTest',99),('boxpower03','PowerPump',28)]:
        u=mods(tag,root,n,'BOX')
        assert all(not k.startswith(('Tile','ProCaso','LocCaso','ConCaso')) for k in u)
    print('BOX_PATH_RECEIPTS_OK')
if __name__=='__main__':check()
