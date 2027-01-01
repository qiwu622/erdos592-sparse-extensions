"""单字符变动、双字母插删，保留代价可能达到 15 的产品头。"""
from coord_bound import read_word
from coordination import check
import re,subprocess,collections,sys
def source(w):
    return ''.join(str(i%2) for i,c in enumerate(w) if c=='3')
hot={4:'100+1+',5:'11+00+11+',8:'11+0[01]*10+1',10:'11+0[01]*10+'}
def head(w):
    if not w.startswith('1') or not w.endswith('1') or '33' in w:return
    s=source(w)
    for k,r in hot.items():
        if re.fullmatch(r,s) or re.fullmatch(r,s[::-1]):return k
def neighbors(w):
    yield w
    for i in range(len(w)+1):
        if i<len(w):
            for c in '123':yield w[:i]+c+w[i+1:]
        if i+2<=len(w):yield w[:i]+w[i+2:]
        for a in '123':
            for b in '123':yield w[:i]+a+b+w[i:]
class Oracle:
    def __init__(self,*flags):
        self.p=subprocess.Popen(['./cost_peak',*flags],text=True,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
    def solve(self,w,cap=18):
        print(cap,w,file=self.p.stdin,flush=True)
        d,n,e,*a=self.p.stdout.readline().split()
        if a:assert check(w,re.findall('..',a[0]))==int(d)
        return int(d)
    def close(self):
        self.p.stdin.close()
        assert self.p.wait()==0
if __name__=='__main__':
    w=read_word('joa-ejemplo15.txt')
    pool=sorted({v for v in neighbors(w) if head(v)},key=lambda v:(head(v)==4,head(v),len(v),v))
    print('pool',collections.Counter(map(head,pool)),flush=True)
    s=Oracle()
    c=collections.defaultdict(collections.Counter)
    with open('near.tsv','w') as f:
        for v in pool:
            d=s.solve(v);assert d>=0
            k=head(v);c[k][d]+=1
            print(k,d,v,file=f,flush=True)
            if d==15 and c[k][d]<=3:print(k,len(v),source(v),v,flush=True)
    print(dict(c));s.close()
