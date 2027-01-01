"""三带逆序扫描。阈值扫描和证书生成在本项目专属 Colab 运行。"""
from pathlib import Path
import argparse

PAIRS = ((0,1),(0,2),(1,2))


def read_word(path):
    n, x, y = Path(path).read_text().splitlines()[0].split()
    return_word = ''.join(a+b for a,b in zip(x,y))+x[-1]
    assert len(return_word) == int(n) and return_word[::2] == x and return_word[1::2] == y
    return return_word


def search(word, budget):
    tape = [0,4,4,*map(int,word[::-1]),4,4]
    n = len(tape)-1

    def step(s,p,a,h):
        if a not in p:
            return s
        k,done = divmod(s,2)
        if a==p[k%2]:
            if k==n or (k and not done):
                return -1
            k,done = k+1,0
        elif not k:
            return -1
        if tape[k] != 4 and h>tape[k]:
            return -1
        return 2*k+int(done or h==tape[k] or tape[k]==4)

    trans = [[[[step(s,p,a,h) for p in PAIRS] for s in range(2*n+2)]
              for h in range(1,4)] for a in range(3)]
    layers = [{} for _ in range(3*n+1)]
    layers[0][(0,0,0,3)] = 0
    total = edges = 0
    wins = []
    for r,layer in enumerate(layers):
        total += len(layer)
        for (x,y,z,last),gap in layer.items():
            if x==y==z==2*n+1:
                wins.append((last,gap))
            for a in range(3):
                if a==last:
                    continue
                for t in trans[a]:
                    u,v,b=t[x][0],t[y][1],t[z][2]
                    if min(u,v,b)<0:
                        continue
                    level=u//2+v//2+b//2
                    assert r<level<=r+2
                    new_gap=gap+level-r-1
                    if new_gap>budget:
                        continue
                    edges+=1
                    key=(u,v,b,a)
                    if layers[level].get(key,budget+1)>new_gap:
                        layers[level][key]=new_gap
    print(dict(length=len(word),budget=budget,states=total,edges=edges,
               max_layer=max(map(len,layers)),highest=max(i for i,l in enumerate(layers) if l),wins=wins),flush=True)
    return layers, wins


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('word_file')
    parser.add_argument('budgets', type=int, nargs='+')
    args=parser.parse_args()
    word=read_word(args.word_file)
    for budget in args.budgets:
        search(word,budget)
