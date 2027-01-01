"""专属 Colab 的逆扫证书生成器。只读取表中的游标与预算，不采用后继索引。"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from coord_bound import read_word, PAIRS


def cursor_transition(tape, pair, actor, height, c):
    k, met = divmod(c, 2)
    if actor not in pair:
        return c
    if k == 0 or actor != pair[(len(tape)-k) % 2]:
        if not met or k == len(tape) or actor != pair[(len(tape)-k-1) % 2]:
            return None
        k, met = k+1, 0
    need = tape[-k]
    if need != 4 and height > need:
        return None
    return 2*k + int(met or height == need or need == 4)


def build(word, rows, limit, output):
    tape = [4,4,*map(int, word),4,4]
    n = 2*len(tape)+2
    last = n-1
    width = (n**3+7)//8
    cells = bytearray(n**3)
    count = 0
    for x,y,z,d in rows:
        assert max(x,y,z)<n and min(x,y,z)>0 and d<limit
        index = x+n*y+n*n*z
        assert not cells[index], ('非唯一游标',x,y,z)
        cells[index] = limit-d
        count+=1
    assert cells[1+n+n*n] == limit and cells[last+n*last+n*n*last] == 0
    print('side',n,'full',len(cells),'positive',count,'values',dict(sorted(Counter(cells).items())),flush=True)
    trans = [[[cursor_transition(tape, p, a, h, c) for c in range(n)] for p in PAIRS]
             for a in range(3) for h in range(1,4)]
    planes = [bytearray(width) for _ in range(limit.bit_length())]
    tally = Counter()
    for source,f in enumerate(cells):
        if not f:
            continue
        z,r = divmod(source,n*n)
        y,x = divmod(r,n)
        i,j = divmod(source,8)
        for k,bits in enumerate(planes):
            if f >> k & 1:
                bits[i] |= 1 << j
        for tx,ty,tz in trans:
            u,v,w = tx[x],ty[y],tz[z]
            if u is None or v is None or w is None:
                continue
            pay = u//2 + v//2 + w//2 - x//2 - y//2 - z//2
            if pay == 0:
                tally['zero_skip'] += 1
                continue
            assert pay in (1,2)
            dest = u+n*v+n*n*w
            assert f <= cells[dest]+pay-1, ((x,y,z),f,(u,v,w),cells[dest],pay)
            tally['budget_edge' if f > pay - 1 else 'cut_edge']+=1
            if f == pay - 1 and cells[dest]:
                tally['cut_to_positive']+=1
            tally['positive_dest' if cells[dest] else 'zero_dest']+=1
            tally[f'pay_{pay}']+=1
            tally['tight' if f==cells[dest]+pay-1 else 'slack']+=1
    data = b''.join(planes)
    print(dict(tally), flush=True)
    print('planes',len(planes),'bytes',len(data),'sha256',sha256(data).hexdigest(),flush=True)
    output.write_bytes(data)


def decode(file):
    for line in file:
        k = int(line)
        yield (k&511,(k>>9)&511,(k>>18)&511,(k>>29)&31)


if __name__ == '__main__':
    with open('rows141.txt') as f:
        build(read_word('joa-ejemplo15.txt'),decode(f),18,Path('reverse141.bin'))
