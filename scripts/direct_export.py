#!/usr/bin/env python3
"""将小型主机摘录转为确定顺序的文本输入。仅传给搜索器，无需信任搜索输出。"""
from direct_search import load
from pathlib import Path
import sys,hashlib

file=Path(sys.argv[1])
assert hashlib.sha256(file.read_bytes()).hexdigest()=='1991789dd07dc2e00733a16fa10a23980bf875f6376c85ddebcbfb065fdc8e32'
bounds,roots,direct,table=load(file)
print(len(table))
for q in sorted(table): print(q,*table[q])
print(len(bounds))
for (i,n),d in zip(bounds,direct): print(d,n,*roots[i:i+n])
