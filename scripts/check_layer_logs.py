"""单模块试编译回执核对。仅认可同一 TEST 与下一条 TEST 之间成功的模块。"""
import hashlib
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TRIALS = {
    'OrdinalLayers': 'layers31f', 'OrdinalBreaks': 'layers31i',
    'OrdinalExtension': 'layers31i', 'OrdinalEndpoint': 'endpoint31b',
    'OrdinalAnchors': 'layers31j', 'OrdinalLayerPattern': 'forward31c',
    'OrdinalDichotomy': 'forward31c',
    'OrdinalForward': 'forward31c',
    'OrdinalFree': 'free31a',
    'OrdinalQuad': 'quad31a',
    'OrdinalFinite': 'finite31a',
    'CubeCanonical': 'canon31a', 'CubeUniversal': 'univ31b',
    'CubeCommon': 'meet31a', 'CubeMeet': 'meet31a',
    'CubeTail': 'fusion31a', 'CubeFusion': 'fusion31a', 'CubeCountable': 'count31a',
    'QuadPair': 'apart31c', 'CubeBoundary': 'apart31c',
    'QuadEight': 'eight31a', 'QuadClean': 'clean31b', 'QuadRows': 'qrows31a', 'QuadBound': 'qbound31a',
    'QuadExact': 'qexact31a',
    'PackTriangle': 'pack31a',
    'CubeSix': 'six31b', 'CubeRows': 'six31b', 'OrdinalCube': 'ocube31b',
    'OrdinalEdge': 'forward31c',
    'OrdinalOptimal': 'forward31c',
}

def read_trial(name, log):
    source = (ROOT / 'lean' / (name + '.lean')).read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    events = (ROOT / 'verification' / (log + '.log')).read_text().splitlines()
    start, stop = f'TEST {name} {digest}', f'TEST_OK {name} '
    expected = re.findall(r'^#print axioms (\S+)$', source.decode(), re.M)
    assert expected
    collecting = False
    for event in events:
        if re.match(r'^\S+ TEST ', event):
            collecting = event.endswith(' ' + start)
            found = []
        elif collecting and ' TEST_OK ' in event:
            assert stop in event and re.fullmatch('[0-9a-f]{64}',event.split()[-1]), event
            assert found == expected, (name, found, expected)
            return digest, event.split()[-1], len(found)
        elif collecting and event:
            r = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", event)
            assert r and set(r[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'}, event
            found.append(r[1])
    raise AssertionError('无相符的成功记录 ' + name)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('禁止关闭断言')
    total = 0
    for name, log in TRIALS.items():
        src, obj, count = read_trial(name, log)
        print(name, log, src, obj, count)
        total += count
    print('TRIAL_RECORDS_OK', len(TRIALS), total)
