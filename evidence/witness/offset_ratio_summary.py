import json
from collections import Counter
from pathlib import Path


def obstruction(a,b,d):
    assert b%d == 0
    for m in (8,16,32,64,128,9,27,81,5,25,125,7,49,11,13,17,289,19,23,29,31,37,41,43,47):
        squares = {y*y%m for y in range(m)}
        first = any((d*x**4+a*x*x+b//d)%m in squares for x in range(m))
        second = any((d+a*x*x+(b//d)*x**4)%m in squares for x in range(m))
        if not (first or second):
            return m
    return None


def descent():
    a0,c0,m0 = 120,169,119
    a,b = -(a0*a0+c0*c0),(a0*c0)**2
    ai,bi = -2*a,a*a-4*b
    for d in (3,5,13,15,39,65,195):
        print(f'DESCENT model=base d={d} modulus={obstruction(a,b,d)}')
    for d in (7,17,119):
        print(f'DESCENT model=isogenous d={d} modulus={obstruction(ai,bi,d)}')
    for p in (11,19,23,29,31,37,41,43,47):
        if 2*a0*c0*m0%p==0:
            continue
        squares = Counter(y*y%p for y in range(p))
        order=1+sum(squares[x*(x-a0*a0)*(x-c0*c0)%p] for x in range(p))
        print(f'REDUCTION p={p} order={order}')


def summarise():
    counts = Counter()
    score = Counter()
    for lo,hi in ((5,32768),(32769,65536),(65537,131072),(131073,262144)):
        words = Path(__file__).with_name(f'offset_ratio_{lo}_{hi}.log').read_text().splitlines()
        assert len(words)==1 and words[0].startswith('RESULT ')
        result=json.loads(words[0].removeprefix('RESULT '))
        assert (result['z_min'],result['z_max'],result['bound'],result['offsets'])==(lo,hi,262144,41711)
        counts.update(result['counts'])
        score.update(result['scores'])
    assert counts['nondegenerate']==sum(score.values())
    assert counts['z_offsets']==41711 and counts['reserved_z']==1
    print('TOTAL',json.dumps({'counts':counts,'scores':score}))


if __name__ == '__main__':
    summarise()
    descent()
