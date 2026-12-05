from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import json

from gaussian_pair import BOUND, Triple, certificate


def read_chunk(name):
    lines = Path(__file__).with_name(name).read_text().splitlines()
    assert len(lines) == 1 and lines[0].startswith('RESULT ')
    return json.loads(lines[0].removeprefix('RESULT '))


def euclidean_roots(h):
    output = set()
    for r in range(1,isqrt(h)+1):
        s = isqrt(h-r*r)
        if 0 < s < r and r*r+s*s == h and gcd(r,s) == 1:
            output.add(Triple(r*r-s*s,2*r*s,r,s))
    return output


def replay(s, record):
    a,b,H = record['first']
    c,d,K = record['second']
    (r,t),(u,w) = record['gaussian']
    p,q = Triple(a,b,r,t), Triple(d,c,u,w)
    assert p in euclidean_roots(H) and q in euclidean_roots(K)
    computed = certificate(s,record['m'],record['n'],p,q)
    expected = record.copy()
    for field in ('J', 'full_board_checks'):
        if field not in expected:
            expected[field] = computed[field]
    assert json.dumps(computed, sort_keys=True) == json.dumps(expected, sort_keys=True)
    for row, labels in zip(record['grid'],record['roots']):
        for value, label in zip(row,labels):
            raw = isqrt(value)
            assert (raw if raw*raw == value else None) == label
    assert H*K == record['root']**2 and gcd(H,K) == s
    return computed


def summarise(s, start, names):
    counts = Counter()
    scores = Counter()
    best = None
    rank = None
    lower = start
    for name in names:
        row = read_chunk(name)
        assert row['s'] == s and row['m_min'] == lower and row['n_max'] == BOUND
        lower = row['m_max']+1
        counts.update(row['counts'])
        scores.update(row['scores'])
        local = row['best']
        local_rank = (-sum(r is not None for line in local['roots'] for r in line), local['root'])
        if rank is None or local_rank < rank:
            rank,best = local_rank,local
    assert lower == BOUND+1
    assert counts['raw'] == counts['common_prime_reject']+counts['eligible']
    assert counts['eligible'] == counts['degenerate']+sum(scores.values())
    checked = replay(s,best)
    print('TOTAL',json.dumps({'class':s,'m_min':start,'n_max':BOUND,'counts':counts,
                              'nondegenerate_pairs':sum(scores.values()),'histogram':scores,'replayed':checked}))


if __name__ == '__main__':
    rest = ('257_1024','1025_2048','2049_4096')
    summarise(73,2,[f'gaussian_pair_{x}.log' for x in ('2_256',)+rest])
    summarise(137,1,[f'gaussian_pair_137_{x}.log' for x in ('1_256',)+rest])
