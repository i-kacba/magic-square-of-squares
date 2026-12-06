# Stratum census for the aligned identity (i = j): every local case of the proof must be populated.
# Usage: sage -python strata.py records.jsonl [...]
import sys, os, json, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *

def Ki(i): return [k for k in (i - 1, i, i + 1) if k != 2 * i]
cnt = collections.Counter(); mass = collections.Counter()
for f in sys.argv[1:]:
    for l in open(f):
        r = json.loads(l)
        if r['kind'] != 'X' or r['i'] != r['j']: continue
        m, S, D, i = r['m'], r['S'], r['D'], r['i']
        T = (S - D) // gcd(S, D); c = m + i * (S + D)
        ps = set(factor(D)) | set(factor(S)) | set(factor(S - D)) | set(factor(c)) | {int(p) for p in r['loc']}
        for p in ps:
            a, b = r['loc'].get(str(p), [0, 0]); o = abs(a - b)
            vD, vS, vT = vp(D, p), vp(S, p), vp(T, p)
            if p == 2:
                st = 'p=2, v2(D)=v2(S)' if vD == vS else 'p=2, v2(D)!=v2(S)'
            elif vD and vS:
                st = ('shared, equal val' if vD == vS else 'shared, unequal val') + (' [p|n]' if r['n'] % p == 0 else '')
            elif vD or vS:
                st = 'divides one step only'
            else:
                cont = [k for k in Ki(i) if (m + k * D) % p == 0]
                if vT and cont:
                    vc = vp(m + cont[0] * D, p)
                    st = 'p|T, content cell, v(cell)<v(T)' if vc < vT else 'p|T, content cell, v(cell)>=v(T)'
                elif vT and c % p == 0: st = 'p|T and p|crossing cell'
                elif vT: st = 'p|T, no content'
                elif c % p == 0: st = 'p|crossing cell, p∤T'
                else: st = 'other'
                if p == 3: st += ' [p=3]'
            cnt[st] += 1
            if o: mass[st] += 1
for k in sorted(cnt): print('%-45s incidences %6d   with nonzero mass %6d' % (k, cnt[k], mass[k]))
