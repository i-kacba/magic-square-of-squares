# Mass of cross pairings at "foreign" primes: primes dividing none of the nine cells and none of D, S, S-D, S+D
# (the steps of the four lines through the centre). Usage: python3 foreign.py records.jsonl
import json, sys, math
recs = [json.loads(l) for l in open(sys.argv[1])]
out = {True: [], False: []}; top = []
for r in recs:
    if r['kind'] != 'X' or not r['pos']: continue
    m, S, D = r['m'], r['S'], r['D']
    vals = [m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)] + [D, S, S - D, S + D]
    fm = 0.0
    for p, (a, b) in r['loc'].items():
        p = int(p)
        if a != b and all(v % p for v in vals): fm += 0.25 * abs(a - b) * math.log(p)
    al = r['i'] == r['j']
    out[al].append(fm / r['L'])
    if not al: top.append((fm / r['L'], r))
for al in (True, False):
    v = sorted(out[al]); z = sum(1 for t in v if t == 0)
    print('%-11s pairs %5d  foreign mass = 0 in %5d   foreign/L quantiles .5 .9 max: %.3f %.3f %.3f'
          % ('aligned' if al else 'non-aligned', len(v), z, v[len(v) // 2], v[int(.9 * (len(v) - 1))], v[-1]))
top.sort(key=lambda t: -t[0])
for f, r in top[:4]:
    print('  foreign/L=%.3f  (m,S,D)=(%d,%d,%d) n=%d (i,j)=(%d,%d) <P,Q>/L=%.3f hP/L=%.3f hQ/L=%.3f mass primes=%s'
          % (f, r['m'], r['S'], r['D'], r['n'], r['i'], r['j'], r['two_pair'] / 2 / r['L'], r['hA'] / r['L'], r['hB'] / r['L'],
             {p: v for p, v in r['loc'].items() if v[0] != v[1]}))
