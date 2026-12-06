# Size statistics of cross pairings from analyze.py records (python3, no sage needed).
# Usage: python3 sizes.py records.jsonl [more.jsonl ...]
import json, sys, math
recs = []
for f in sys.argv[1:]: recs += [json.loads(l) for l in open(f)]
X = [r for r in recs if r['kind'] == 'X' and r['pos'] and r['L']]
al = [r for r in X if r['i'] == r['j']]; na = [r for r in X if r['i'] != r['j']]
print('positive cross pairs: aligned %d, non-aligned %d' % (len(al), len(na)))
def q(v, ps=(0, .5, .9, 1)):
    v = sorted(v); return ' '.join('%.3f' % v[min(len(v) - 1, int(p * (len(v) - 1)))] for p in ps)
# 1. exactness of the aligned identity in total (all primes incl. 2)
print('aligned: max |finmass - Kx| =', max(abs(r['finmass'] - r['Kx']) for r in al))
# 2. aligned bound |<P_i,Q_i>| <= (Kx + realcap + log2/6)/2
bad = [r for r in al if 'realcap' in r and abs(r['two_pair']) / 2 > (r['Kx'] + r['realcap'] + math.log(2) / 6) / 2 + 1e-9]
print('aligned bound |<P,Q>| <= (Kx + realcap + log2/6)/2 violated:', len(bad), 'of', sum('realcap' in r for r in al))
# 3. masses in units of L = log e (L = (1/2) log m)
print('finite mass / L      quantiles 0,.5,.9,max   aligned: %s   non-aligned: %s' %
      (q([r['finmass'] / r['L'] for r in al]), q([r['finmass'] / r['L'] for r in na])))
print('|<P,Q>| / L                                  aligned: %s   non-aligned: %s' %
      (q([abs(r['two_pair']) / 2 / r['L'] for r in al]), q([abs(r['two_pair']) / 2 / r['L'] for r in na])))
print('|cos| = |<P,Q>|/sqrt(hP hQ)                  aligned: %s   non-aligned: %s' %
      (q([abs(r['two_pair']) / 2 / math.sqrt(r['hA'] * r['hB']) for r in al]),
       q([abs(r['two_pair']) / 2 / math.sqrt(r['hA'] * r['hB']) for r in na])))
print('non-aligned: finmass / ((1/2) log|Delta_ij|)   %s' % q([r['finmass'] / (0.5 * r['logDelta']) for r in na]))
print('aligned:     Kx / ((1/2) log|S-D|)             %s' % q([r['Kx'] / (0.5 * r['logSmD']) for r in al]))
print('ratio  sum|A_v| / sqrt(hP hQ) (Cauchy-Schwarz scale, finite+real):  aligned %s  non-aligned %s' %
      (q([(r['finmass'] + abs(r['Ainf'])) / 2 / math.sqrt(r['hA'] * r['hB']) for r in al]),
       q([(r['finmass'] + abs(r['Ainf'])) / 2 / math.sqrt(r['hA'] * r['hB']) for r in na])))
# extremal examples
print('\nnon-aligned, largest |cos|:')
for r in sorted(na, key=lambda r: -abs(r['two_pair']) / 2 / math.sqrt(r['hA'] * r['hB']))[:5]:
    print('  m=%d S=%d D=%d n=%d (i,j)=(%d,%d) <P,Q>=%.4f hP=%.4f hQ=%.4f L=%.3f finmass=%.3f'
          % (r['m'], r['S'], r['D'], r['n'], r['i'], r['j'], r['two_pair'] / 2, r['hA'], r['hB'], r['L'], r['finmass']))
print('non-aligned, largest finite mass / L:')
for r in sorted(na, key=lambda r: -r['finmass'] / r['L'])[:5]:
    print('  m=%d S=%d D=%d n=%d (i,j)=(%d,%d) finmass/L=%.3f <P,Q>/L=%.3f loc=%s'
          % (r['m'], r['S'], r['D'], r['n'], r['i'], r['j'], r['finmass'] / r['L'], r['two_pair'] / 2 / r['L'],
             {p: v for p, v in r['loc'].items() if v[0] != v[1]}))
print('aligned, largest |cos|:')
for r in sorted(al, key=lambda r: -abs(r['two_pair']) / 2 / math.sqrt(r['hA'] * r['hB']))[:5]:
    print('  m=%d S=%d D=%d n=%d i=%d <P,Q>=%.4f hP=%.4f hQ=%.4f Kx=%.4f'
          % (r['m'], r['S'], r['D'], r['n'], r['i'], r['two_pair'] / 2, r['hA'], r['hB'], r['Kx']))
