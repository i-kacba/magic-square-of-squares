import json, math, sys
from collections import defaultdict
O=json.load(open(sys.argv[1]))
T=lambda x: tuple(x) if isinstance(x,list) else x
print("two-support varying n, by (a,b) and labels: N, min/median/max K_D/L, nu^2*median")
g=defaultdict(list)
for o in O:
    if o['source']=='two-support varying n': g[(T(o['ab']),T(o['labels']))].append(o)
for k in sorted(g, key=str):
    v=sorted(x['KD_L'] for x in g[k]); nu=g[k][0]['nu']
    print(k, len(v), f"{v[0]:.4f} {v[len(v)//2]:.4f} {v[-1]:.4f}  nu^2*median={nu*nu*v[len(v)//2]:.3f}")
print("\ntwo-support fixed n by nu (labels (0,1)): N, median K_D/L, nu^2*median")
g=defaultdict(list)
for o in O:
    if o['source']=='two-support fixed n' and T(o['labels'])==(0,1): g[o['nu']].append(o['KD_L'])
for k in sorted(g): v=sorted(g[k]); print(k, len(v), f"{v[len(v)//2]:.4f}  {k*k*v[len(v)//2]:.3f}")
print("\ngeneric six: K_D - 0.5 log n (excess) quartiles")
ex=sorted(o['KD']-0.5*math.log(o['n']) for o in O if o['source']=='generic-six')
print(len(ex), [round(ex[i],3) for i in (0,len(ex)//4,len(ex)//2,3*len(ex)//4,-1)])
print("\nsmallest K_D/L, board-shaped, per source:")
for s in sorted({o['source'] for o in O}):
    L=sorted((o for o in O if o['source']==s and o['board_shaped']), key=lambda o:o['KD_L'])[:3]
    for o in L: print(' ', s, {k:o.get(k) for k in ('KD_L','KD','L','n','nu','ab','u','labels','coeff','mSD','rows','nsq','digits') if o.get(k) is not None})
