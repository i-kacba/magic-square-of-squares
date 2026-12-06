# Control board over K = Q(sqrt17, sqrt321): (m,S,D) = (425,304,104). Each mark lies on one quadratic twist.
# D-axis rows i: (17,121,225), (321,425,529), (625,729,833); roots in Q, sqrt17, sqrt321.
# A mark (M, y) with y = sqrt(d)*z (d squarefree) is the rational point (d*M, d^2*z) on E_{dD}: y^2 = x^3 - (dD)^2 x.
from sage.all import *
def mark(M, D):
    A = M*(M*M - D*D); d = ZZ(A).squarefree_part(); z = (QQ(A)/d).sqrt()
    return d, (d*M, d*d*z)
for (name, step, mids) in (("D-axis (step 104)", 104, (121, 425, 729)), ("S-axis (step 304)", 304, (321, 425, 529))):
    pts = [mark(M, step) for M in mids]
    print(name, "twist classes of the three marks:", [p[0] for p in pts])
    by = {}
    for i, (d, P) in enumerate(pts): by.setdefault(d, []).append((i - 1, P))
    for d, L in by.items():
        E = EllipticCurve(QQ, [-(d*step)**2, 0]); Ps = [E(P) for _, P in L]
        r = E.rank(only_use_mwrank=False) if True else None
        G = matrix(RR, len(Ps), len(Ps), lambda a, b: (Ps[a] + Ps[b]).height()/2 - Ps[a].height()/2 - Ps[b].height()/2 if a != b else Ps[a].height()) if Ps else None
        print(f"  twist d={d}: marks {[i for i,_ in L]}, rank E_(dD)(Q) = {r}, Gram (PARI/Sage normalisation) =\n{G}\n  det = {G.det() if G is not None else None}")
