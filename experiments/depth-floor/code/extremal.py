# explicit small members of the E_4896 family and K-values, for the report tables
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from sage.all import EllipticCurve, QQ
E = EllipticCurve(QQ, [-4896**2, 0]); P = E(145**2, 127*145*161)
for q in (2, 3, 4, 5, 7, 25):
    X = (q*P)[0]; a, b = X.numerator().sqrt(), X.denominator().sqrt()
    m, D, S = 145**2*b**2, 4896*b**2, a**2 - 145**2*b**2
    qd = KD_exact(int(m), int(S), int(D)); qs = KD_exact(int(m), int(D), int(S))
    print(f"q={q}: e=145*b, b={b if len(str(b))<40 else str(len(str(b)))+' digits'}, a={a if len(str(a))<40 else str(len(str(a)))+' digits'}; "
          f"D/lcm g_i={qd}; K_D/L={0.5*lg(qd)/(0.5*lg(m)):.6f}; K_S/L={0.5*lg(qs)/(0.5*lg(m)):.4f}; S>0: {S>0}; board-shaped: {board_shaped(int(m),int(S),int(D))}")
