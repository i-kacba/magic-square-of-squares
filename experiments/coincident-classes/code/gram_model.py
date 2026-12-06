# A 6x6 Gram (units of L = log e, e large so additive constants are negligible) with axis ranks (3,3) and
# merged rank 4 that satisfies every inequality available to the method:
#   THEOREM.md (1) on each axis with K_D = K_S = 0.5:  K <= h_i < 1, trace > 2 + K, |same-axis| <= K/2 + 1/8;
#   the aligned identity bound |<P_i,Q_i>| <= K_x/2 + (real cap)/2  (here the aligned entries are 0);
#   non-aligned entries: only Cauchy-Schwarz.
import numpy as np
h = 0.9; c, s = 0.95, np.sqrt(1 - 0.95 ** 2)
e = np.eye(4); r = np.sqrt(h)
P = [r * e[0], r * e[1], r * e[2]]                                   # P_-1, P_0, P_1
Q = [r * (c * e[1] + s * e[3]), r * (c * e[0] - s * e[3]), r * e[3]]  # Q_-1, Q_0, Q_1
V = np.array(P + Q); G = V @ V.T
np.set_printoptions(precision=3, suppress=True)
print(G)
print('rank G =', np.linalg.matrix_rank(G), ' rank G_D =', np.linalg.matrix_rank(G[:3, :3]), ' rank G_S =', np.linalg.matrix_rank(G[3:, 3:]))
K = 0.5
same = max(abs(G[a, b]) for blk in ((0, 3), (3, 6)) for a in range(*blk) for b in range(*blk) if a < b)
print('diag in [K,1):', all(K <= G[k, k] < 1 for k in range(6)), ' traces > 2+K:', G[:3, :3].trace() > 2 + K, G[3:, 3:].trace() > 2 + K,
      ' max |same-axis| = %.3f <= %.3f' % (same, K / 2 + 1 / 8), ' aligned entries:', [round(G[k, 3 + k], 3) for k in range(3)])
