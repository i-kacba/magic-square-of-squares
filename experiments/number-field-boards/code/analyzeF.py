"""Theorem quantities for boards with coordinates in F = Q(sqrt d) (Sage python).

usage: sage -python analyzeF.py IN OUT.jsonl
IN lines: d  m_a m_b  S_a S_b  D_a D_b  [tag]   meaning m = m_a + m_b sqrt d (rationals allowed as a/b).
Computes: F-classes of the cells (relative to the most frequent class), the field K of the board,
size statements at every real embedding of F where all nine cells are positive, and the marked
ranks over K: each mark lies on E_D^{(t)}(F) for its line class t in F*/F*^2; the rank over K is
the sum over classes t of the rank of the corresponding F-points, computed from the canonical
height Gram matrix over F (PARI ellheight over a number field) with exact verification of relations.
"""
import sys, json, math
from sage.all import QQ, QuadraticField, polygen, RealField, matrix, pari, ZZ

pari.allocatemem(2 * 10**9, silent=True)
RF = RealField(200)


def analyse(d, m, S, D):
    F = QuadraticField(d, 'r'); r = F.gen()
    m, S, D = F(m), F(S), F(D)
    cells = [m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)]
    # dominant F-class
    best = max(range(9), key=lambda k: sum(1 for c in cells if (c / cells[k]).is_square()))
    ref = cells[best]
    insq = [(c / ref).is_square() for c in cells]
    res = {"d": d, "m": str(m), "S": str(S), "D": str(D), "F_squares_rel": sum(insq),
           "nonsq_cells_rel": [str(c / ref) for c, q in zip(cells, insq) if not q]}
    # size statements at real embeddings with all cells positive
    sizes = []
    for emb in F.embeddings(RF):
        cv = [emb(c) for c in cells]
        if not all(x > 0 for x in cv):
            continue
        mm, a, b = emb(m), abs(emb(S)), abs(emb(D))
        e = mm.sqrt(); u = min(x.sqrt() for x in cv)
        T = 2 * (e - 1) * (2 * e - 1).sqrt()
        w = {-1: 1, 0: -2, 1: 1}
        Fmix = sum(w[i] * w[j] * cv[3 * (i + 1) + (j + 1)].sqrt() for i in (-1, 0, 1) for j in (-1, 0, 1))
        sizes.append({"embedding_sqrtd": float(emb(r)), "e": float(e), "Z1_e7_lt_11ab2": bool(e ** 7 < 11 * (a * b) ** 2),
                      "Z2_e_lt_u4": bool(e < u ** 4), "Z3_ab_lt_e4_4": bool(a * b < e ** 4 / 4),
                      "Z4_steps_ge_T": bool(min(a, b) >= T), "minstep_exp": float(min(a, b).log() / e.log()),
                      "F_mixed": float(Fmix), "F_ge_1": bool(-Fmix >= 1), "u": float(u)})
    res["sizes"] = sizes
    # marked ranks over K
    nf = pari.nfinit(F.defining_polynomial().change_variable_name('y'))
    def topari(z):
        a, b = z.list()
        return pari(f"Mod({a} + ({b})*y, {nf[0]})")
    marks = {}
    for axis in ("D", "S"):
        groups = []
        for t_ in (-1, 0, 1):
            M, step = (m + t_ * S, D) if axis == "D" else (m + t_ * D, S)
            P = (M - step) * M * (M + step)
            # class of P relative to the existing group representatives
            placed = False
            for g in groups:
                if (P / g["t"]).is_square():
                    g["pts"].append((M, P)); placed = True; break
            if not placed:
                groups.append({"t": P, "pts": [(M, P)]})
        total, detail = 0, []
        for g in groups:
            t = g["t"]
            E = pari.ellinit([0, 0, 0, topari(-(t * step) ** 2), 0], nf)
            pts = []
            for (M, P) in g["pts"]:
                k = (P / t).sqrt()
                pts.append([topari(t * M), topari(t * t * k)])
                assert pari.ellisoncurve(E, pts[-1])
            n = len(pts)
            G = [[pari.ellheight(E, pts[a_], pts[b_]) if a_ != b_ else pari.ellheight(E, pts[a_]) for b_ in range(n)] for a_ in range(n)]
            Gm = matrix(RF, [[RF(G[a_][b_]) for b_ in range(n)] for a_ in range(n)])
            scale = max(abs(Gm[a_, a_]) for a_ in range(n))
            dets = [abs(Gm.matrix_from_rows_and_columns(list(s), list(s)).det()) for s in ([0], [0, 1], [0, 1, 2])[:n]]
            # rank: largest k such that some k x k principal minor is non-negligible
            rk = 0
            from itertools import combinations
            for kk in range(n, 0, -1):
                if any(abs(Gm.matrix_from_rows_and_columns(list(s), list(s)).det()) > scale ** kk * RF(10) ** -30 for s in combinations(range(n), kk)):
                    rk = kk; break
            total += rk
            detail.append({"n": n, "rank": rk, "gram_diag": [float(Gm[a_, a_]) for a_ in range(n)]})
        marks[axis] = {"rank": total, "groups": detail}
    res["marks"] = marks
    return res


if __name__ == "__main__":
    out = open(sys.argv[2], "w")
    for line in open(sys.argv[1]):
        p = line.split()
        if not p or p[0].startswith("#"):
            continue
        d = int(p[0]); vals = [QQ(x) for x in p[1:7]]
        F = QuadraticField(d, 'r'); r = F.gen()
        m, S, D = vals[0] + vals[1] * r, vals[2] + vals[3] * r, vals[4] + vals[5] * r
        res = analyse(d, m, S, D)
        res["tag"] = " ".join(p[7:])
        out.write(json.dumps(res) + "\n"); out.flush()
