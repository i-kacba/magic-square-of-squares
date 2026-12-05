#!/usr/bin/env python3
"""Representative point sets for REPORT.md §7.3 (type-0 twist), with automatic Galois conjugates.
Prints lines 'NAME pt1 pt2 ...' for runq.py."""
R = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
LINES = []
for j in (-1, 0, 1): LINES.append(((0, j), (-1, j), (1, j)))
for i in (-1, 0, 1): LINES.append(((i, 0), (i, -1), (i, 1)))
LINES += [((0, 0), (-1, -1), (1, 1)), ((0, 0), (-1, 1), (1, -1))]
CLS = {4: "1", -4: "-1", 2: "2", -2: "-2"}

def eta_of(s):
    return dict(zip(R, [1 if c == "+" else -1 for c in s]))

def consts(eta):
    out = []
    for (w, x, y) in LINES:
        g0 = 2 * eta[w] + eta[x] + eta[y]; h0 = 2 * eta[w] - eta[x] - eta[y]
        out.append(g0 if g0 != 0 else h0)
    return out

def conj(etas, sheet):
    cl = [CLS[c] for c in consts(eta_of(etas))]
    base = cl[1]
    flips = [cl[L] != base for L in range(8)]
    if len(set(cl)) > 2:
        raise ValueError("biquadratic")
    if not any(flips):
        return None
    return "".join(("-" if c == "+" else "+") if f else c for c, f in zip(sheet, flips))

def pt(etas, sheet="++++++++"):
    return f"{etas}:{sheet}"

def withconj(etas, sheet="++++++++"):
    c = conj(etas, sheet)
    return [pt(etas, sheet)] + ([pt(etas, c)] if c else [])

P0 = pt("+++++++++")
SETS = {
    "p_only": [P0],
    # l=5 rational: deck translates of p (same V-point) and the corners-minus V-point
    "deck_r0": [P0, pt("+++++++++", "+-++++++")],      # on C_a with p
    "deck_rm1": [P0, pt("+++++++++", "-+++++++")],     # on C_a with p
    "deck_d1": [P0, pt("+++++++++", "++++++-+")],      # on neither
    "deck_d1d2": [P0, pt("+++++++++", "++++++--")],
    "deck_r0c0": [P0, pt("+++++++++", "+-++-+++")],
    "cm": [P0, pt("-+-+++-+-")],
    "cm_s0": [P0, pt("-+-+++-+-", "-+++++++")],
    "cm_s6": [P0, pt("-+-+++-+-", "++++++-+")],
    # l=5 over Q(i): q and its conjugate
    "qi_beta": [P0] + withconj("+++-+-+++"),
    "qi_alpha": [P0] + withconj("+-+++++-+"),
    "qi_ab": [P0] + withconj("+-+-+-+-+"),
    # l=3 over Q(sqrt-2)
    "q3": [P0] + withconj("+---+---+"),
    # combinations: {7,5,3}: rational 5-lift + 3-adic pair ; worst: 5-adic pair + 3-adic pair
    "c753_rat": [P0, pt("-+-+++-+-")] + withconj("+---+---+"),
    "c753_worst": [P0] + withconj("+++-+-+++") + withconj("+---+---+"),
    # {7,5,3,2}: add a rational 2-adic lift (deck translate on neither conic)
    "c7532_worst": [P0] + withconj("+++-+-+++") + withconj("+---+---+") + [pt("+++++++++", "++++++-+")],
    # the sets q3, c753_rat, c753_worst, c7532_worst use a 3-adic Q(sqrt-2) pair, which the common 2,3
    # orientation excludes for eight-primitive boards; the admissible versions are:
    "adm753": [P0] + withconj("+++-+-+++") + [pt("-+-+++-+-")],
    "adm7532": [P0] + withconj("+++-+-+++") + [pt("-+-+++-+-"), pt("-+-+++-+-", "++++++-+")],
    # two-point systems of the non-trivial twists: p and its Q(sqrt2)-conjugate (spins flipped on A)
    "twist_star_c++": [P0, pt("+++++++++", "++-++--+")],
    "twist_star_c--": [P0, pt("+++++++++", "-++-++-+")],
    "twist_cut_cd": [P0, pt("+++++++++", "+++-+---")],
}
if __name__ == "__main__":
    for k, v in SETS.items():
        print(k, " ".join(v))
