#!/usr/bin/env python3
"""Corestricted quadratic symbols on the primitive signed board cover."""
import argparse
import gzip
import itertools
import math
from pathlib import Path
import pickle
import random
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "symbols"))
import hilbert_laws2 as H
import sampler as hl4
from hilbert_laws import Span as ParentSpan, row_from_bilinear, row_real
from fields import C, I, Q, R, PrecisionError, tame_bits, upper, val_unit

TYPES = ("00000000", "00010111", "00100110", "00110001", "10000101",
         "10010010", "10100011", "10110100")
FIELDS = (Q, I, R, C)
I_CONST = ((0, 1), (1, -1))  # 3 is rational and already present.
R_CONST = ((1, 1), (0, 1))
C_CONST = ((0, 1, 0, 0), (1, -1, 0, 0), (1, 1, 0, 1), (1, -1, 0, -1))


def line_values(roots, lines):
    zi, hr = [], []
    for a, b, c in lines:
        x, w, y = roots[a], roots[b], roots[c]
        g = 2*w+x+y
        dx = x-y
        zi.extend(((g, -dx), (g, dx)))
        hr.extend(((g+dx, dx), (g+dx, -dx), (g-dx, -dx), (g-dx, dx)))
    return zi, hr


def generators(rationals, roots, lines):
    zi, hr = line_values(roots, lines)
    ir = I_CONST + tuple(zi)
    re = R_CONST + tuple(hr)
    lift_i = [(a, 0, b, 0) for a, b in ir]
    lift_r = [(a, b, 0, -b) for a, b in re]
    return ([(v,) for v in rationals],
            [I.rat(v) for v in rationals] + list(ir),
            [R.rat(v) for v in rationals] + list(re),
            [C.rat(v) for v in rationals] + lift_i + lift_r + list(C_CONST))


def coordinate_row(field, vals, p, k, nr, pr=None):
    n = len(vals)
    upper_mask = upper(n, nr)
    if p == 2:
        field.initialize()
        masks = [0]*len(field.matrix)
        partners = [0]*n
        for j, a in enumerate(vals):
            c = field.classify(a, k)
            partners[j] = field.partners[c]
            while c:
                b = c & -c
                masks[b.bit_length()-1] |= 1 << j
                c ^= b
        row = 0
        for j, c in enumerate(partners):
            a = 0
            while c:
                b = c & -c
                a ^= masks[b.bit_length()-1]
                c ^= b
            row |= (a & upper_mask[j]) << (j*n)
        return row
    if p == 0:
        row = 0
        for signs in zip(*(field.signs(v) for v in vals)):
            neg = sum(bit << j for j, bit in enumerate(signs))
            row ^= row_real(n, neg, upper_mask)
        return row
    row = 0
    for A, X, s in tame_bits(field, vals, p, k, pr):
        if A:
            row ^= row_from_bilinear(n, A, X, s, upper_mask)
    return row


class Layout:
    def __init__(self, nr, lines):
        lengths = (nr, nr+2+2*len(lines), nr+2+4*len(lines), nr+8+6*len(lines))
        self.nr = nr
        self.offset = tuple(itertools.accumulate((0,) + tuple(n*n for n in lengths)))
        q, i, r, all_k = self.offset[1:]
        self.masks = ((1 << q)-1, (1 << i)-1, ((1 << r)-(1 << i)) | ((1 << q)-1), (1 << all_k)-1)

    def combine(self, groups, p, k, pr=None):
        row = 0
        for j, (field, vals) in enumerate(zip(FIELDS, groups)):
            row |= coordinate_row(field, vals, p, k, self.nr if j else 0, pr) << self.offset[j]
        return row


MAIN = Layout(H.NGEN, H.PROG)


class Span(ParentSpan):
    def __init__(self):
        super().__init__()
        self.pivot_mask = 0

    def add(self, v):
        v = self.reduce(v)
        if not v:
            return False
        j = v.bit_length()-1
        self.piv[j] = v
        self.pivot_mask |= 1 << j
        return True

    def nf(self, v):
        while bits := v & self.pivot_mask:
            v ^= self.piv[bits.bit_length()-1]
        return v


def board_row(roots, rho, p, k, pr=None):
    return MAIN.combine(generators(H.gen_values(roots, rho), roots, H.PROG), p, k, pr)


def parent_make_row(pr, sr, rho, prec, rng):
    # The parent returns precision for roots; a high-valuation rho may
    # have fewer known digits after applying Hensel to g.
    k = min(prec, prec+3-max(val_unit(r, pr.p)[0] for r in rho))
    if k <= 0:
        return None
    roots = dict(zip(H.CELLS, sr))
    rho = [r if rng.getrandbits(1) else -r for r in rho]
    try:
        return board_row(roots, rho, pr.p, k, pr)
    except PrecisionError:
        return None


class LiftPrime(hl4.Prime):
    def __init__(self, p, k):
        super().__init__(p, k+4)


def sample(tstr, out, primes, seed, cap1, lifts2):
    hl4.make_row = parent_make_row
    hl4.Prime = LiftPrime
    tbits = tuple(map(int, tstr))
    rng = random.Random(seed)
    W = Span()
    stats = {}
    start = time.monotonic()
    for p in primes:
        before = W.rank()
        hl4.sample_prime(p, tbits, rng, W, stats, cap1=cap1, lifts2=lifts2)
        print(f"{tstr} p={p} mod48={p%48} W={before}->{W.rank()} elapsed={time.monotonic()-start:.1f}", flush=True)
    with open(out, "wb") as fh:
        pickle.dump({"type": tstr, "basis": list(W.piv.values()), "stats": stats, "primes": primes}, fh)


def real_rows():
    # 16 chambers cut out by the eight collision lines. Midpoints of
    # adjacent rays have exact rational (a,b), with (m,a,b) in positivity.
    rays = {(b, -a) for _, a, b in hl4.LINE_FORMS} | {(-b, a) for _, a, b in hl4.LINE_FORMS}
    rays = sorted(rays, key=lambda ray: math.atan2(ray[1], ray[0]))
    for (a0,b0), (a1,b1) in zip(rays, rays[1:]+rays[:1]):
        a, b = a0+a1, b0+b1
        # The strictly increasing map sqrt preserves differences' signs.
        roots = {(i,j): 100+i*a+j*b for i,j in H.CELLS}
        yield board_row(roots, [1]*8, 0, 1), (a,b)


def local_rows(tstr, n2, n3, sign_count, seed):
    t = tuple(map(int, tstr))
    rng = random.Random(seed)
    for p, boards in ((2, ((r,s,info,k) for r,s,tb,info,k in H.dyadic_boards(n2,rng) if tb==t)),
                      (3, H.triadic_boards(n3,rng,t))):
        for r, s, info, k in boards:
            k = min(k, k + (9 if p == 2 else 8) - max(val_unit(x,p)[0] for x in s))
            for _ in range(sign_count):
                signed = [x if rng.getrandbits(1) else -x for x in s]
                try:
                    row = board_row(r,signed,p,k)
                except PrecisionError:
                    continue
                yield p, row, (info, tuple(x > 0 for x in signed))
    for row, info in real_rows():
        yield 0, row, info


def build_locals(tstr, out, n2, n3, sign_count, seed):
    seen = {p: {} for p in (2,3,0)}
    for p, row, info in local_rows(tstr, n2, n3, sign_count, seed):
        seen[p].setdefault(row, info)
    print(f"{tstr} distinct local rows before reduction: {tuple(len(a) for a in seen.values())}", flush=True)
    with open(out, "wb") as fh:
        pickle.dump({"type": tstr, "locals": seen, "n2":n2, "n3":n3, "signs":sign_count, "seed":seed}, fh)


def summarize(tstr, localfile, files):
    opener = gzip.open if str(localfile).endswith(".gz") else open
    with opener(localfile, "rb") as fh:
        localdata = pickle.load(fh)
    assert localdata["type"] == tstr
    basis_type = localdata.get("basis_type",tstr)
    spans = [Span() for _ in MAIN.masks]
    allp = set()
    stats = {}
    for fname in files:
        with open(fname, "rb") as fh:
            data = pickle.load(fh)
        assert data["type"] == basis_type
        allp.update(data["primes"])
        for k, v in data["stats"].items():
            stats[k] = stats.get(k, 0) + v
        for row in data["basis"]:
            for span, mask in zip(spans, MAIN.masks):
                span.add(row & mask)
    rows = localdata["locals"]
    print(f"{tstr}: {len(allp)} primes (max {max(allp)}), classes mod48={sorted({p%48 for p in allp})}")
    print("codimension 1 hits:", [sum(v for k,v in stats.items() if k[:2]==("c1",i))
                                   for i in range(len(hl4.FORMS))])
    print("codimension 2 pairs hit:", sum(k[0]=="c2" for k in stats))
    for name, span, mask in zip(("Q","Q+i","Q+sqrt2","all"),spans,MAIN.masks):
        sets = {}
        for p, originals in rows.items():
            dest = {}
            for row, info in originals.items():
                dest.setdefault(span.nf(row & mask), info)
            sets[p] = dest
        a2,a3,ai = (sets[p] for p in (2,3,0))
        hits = 0
        example = None
        for b in a3:
            for c in ai:
                if b ^ c in a2:
                    hits += 1
                    if example is None:
                        example = (a2[b^c],a3[b],ai[c])
        verdict = "COMPATIBLE" if hits else "NO SAMPLED TRIPLE"
        print(f"{tstr} {name:7} {span.rank():4} {len(a2):6} {len(a3):6} {len(ai):3} {hits:7} {verdict}")
        if example:
            print("  (2,3,real) example", example)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sp = parser.add_subparsers(dest="cmd", required=True)
    for name in ("sample","locals","test"):
        sub = sp.add_parser(name)
        sub.add_argument("type", choices=TYPES)
        sub.add_argument("file")
        if name == "sample":
            sub.add_argument("primes", type=int, nargs="+")
            sub.add_argument("--seed",type=int,default=144)
            sub.add_argument("--cap1",type=int,default=10)
            sub.add_argument("--lifts2",type=int,default=4)
        elif name == "locals":
            sub.add_argument("--n2",type=int,default=160)
            sub.add_argument("--n3",type=int,default=120)
            sub.add_argument("--signs",type=int,default=2)
            sub.add_argument("--seed",type=int,default=74)
        else:
            sub.add_argument("bases",nargs="+")
    a = parser.parse_args()
    if a.cmd == "sample":
        sample(a.type,a.file,a.primes,a.seed,a.cap1,a.lifts2)
    elif a.cmd == "locals":
        build_locals(a.type,a.file,a.n2,a.n3,a.signs,a.seed)
    else:
        summarize(a.type,a.file,a.bases)
