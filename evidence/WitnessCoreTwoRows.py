"""Exact reconstruction from two canonical residual rows."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm

# CubeCoreBoard.position, written in the physical row-major index.
POSITIONS = ((1,8,3),(6,4,2),(5,0,7))
LINES = ((0,1,2),(3,4,5),(6,7,8),(0,3,6),(1,4,7),(2,5,8),(0,4,8),(2,4,6))
MODULUS = 576


def square_root(n):
    if n <= 0:
        return None
    r = isqrt(n)
    return r if r*r == n else None


def physical(arithmetic):
    board = [0]*9
    for row, positions in zip(arithmetic, POSITIONS):
        for value, j in zip(row, positions):
            board[j] = value
    return tuple(board)


def contents(rows):
    row_gcd = tuple(gcd(*row) for row in rows)
    col_gcd = tuple(gcd(*col) for col in zip(*rows))
    return row_gcd, col_gcd


def core(rows):
    d, e = contents(rows)
    out = []
    for i, row in enumerate(rows):
        reduced = []
        for j, value in enumerate(row):
            q, r = divmod(value, d[i]*e[j])
            if r:
                return None
            reduced.append(q)
        out.append(tuple(reduced))
    return tuple(out)


def column_weights(k0, k1, k2):
    divisor = gcd(k0,k1,k2)
    a0,a1,a2 = k0//divisor,k1//divisor,k2//divisor
    if a1%2:
        return None
    e0 = square_root(a0)
    if e0 is None:
        return None
    e1,e2 = square_root(a1//2),square_root(a2)
    return (e0,e1,e2) if e1 is not None and e2 is not None else None


def reconstruct(c0, c1, stats, cols=None):
    """Return all reconstructed values once both input rows have exact lifts."""
    x0,x1,x2 = (z*z for z in c0)
    y0,y1,y2 = (z*z for z in c1)
    if cols is None:
        k0,k1,k2 = x1*y2-x2*y1, x2*y0-x0*y2, x0*y1-x1*y0
        if not (k0>0 and k1<0 and k2>0 or k0<0 and k1>0 and k2<0):
            stats["rank or signs"] += 1
            return None
        cols = column_weights(abs(k0),abs(k1),abs(k2))
        if cols is None:
            stats["column square vector"] += 1
            return None
    if any(gcd(e,6)!=1 for e in cols):
        stats["column content at 2 or 3"] += 1
        return None
    a0,a1,a2 = (e*e for e in cols)
    assert a0*x0-2*a1*x1+a2*x2 == a0*y0-2*a1*y1+a2*y2 == 0
    B0,B1 = a1*x1-a0*x0, a1*y1-a0*y0
    if not B0 or not B1 or (B0>0)!=(B1>0):
        stats["zero or opposite steps"] += 1
        return None
    g = gcd(B0,B1)
    d0,d1 = square_root(abs(B1)//g),square_root(abs(B0)//g)
    if d0 is None or d1 is None or gcd(d0*d1,6)!=1:
        stats["row-content ratio"] += 1
        return None
    h0 = tuple(d0*e*x for e,x in zip(cols,c0))
    h1 = tuple(d1*e*x for e,x in zip(cols,c1))
    row0,row1 = tuple(x*x for x in h0),tuple(x*x for x in h1)
    vertical = row1[0]-row0[0]
    if not vertical:
        stats["zero vertical step"] += 1
        return None
    assert vertical == row1[1]-row0[1] == row1[2]-row0[2]
    stats["two rows reconstructed"] += 1
    row2 = tuple(2*b-a for a,b in zip(row0,row1))
    return (h0,h1),(row0,row1,row2),cols,(d0,d1)


def verify(c0, c1, result, stats):
    if result is None:
        return None
    known, values, _, _ = result
    if min(values[2]) <= 0:
        stats["nonpositive third row"] += 1
        return None
    third = tuple(square_root(v) for v in values[2])
    n = sum(r is not None for r in third)
    stats[f"positive grid with {6+n} squares"] += 1
    if n != 3:
        return None
    roots = (*known,third)
    scale = gcd(*(x for row in roots for x in row))
    roots = tuple(tuple(x//scale for x in row) for row in roots)
    actual = core(roots)
    if actual is None or actual[:2] != (c0,c1):
        stats["canonical core mismatch"] += 1
        return None
    magic_roots = physical(roots)
    entries = tuple(r*r for r in magic_roots)
    total = 3*entries[4]
    sums = tuple(sum(entries[j] for j in line) for line in LINES)
    assert min(entries)>0 and gcd(*magic_roots)==1
    if len(set(entries))!=9 or sums!=(total,)*8:
        stats["illegal square board"] += 1
        return None
    stats["witnesses"] += 1
    return entries,magic_roots,actual,sums


def check(c0, c1, stats, *, show=False, cols=None):
    rec = reconstruct(c0,c1,stats,cols)
    wit = verify(c0,c1,rec,stats)
    if show:
        print("CORE",c0,c1,"RECONSTRUCTION",rec,"RESULTS",dict(stats),flush=True)
    if wit is not None:
        print("WITNESS entries",wit[0],"roots",wit[1],"core",wit[2],"sums",wit[3],flush=True)
        raise SystemExit(90)
    return rec


def buckets(cap):
    alphabet = tuple(x for x in range(1,cap+1) if gcd(x,6)==1)
    inv = {x: pow(x*x,-1,MODULUS) for x in alphabet}
    groups = defaultdict(list)
    for x in alphabet:
        for y in alphabet:
            if gcd(x,y)==1:
                groups[x*x*inv[y]%MODULUS].append((x,y))
    return alphabet, sorted(groups.items())


def compatible_columns(pairs):
    """Each three-clique gives rowwise coprimality in sorted ratio order."""
    adjacency, minors = [], []
    for i,(x,y) in enumerate(pairs):
        hits = 0
        row = [0]*len(pairs)
        for j in range(i+1,len(pairs)):
            a,b = pairs[j]
            if gcd(x,a)==gcd(y,b)==1:
                hits |= 1<<j
                k = (a*y)**2-(x*b)**2
                assert k>0 and k%MODULUS==0
                row[j] = k//MODULUS
        adjacency.append(hits)
        minors.append(row)
    return adjacency,minors


def scan(cap, start, stop):
    alphabet, groups = buckets(cap)
    assert 0<=start<=stop<=len(groups)
    total = Counter()
    print("SCOPE",cap,"alphabet",len(alphabet),"buckets",len(groups),"indices",start,stop,flush=True)
    for key, pairs in groups[start:stop]:
        pairs.sort(key=lambda col: Fraction(*col))
        adjacency, minors = compatible_columns(pairs)
        counts = Counter()
        for i,(x0,y0) in enumerate(pairs):
            js = adjacency[i]
            while js:
                bit = js & -js
                js ^= bit
                j = bit.bit_length()-1
                x1,y1 = pairs[j]
                ks = js & adjacency[j]
                tested = ks.bit_count()
                counts["triplets tested"] += tested
                rejected = tested
                while ks:
                    bit = ks & -ks
                    ks ^= bit
                    k = bit.bit_length()-1
                    cols = column_weights(minors[j][k],minors[i][k],minors[i][j])
                    if cols is None:
                        continue
                    rejected -= 1
                    x2,y2 = pairs[k]
                    c0,c1 = (x0,x1,x2),(y0,y1,y2)
                    rec = check(c0,c1,counts,cols=cols)
                    if rec is not None:
                        print("SCANNED RECONSTRUCTION",c0,c1,rec,flush=True)
                counts["column square vector"] += rejected
        total.update(counts)
        print("BUCKET",key,"column pairs",len(pairs),dict(counts),flush=True)
    print("SLICE TOTAL",dict(total),flush=True)


def square_class(n):
    from sympy import factorint

    base,factor = 1,1
    for prime,count in factorint(n).items():
        base *= int(prime)**(count%2)
        factor *= int(prime)**(count//2)
    return base,factor


def primitive_progressions(bound, max_middle=None):
    classes = [(1,1)] + [square_class(k) for k in range(1,2*bound+1)]
    groups = defaultdict(list)
    for m in range(2,bound+1):
        ymax = m-1 if max_middle is None else min(m-1,isqrt(max_middle-m*m))
        bm,sm = classes[m]
        for n in range(1+(m%2==1),ymax+1,2):
            if gcd(m,n)!=1:
                continue
            a,b = m*m-n*n,2*m*n
            roots = (abs(a-b),m*m+n*n,a+b)
            # m, n, m-n and m+n are pairwise coprime. The factor 4 is a square.
            bn,sn = classes[n]
            bp,sp = classes[m+n]
            bd,sd = classes[m-n]
            groups[bm*bn*bp*bd].append((roots,2*sm*sn*sp*sd,(m,n)))
    return groups


def from_progressions(bound, *, control=False, core_cap=None):
    max_middle = core_cap**3//24 if core_cap is not None else None
    groups = primitive_progressions(bound,max_middle)
    stats = Counter()
    minimum, nonunit = None, None
    for group in groups.values():
        for (u,s,uv),(v,t,vv) in combinations(group,2):
            stats["pairs in same square class"] += 1
            scale = lcm(s,t)
            r0 = tuple(x*(scale//s) for x in u)
            r1 = tuple(x*(scale//t) for x in v)
            if any(gcd(x,6)!=1 for x in (*r0,*r1)):
                continue
            stats["scaled pairs coprime to 6"] += 1
            for r0,r1 in ((r0,r1),(r1,r0)):
                c0,c1 = core((r0,r1))
                if core_cap is not None:
                    if max(*c0,*c1)>core_cap:
                        continue
                    if c0[0]*c1[2] > c0[2]*c1[0]:
                        c0,c1 = c0[::-1],c1[::-1]
                        r0,r1 = r0[::-1],r1[::-1]
                got = check(c0,c1,stats)
                assert got is not None and got[0] == (r0,r1)
                if core_cap is not None:
                    print("RECYCLED RECONSTRUCTION",c0,c1,got,flush=True)
                if min(got[1][2])>0:
                    current = (max(*c0,*c1),r1[1],uv,vv,c0,c1,got)
                    if minimum is None or current<minimum:
                        minimum = current
                    if got[2]!=(1,1,1) and got[3]!=(1,1):
                        if nonunit is None or current<nonunit:
                            nonunit = current
    print("AP REUSE",bound,"core cap",core_cap,"middle cap",max_middle,
          "primitive triples",sum(map(len,groups.values())),dict(stats),
          "minimum positive core",minimum,"nonunit axes",nonunit,flush=True)
    if control:
        assert minimum is not None and nonunit is not None


def controls():
    from_progressions(40,control=True)
    stats = Counter()
    assert check((1,5,7),(1,5,7),stats,show=True) is None
    assert stats=={"rank or signs":1}
    stats = Counter()
    assert check((1,1,5),(1,7,1),stats,show=True) is None
    assert stats=={"rank or signs":1}
    h = ((7,7,7),(13,13,13))
    repeated = (h,((49,49,49),(169,169,169),(289,289,289)),(1,1,1),(7,13))
    for c1,reason in (((1,1,1),"illegal square board"),((1,5,7),"canonical core mismatch")):
        stats = Counter()
        assert verify((1,1,1),c1,repeated,stats) is None
        assert stats=={"positive grid with 9 squares":1,reason:1}
        print("FINAL GUARD CONTROL",c1,dict(stats),flush=True)


if __name__=="__main__":
    from sys import argv

    command,*args = argv[1:]
    if command=="scan":
        n,start,stop = map(int,args)
        scan(n,start,stop)
    elif command=="triples":
        from_progressions(int(args[0]))
    elif command=="control":
        controls()
    elif command=="recycle":
        cap = int(args[0])
        from_progressions(isqrt(cap**3//24),core_cap=cap)
    elif command=="solve":
        if len(args)!=6:
            raise SystemExit("solve needs six positive core entries in row-major order")
        values = tuple(map(int,args))
        if min(values)<=0 or any(gcd(x,6)!=1 for x in values):
            raise SystemExit("core entries must be positive and coprime to 6")
        check(values[:3],values[3:],Counter(),show=True)
    else:
        raise SystemExit("expected scan, triples, recycle, control or solve")
