"""Use the center roots of exact partial grids to select new inverse blocks."""

import ast
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, gcd, isqrt, lcm, prod
from pathlib import Path
import subprocess
import sys

from sympy import isprime

import double_seed as ds
from center_first import square_q
from exceptional_prime_recovery import LINES, board_from_corner
from exceptional_prime_power import all_blocks, prime_power
from extreme_prime_recovery import SIGNS, cross, exact_root, generators
from search import mul, powers


SOURCE_BITS = 144
FACTOR_TIMEOUT = 2
SINGLE_CAP = 8
LCM_CAP = 8
FULL_WORDS = 81
CONTROLLED_PAIRS = 31


@cache
def gaussian_generator(p):
    a = 2
    while pow(a,(p-1)//2,p) != p-1:
        a += 1
    x,y = p,pow(a,(p-1)//4,p)
    while y*y > p:
        x,y = y,x%y
    z = isqrt(p-y*y)
    assert z*z+y*y==p
    return tuple(sorted((z,y)))


def gaussian_quotient(a,b):
    x,y = mul(a,(b[0],-b[1]))
    norm = b[0]*b[0]+b[1]*b[1]
    return None if x%norm or y%norm else (x//norm,y//norm)


def roots_and_pairs(e,a,b):
    center = e*e
    return [(d,(exact_root(center+d),exact_root(center-d))) for d in (a,b,a+b,a-b)]


def center_factors(e):
    command = (f'f=factor({e}); for(i=1,matsize(f)[1],'
               'if(!isprime(f[i,1]),error("factor is composite")); print(f[i,1]," ",f[i,2]))\n')
    try:
        rows = subprocess.check_output(['gp','-fq'],input=command,text=True,timeout=FACTOR_TIMEOUT)
    except subprocess.TimeoutExpired:
        return None
    result = tuple(sorted(tuple(map(int,row.split())) for row in rows.splitlines()))
    assert prod(p**k for p,k in result)==e
    return result


def catalogue():
    seeds = [(ds.orbit(*ds.BRE),'Bremner'),*ds.catalogue()]
    counts = Counter()
    accepted = []
    for (a,b),source in seeds:
        assert ds.positive_distinct(a,b)
        values = (1,*ds.cells(a,b))
        square_values = [v for v in values if square_q(v)]
        score = len(square_values)
        assert score==(7 if source=='Bremner' else 6)
        e = lcm(*(ds.rational_root(v).denominator for v in square_values))
        counts[(source,'seeds')] += 1
        if any((v*e*e).denominator!=1 for v in values):
            counts[(source,'nonintegral_at_root_lcm')] += 1
            continue
        if e.bit_length()>SOURCE_BITS:
            counts[(source,'outside_bit_bound')] += 1
            continue
        factors = center_factors(e)
        if factors is None:
            counts[(source,'factorization_unresolved_in_range')] += 1
            continue
        if any(p%4!=1 for p,_ in factors):
            counts[(source,'nonsplit_factor')] += 1
            continue
        A,B = int(a*e*e),int(b*e*e)
        pairs = tuple((d,roots) for d,roots in roots_and_pairs(e,A,B) if all(roots))
        assert pairs
        counts[(source,'accepted')] += 1
        accepted.append((e,A,B,source,score,factors,pairs))
    print('CENSUS',dict(counts),flush=True)
    return sorted(accepted)


def block_size(block):
    return prod(p**k for p,k in block)


def word_count(block):
    return prod(2*k+1 for _,k in block)


@cache
def local_word(p,k,j):
    x,y = powers(gaussian_generator(p),4*abs(j))[-1]
    scale = p**(2*(k-abs(j)))
    return scale*x,scale*(-y if j<0 else y)


def vector_word(block,weights):
    z = (1,0)
    for (p,k),j in zip(block,weights):
        z = mul(z,local_word(p,k,j))
    return z


def known_weights(seed):
    _,_,_,_,_,block,pairs = seed
    result = []
    for d,(r,s) in pairs:
        z = ((r+s)//2,(r-s)//2)
        assert (r+s)%2==0 and 2*z[0]*z[1]==d
        w = z
        vector = []
        for p,k in block:
            x,y = gaussian_generator(p)
            exponents = []
            for h in ((x,y),(x,-y)):
                n = 0
                while (v:=gaussian_quotient(w,h)) is not None:
                    n += 1
                    w = v
                exponents.append(n)
            assert sum(exponents)==2*k
            vector.append(exponents[0]-k)
        assert w[0]*w[0]+w[1]*w[1]==1
        actual = vector_word(block,vector)
        square = mul(z,z)
        assert square==actual or square==(-actual[0],-actual[1])
        result.append(dict(zip((p for p,_ in block),vector)))
    return result


def source_rows():
    rows = Path('witness/seed_complement_census.log').read_text().splitlines()
    return [ast.literal_eval(row.removeprefix('SEED ')) for row in rows if row.startswith('SEED ')]


def qualifies(block,old):
    return block not in old and (len(block)>=5 or any(k>=4 for _,k in block))


def select(seeds):
    old = all_blocks()
    assert seeds[0][3]=='Bremner'
    options = []
    for i,seed in enumerate(seeds):
        for p,k in seed[5]:
            block = tuple((q,h) for q,h in seed[5] if q!=p)
            options.append((block,(i,p,k)))
    singles = {}
    for block,recipe in options:
        if qualifies(block,old):
            singles.setdefault(block,(recipe,))
    order = lambda block:(word_count(block),block_size(block))
    selected = [(block,singles[block]) for block in sorted(singles,key=order)[:SINGLE_CAP]]
    joins = {}
    for (a,A),(b,B) in combinations(options,2):
        if A[0]==B[0]:
            continue
        left,right = dict(a),dict(b)
        block = tuple((p,max(left.get(p,0),right.get(p,0))) for p in sorted(left.keys()|right.keys()))
        if block in (a,b) or block in singles or not qualifies(block,old):
            continue
        rank = (0 not in (A[0],B[0]),seeds[A[0]][3]==seeds[B[0]][3],A,B)
        if block not in joins or rank<joins[block][0]:
            joins[block] = (rank,(A,B))
    # Keep four Bremner joins if available, then four from the other seed pairs.
    for other in (False,True):
        pool = [block for block in joins if joins[block][0][0]==other]
        selected.extend((block,joins[block][1]) for block in sorted(pool,key=order)[:LCM_CAP//2])
    print('SELECTION',len(seeds),'single_options',len(singles),'LCM_options',len(joins),
          'chosen',len(selected),flush=True)
    return selected


def source_vectors(block,recipe,seeds):
    i,p,_ = recipe
    return {tuple(weights.get(r,0) if r!=p else 0 for r,_ in block)
            for weights in known_weights(seeds[i])}


def words_for(block,recipes,seeds):
    bounds = tuple(k for _,k in block)
    if word_count(block)<=FULL_WORDS:
        vectors = tuple(product(*(range(-k,k+1) for k in bounds)))
        return 'full',vectors
    zero = (0,)*len(block)
    original = {zero}
    for recipe in recipes:
        for vector in source_vectors(block,recipe,seeds):
            original.update((vector,tuple(-v for v in vector)))
    local = {tuple(v if j==i else 0 for j in range(len(block)))
             for w in original for i,v in enumerate(w) if v}
    base = sorted(original|local)
    combined = {tuple(a+b for a,b in zip(u,v)) for u,v in combinations(base,2)}
    pool = {w for w in original|local|combined if all(abs(a)<=k for a,k in zip(w,bounds))}
    neg = lambda w:tuple(-v for v in w)
    representatives = {min(w,neg(w)) for w in pool if w!=zero}
    order = lambda w:(w not in original,sum(v!=0 for v in w),sum(map(abs,w)),w)
    trimmed = sorted(representatives,key=order)[:CONTROLLED_PAIRS]
    vectors = tuple(sorted({zero,*trimmed,*(neg(w) for w in trimmed)}))
    assert original<=set(vectors)
    return 'seed',vectors


def full_offsets(block):
    local = [[local_word(p,k,j) for j in range(-k,k+1)] for p,k in block]
    return {abs(z[1]) for factors in product(*local)
            for z in [gaussian_product(factors)] if z[1]}


def gaussian_product(seq):
    z = (1,0)
    for w in seq:
        z=mul(z,w)
    return z


def test_board(e,a,b,known,counts):
    board = board_from_corner(e*e,a,b)
    roots = tuple(map(exact_root,board))
    sums = tuple(sum(board[j] for j in line) for line in LINES)
    assert sums==(3*e*e,)*8
    if min(board)<=0 or len(set(board))!=9:
        counts['nonpositive_or_collision'] += 1
        return
    small_e = lcm(*(Fraction(r,e).denominator for r in roots if r is not None))
    scale = e//small_e
    if scale>1 and all(n%(scale*scale)==0 for n in board):
        scale_sq = scale*scale
        e,a,b = small_e,a//scale_sq,b//scale_sq
        board = tuple(n//scale_sq for n in board)
        roots = tuple(None if r is None else r//scale for r in roots)
        sums = tuple(n//scale_sq for n in sums)
    key = ds.orbit(Fraction(a,e*e),Fraction(b,e*e))
    if key in known:
        counts['repeated_or_scaled_board'] += 1
        return
    known.add(key)
    score = sum(root is not None for root in roots)
    counts[f'boards_{score}'] += 1
    if score>=7:
        print('PARTIAL',score,'center_root',e,'offsets',(a,b),
              'BOARD',board,'ROOTS',roots,'SUMS',sums,flush=True)
    if score==9:
        print('WITNESS',board,'ROOTS',roots,'SUMS',sums,flush=True)
        raise SystemExit(10)


def complete_center(block,m,q,k,known,counts):
    e = m*q**k
    offsets = full_offsets((*block,(q,k)))
    assert len(offsets)==(word_count((*block,(q,k)))-1)//2
    assert all(exact_root(e*e-d) and exact_root(e*e+d) for d in offsets)
    counts['complete_centers'] += 1
    counts['complete_offsets'] += len(offsets)
    print('D(e)',e,'size',len(offsets),'factor',(q,k),flush=True)
    ds_sorted = sorted(offsets)
    for i,a in enumerate(ds_sorted):
        for b in ds_sorted[i+1:]:
            if a+b>ds_sorted[-1]:
                break
            if a+b in offsets:
                test_board(e,a,b,known,counts)
    return offsets


def scan(block,recipes,seeds,known,span=None):
    m = block_size(block)
    mode,vectors = words_for(block,recipes,seeds)
    ws = sorted({vector_word(block,j) for j in vectors})
    assert len(ws)==len(vectors) and all(x*x+y*y==m**4 for x,y in ws)
    if span is None:
        triples = combinations(ws,3)
        expected = comb(len(ws),3)
    else:
        old = set(ws)
        full = sorted(vector_word(block,w) for w in product(*(range(-k,k+1) for _,k in block)))
        assert len(set(full))==word_count(block) and old<=set(full)
        lo,hi = span
        assert 0<=lo<hi<=len(full)
        triples = ((full[i],l,r) for i in range(lo,hi) for l,r in combinations(full[i+1:],2)
                   if not (full[i] in old and l in old and r in old))
        expected = sum(comb(len(full)-i-1,2)-
                       (comb(sum(z in old for z in full[i+1:]),2) if full[i] in old else 0)
                       for i in range(lo,hi))
        print('COMPLEMENT',block,'m',m,'full_words',len(full),
              'old_words',len(old),'first_index_range',span,'new_triples',expected,flush=True)
    counts = Counter()
    checked = {}
    for triple in triples:
        rooted_rows = [triple,tuple(triple[j] for j in (1,0,2)),tuple(reversed(triple))]
        for weight,rows in ((1,rooted_rows[:1]),(2,rooted_rows)):
            for v,l,r in rows:
                for s,t in SIGNS:
                    counts[f'trials_{weight}'] += 1
                    x = weight*v[0]+s*l[0]+t*r[0]
                    y = weight*v[1]+s*l[1]+t*r[1]
                    g = gcd(x,y)
                    if not g:
                        assert weight==2 and (s*l[0],s*l[1])==(t*r[0],t*r[1])
                        counts['zero_errors'] += 1
                        continue
                    x,y = x//g,y//g
                    norm = x*x+y*y
                    Q = isqrt(isqrt(norm))
                    if Q**4!=norm:
                        continue
                    counts[f'fourth_roots_{weight}'] += 1
                    if Q<=1 or gcd(Q,m)!=1:
                        continue
                    counts['coprime_roots'] += 1
                    qk = prime_power(Q) if Q<2**32 else exact_prime_power(Q)
                    if qk is None or qk[0]%4!=1:
                        counts['not_split_prime_power'] += 1
                        continue
                    q,k = qk
                    direction = (x,y) if x>0 else (-x,-y)
                    if Q not in checked:
                        checked[Q] = complete_center(block,m,q,k,known,counts)
                    if not generators(direction,Q):
                        counts['no_generator'] += 1
                        continue
                    e = m*Q
                    b,c,d = cross(direction,v),-s*cross(direction,l),t*cross(direction,r)
                    if len({0,abs(b),abs(c),abs(d)})!=4:
                        counts['triple_collision'] += 1
                        continue
                    assert {abs(b),abs(c),abs(d)}<=checked[Q]
                    counts[f'noncolliding_{weight}'] += 1
                    if weight==1:
                        a,b,c = sorted(map(abs,(b,c,d)))
                        assert a+b==c
                    else:
                        assert c-d==2*b and (c+d)%2==0
                        a = (c+d)//2
                    test_board(e,a,b,known,counts)
    assert counts['trials_1']==4*expected and counts['trials_2']==12*expected
    print('BLOCK',block,'m',m,'origins',recipes,'mode',mode,'used',len(ws),
          'total_words',word_count(block),dict(counts),flush=True)
    return counts


def exact_prime_power(n):
    from sympy import perfect_power
    pp = perfect_power(n)
    p,k = (n,1) if pp is False else map(int,pp)
    prime = isprime(p) if p<2**64 else subprocess.check_output(
        ['gp','-fq'],input=f'isprime({p})\n',text=True).strip()=='1'
    return (p,k) if prime else None


def print_control(selected,seeds):
    j,(block,recipes) = next((j,recipe) for j,recipe in enumerate(selected)
                             if len(recipe[1])==2 and recipe[1][0][0]==0)
    strategy,vectors = words_for(block,recipes,seeds)
    neg = lambda w:tuple(-v for v in w)
    zero = (0,)*len(block)
    reps = {min(w,neg(w)) for w in vectors if w!=zero}
    original = {min(w,neg(w)) for recipe in recipes
                for w in source_vectors(block,recipe,seeds) if w!=zero}
    keep = sorted(reps,key=lambda w:(w not in original,sum(v!=0 for v in w),w))[:4]
    control = (zero,*keep,*(neg(w) for w in keep))
    assert set(control)<=set(vectors)
    print('CONTROL',j,block,'m',block_size(block),'mode',strategy,
          'origins',recipes,flush=True)
    print('CONTROL_FACTORS',tuple((p,k,gaussian_generator(p)) for p,k in block))
    for recipe in recipes:
        print('CONTROL_SEED',seeds[recipe[0]],'retained_weights',sorted(source_vectors(block,recipe,seeds)))
    for w in control:
        print('CONTROL_WORD',w,vector_word(block,w))
    for j,(b,r) in enumerate(selected):
        _,vs = words_for(b,r,seeds)
        print('SUPPORT',j,tuple(p for i,(p,_) in enumerate(b) if any(v[i] for v in vs)))


if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv)>1 else 'census'
    if mode=='census':
        for row in catalogue():
            print('SEED',row,flush=True)
        raise SystemExit(0)
    seeds = source_rows()
    selected = select(seeds)
    if mode=='plan':
        for j,(block,recipes) in enumerate(selected):
            strategy,vectors = words_for(block,recipes,seeds)
            print('PLAN',j,block,'m',block_size(block),'origins',recipes,
                  'mode',strategy,'used',len(vectors),'all',word_count(block),flush=True)
        print_control(selected,seeds)
    elif mode=='control':
        print_control(selected,seeds)
    elif mode=='complete':
        j,lo,hi = map(int,sys.argv[2:5])
        block,recipes = selected[j]
        known = {ds.orbit(Fraction(a,e*e),Fraction(b,e*e)) for e,a,b,*_ in seeds}
        counts = scan(block,recipes,seeds,known,(lo,hi))
        print('TOTAL_COMPLEMENT',j,lo,hi,dict(counts),flush=True)
    else:
        lo,hi = map(int,sys.argv[1:3])
        known = {ds.orbit(Fraction(a,e*e),Fraction(b,e*e)) for e,a,b,*_ in seeds}
        counts = Counter()
        for block,recipes in selected[lo:hi]:
            counts.update(scan(block,recipes,seeds,known))
        print('TOTAL',lo,hi,dict(counts),flush=True)
