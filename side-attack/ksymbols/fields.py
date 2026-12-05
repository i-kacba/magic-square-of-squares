"""Quadratic Hilbert symbols, with a precomputed squareclass pairing at 2."""
from functools import lru_cache


class PrecisionError(Exception):
    pass


@lru_cache(maxsize=512)
def upper(n, rational=0):
    return [((1 << n) - 1) ^ ((1 << max(k+1, rational)) - 1) for k in range(n)]


@lru_cache(maxsize=4096)
def prime_factors(a):
    assert a
    a = abs(a)
    out = []
    for p in (2, 3):
        if a % p == 0:
            out.append(p)
            while a % p == 0:
                a //= p
    p, step = 5, 2
    while p*p <= a:
        if a % p == 0:
            out.append(p)
            while a % p == 0:
                a //= p
        p += step
        step = 6 - step
    if a > 1:
        out.append(a)
    return tuple(out)


def roots_mod_p(d, p):
    """For control primes, obtain square roots with Tonelli–Shanks."""
    a = d % p
    if pow(a, (p-1)//2, p) != 1:
        return ()
    q, s = p-1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = next(z for z in range(2, p) if pow(z, (p-1)//2, p) != 1)
    c, t, x = pow(z, q, p), pow(a, q, p), pow(a, (q+1)//2, p)
    while t != 1:
        i = 1
        while pow(t, 1 << i, p) != 1:
            i += 1
        b = pow(c, 1 << (s-i-1), p)
        x, t, c, s = x*b % p, t*b*b % p, b*b % p, i
    return (x, p-x)


def tame_places(field, p, k, sqrt=None):
    """Remainder maps to Z/p^k or its unramified quadratic extension.

    A quadratic remainder a+b*T is evaluated by the residue-field norm
    a^2+trace*a*b+det*b^2, which preserves the quadratic character.
    """
    P = p**k

    def roots(d):
        rs = roots_mod_p(d, p) if sqrt is None else (
            (sqrt[d % p], -sqrt[d % p]) if sqrt[d % p] else ())
        for r in rs:
            for _ in range((k-1).bit_length()):
                r = (r - (r*r-d)*pow(2*r, -1, P)) % P
            yield r

    if field.n == 1:
        yield (1,), None, 0, 0
        return
    if field.n == 2:
        rs = tuple(roots(field.d))
        if rs:
            for r in rs:
                yield (1, r), None, 0, 0
        else:
            yield (1, 0), (0, 1), 0, -field.d
        return

    if p % 8 == 1:
        for i in roots(-1):
            for r in roots(i):
                yield (1, r, i, r*i % P), None, 0, 0
        return
    if p % 8 == 5:
        for i in roots(-1):
            yield (1, 0, i, 0), (0, 1, 0, i), 0, -i
        return
    det = -1 if p % 8 == 3 else 1
    for s in roots(-2 if p % 8 == 3 else 2):
        yield (1, 0, -det, -det*s), (0, 1, s, s*s-det), s, det


def val_unit(a, p):
    if not a:
        raise PrecisionError
    v = 0
    while a % p == 0:
        a //= p
        v += 1
    return v, a


def tame_bits(field, vals, p, k, pr=None):
    P = p**k
    sqrt = pr.sqrt if pr is not None else None
    qr = pr.isq if pr is not None else None

    def nonsq(u):
        return not qr[u] if qr is not None else pow(u, (p-1)//2, p) != 1

    for coeff_a, coeff_b, tr, det in tame_places(field, p, k, sqrt):
        A = X = 0
        if coeff_b is None:
            for j, v in enumerate(vals):
                a = sum(x*y for x, y in zip(v, coeff_a)) % P
                av, u = val_unit(a, p)
                A |= (av & 1) << j
                X |= nonsq(u % p) << j
        else:
            for j, v in enumerate(vals):
                a = sum(x*y for x, y in zip(v, coeff_a)) % P
                b = sum(x*y for x, y in zip(v, coeff_b)) % P
                if not (a or b):
                    raise PrecisionError
                av = min(val_unit(a, p)[0] if a else k, val_unit(b, p)[0] if b else k)
                pp = p**av
                a, b = (a//pp) % p, (b//pp) % p
                u = (a*a + tr*a*b + det*b*b) % p
                assert u
                A |= (av & 1) << j
                X |= nonsq(u) << j
        yield A, X, int(coeff_b is None and p % 4 == 3)


class Field:
    def __init__(self, n, d, pi, div_num, real=False):
        self.n, self.d, self.pi, self.div_num, self.real = n, d, pi, div_num, real
        self.one = self.rat(1)
        self.m = 2*n+1  # units congruent to 1 modulo pi^m are squares
        self.unit_coordinates = None

    def rat(self, a):
        return (a,) + (0,)*(self.n-1)

    def mul(self, a, b):
        out = [0]*self.n
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                k = i+j
                if k >= self.n:
                    out[k-self.n] += self.d*x*y
                else:
                    out[k] += x*y
        return tuple(out)

    def norm(self, a):
        if self.n == 1:
            return a[0]
        if self.n == 2:
            return a[0]**2-self.d*a[1]**2
        # First norm to Q(i) over z -> -z.
        r, s, t, u = a
        n0 = r*r-t*t+2*s*u
        n1 = 2*r*t-s*s+u*u
        return n0*n0+n1*n1

    def signs(self, a):
        if self.n == 1:
            return (a[0] < 0,)
        if not self.real:
            return ()
        r, s = a
        pos = (s < 0) if r*r < 2*s*s else (r < 0)
        neg = (s > 0) if r*r < 2*s*s else (r < 0)
        return pos, neg

    def div_pi(self, a):
        b = self.mul(a, self.div_num)
        assert not any(x & 1 for x in b), a
        return tuple(x//2 for x in b)

    def digit(self, a):
        if self.n == 2 and self.d == 2:
            return a[0] & 1
        return sum(a) & 1

    def digits(self, a):
        out = 0
        for i in range(self.m):
            digit = self.digit(a)
            out |= digit << i
            a = self.div_pi((a[0]-digit,) + a[1:])
        return out

    def initialize(self):
        if self.unit_coordinates is not None:
            return
        powers = [self.one]
        for _ in range(1, self.m):
            powers.append(self.mul(powers[-1], self.pi))

        units = [tuple(sum(powers[i][j]*((u >> i) & 1) for i in range(self.m))
                       for j in range(self.n)) for u in range(1, 1 << self.m, 2)]
        squares = [self.mul(u, u) for u in units]
        classes = {self.digits(u): u for u in squares}
        masks = {u: 0 for u in classes}
        reps = [self.pi]
        for u in sorted(units, key=lambda a: (abs(self.norm(a)), sum(map(abs, a)))):
            if self.digits(u) in classes:
                continue
            bit = 1 << len(reps)
            for x, a in list(classes.items()):
                b = self.mul(a, u)
                y = self.digits(b)
                assert y not in classes
                classes[y] = b
                masks[y] = masks[x] | bit
            reps.append(u)
        assert len(classes) == len(units) and len(reps) == self.n+2
        self.unit_coordinates = masks
        self.representatives = reps
        primes = sorted(set(p for a in reps for p in prime_factors(self.norm(a))) - {2})
        mat = [0]*len(reps)
        for p in primes:
            k = 1 + max(val_unit(abs(self.norm(a)), p)[0] for a in reps)
            for A, X, s in tame_bits(self, reps, p, k):
                for i in range(len(reps)):
                    if A >> i & 1:
                        mat[i] ^= X ^ (A if s else 0)
                    if X >> i & 1:
                        mat[i] ^= A
        for embedding in zip(*(self.signs(a) for a in reps)):
            mask = sum(bit << j for j, bit in enumerate(embedding))
            for j, bit in enumerate(embedding):
                if bit:
                    mat[j] ^= mask
        assert len({self.partner(c, mat) for c in range(1 << len(reps))}) == 1 << len(reps)
        self.matrix = tuple(mat)
        self.partners = [self.partner(c, mat) for c in range(1 << len(reps))]
        unit = self.rat(2)
        for _ in range(self.n):
            unit = self.div_pi(unit)
        self.two_class = self.unit_coordinates[self.digits(unit)] | (self.n & 1)

    @staticmethod
    def partner(c, mat):
        x = 0
        for j, row in enumerate(mat):
            if c >> j & 1:
                x ^= row
        return x

    @lru_cache(maxsize=1 << 15)
    def primitive_class(self, a):
        v = 0
        while not self.digit(a):
            a = self.div_pi(a)
            v ^= 1
        return self.unit_coordinates[self.digits(a)] | v

    def classify(self, a, k):
        a = tuple(x % (1 << k) for x in a)
        u = 0
        for x in a:
            u |= x
        if not u:
            raise PrecisionError
        v = (u & -u).bit_length()-1
        if k-v < 4:
            raise PrecisionError
        return self.primitive_class(tuple((x >> v) & 15 for x in a)) ^ (self.two_class if v & 1 else 0)


Q = Field(1, 2, (2,), (1,), True)
I = Field(2, -1, (1, -1), (1, 1))
R = Field(2, 2, (0, 1), (0, 1), True)
C = Field(4, -1, (1, -1, 0, 0), (1, 1, 1, 1))


def integer_dyadic(a, b):
    av, u = val_unit(a, 2)
    bv, v = val_unit(b, 2)
    return (((u-1)//2)*((v-1)//2) + av*((v*v-1)//8) + bv*((u*u-1)//8)) & 1
