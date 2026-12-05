"""Necessary bitangent conditions on the candidate S-unit square-class space."""
import re
from pathlib import Path

from cypari2 import Pari

BAD = (2, 3, 5, 599699)


def parity_rref(basis, mask):
    while mask:
        pivot = mask.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = mask
            return
        mask ^= basis[pivot]


def main():
    pari = Pari(48*1024**2, 384*1024**2)
    raw = Path("logs/EFECoordinateRankElimination.log").read_text()
    expr = re.search(r"^eliminant (.+)$",raw,re.M).group(1).replace("**","^")
    f = pari.polredbest(pari(expr))
    bnf = pari.bnfinit(f, 1)
    cyc = list(bnf.bnf_get_cyc())
    print("PARI class invariants, conditional",cyc,flush=True)
    assert not cyc
    nf = pari.nfinit(f)
    units = [pari(-1), *bnf.bnf_get_fu()]
    assert len(units) == 16
    for p in BAD:
        for pr in pari.idealprimedec(nf, p):
            v, alpha = pari.bnfisprincipal(bnf, pr, 1)
            assert not len(v)
            alpha = pari.nfbasistoalg(nf,alpha)
            assert pari.idealhnf(nf,alpha) == pari.idealhnf(nf,pr)
            units.append(alpha)
    print("S-unit generators, including -1",len(units),flush=True)
    masks = []
    for j,u in enumerate(units):
        n = int(pari.nfeltnorm(nf,u))
        assert n
        mask = int(n < 0)
        for i,p in enumerate(BAD,1):
            v = 0
            while n % p == 0:
                n //= p
                v ^= 1
            mask |= v<<i
        assert abs(n) == 1
        masks.append(mask)
    basis = {}
    for i in range(len(BAD)+1):
        parity_rref(basis,sum(((mask>>i)&1)<<j for j,mask in enumerate(masks)))
    print("rank of norm constraints",len(basis),flush=True)
    # Both cycle types imply an element of order 7 or 9 on the symplectic
    # six-dimensional representation, with no fixed vector.
    signatures = {(1,9,9,9),(7,7,7,7)}
    for p0 in pari.primes([7,1999]):
        p = int(p0)
        factors = pari.factormod(f,p)
        if any(int(e) != 1 for e in factors[1]):
            continue
        sig = tuple(sorted(int(pari.poldegree(g)) for g in factors[0]))
        if sig not in signatures:
            continue
        places = list(pari.idealprimedec(nf,p))
        assert all(int(pr.pr_get_e())==1 and int(pr.pr_get_f())%2 for pr in places)
        assert tuple(sorted(int(pr.pr_get_f()) for pr in places)) == sig
        rows = []
        for pr in places:
            red = pari.nfmodprinit(nf,pr)
            q = p**int(pr.pr_get_f())
            chars = [pari.nfmodpr(nf,u,red)**((q-1)//2) != 1 for u in units]
            rows.append(sum(int(c)<<j for j,c in enumerate(chars)))
        before = len(basis)
        for row in rows[1:]:
            parity_rref(basis,row^rows[0])
        if len(basis) != before:
            print("good prime",p,"cycle type",sig,"rank",len(basis),
                  "differential character rows", [hex(r^rows[0]) for r in rows[1:]],flush=True)
        if len(units)-len(basis)==7:
            break
    # The five rational scalar classes are independent by irreducibility
    # and primitivity of the bitangent field.
    print("candidate upper dimension modulo scalars",
          len(units)-len(basis)-5,flush=True)


if __name__ == "__main__":
    main()

