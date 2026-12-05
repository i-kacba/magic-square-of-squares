import sympy as sp

Z, W = sp.symbols("z w")
U, V = Z * W, W / Z
I = sp.I


def coordinates(g):
    return sp.Matrix([(g + 1 / g) / 2, (g - 1 / g) / (2 * I)])


a, b, c = coordinates(U**2), coordinates(V**2), coordinates(V**-2)
representatives = [
    (False, 1, 1),
    (False, 1, -1),
    (False, -1, 1),
    (False, -1, -1),
    (True, 1, 1),
    (True, 1, -1),
    (True, -1, -1),
]
for k, (edge, s, t) in enumerate(representatives):
    b0, b1, b2 = (b, c, a) if edge else (a, b, c)
    L = s * b0 + t * b1 - b2
    M = s * b0 - t * b1
    det = M[1] * L[0] - M[0] * L[1]
    for label, half in (("pivot", U), ("leg", V)):
        F = sp.expand(det**2 - L.dot(L) * coordinates(half)[1] ** 2)
        support = [term.as_powers_dict() for term in sp.Add.make_args(F)]
        nZ = min(t.get(Z, 0) for t in support)
        nW = min(t.get(W, 0) for t in support)
        poly = sp.Poly(sp.expand(F * Z**-nZ * W**-nW), Z, W, domain=sp.QQ)
        unit, factors = sp.factor_list(poly)
        replay = sp.Poly(unit, Z, W)
        print(f"{k} {label}: unit {unit} z^{nZ} w^{nW}")
        for f, m in factors:
            replay *= f**m
            if f.total_degree() <= 4:
                print(f"  ({f.as_expr()})^{m}")
            else:
                print(f"  irreducible bidegree {f.degree_list()}, {len(f.terms())} terms, multiplicity {m}")
        assert replay == poly

