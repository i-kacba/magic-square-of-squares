"""Extract the finite inputs for the Lean trace certificate."""

from pathlib import Path

from sympy import sqrt


directory = Path(__file__).parent
sampled_rows = []


def collect(field, monomials, atoms, mu, point, evaluate, invdiag, key):
    """Keep the supplied factors and the selected trace summand."""
    def biquad(value):
        exact = field.to_sympy(value).expand()
        b = exact.coeff(sqrt(105))
        c = exact.coeff(sqrt(385))
        d = exact.coeff(sqrt(33)) / 35
        a = (exact - b * sqrt(105) - c * sqrt(385) - 35 * d * sqrt(33)).expand()
        assert all(coefficient.is_Rational for coefficient in (a, b, c, d))
        return f"⟨{a},{b},{c},{d}⟩"

    def coeffs(q, scale=field.one):
        return "[" + ",".join(
            f"({key(m)},{biquad(scale * coefficient)})"
            for m, coefficient in sorted(q.items(), key=lambda pair: key(pair[0]))
            if scale * coefficient != field.zero
        ) + "]"

    assert len(monomials) == 10
    factors = [f"({biquad(alpha)},{coeffs(q)})" for alpha, q, *_ in atoms]
    summand = coeffs(atoms[0][1], mu * evaluate(atoms[1][1], point) * invdiag(atoms[2][1], 0))
    sampled_rows.append((factors, summand))


def exponent_key(powers):
    return sum(e * 8**i for i, e in enumerate(powers))


source_path = directory / "EdgeJ01FisherYanGamma.py"
source = source_path.read_text()
marker = "    print('PARTITION',list(J)"
assert source.count(marker) == 1
source = source.replace(marker, (
    "    collect(K, mons2, atoms, mu, Xeta, qeval, invdiag, exponent_key)\n" + marker
))
program = {"collect": collect, "exponent_key": exponent_key}
exec(compile(source, str(source_path), "exec"), program)
assert len(sampled_rows) == 10

covariant_rows = [
    [
        "[" + ",".join(f"({exponent_key(m)},{c})" for m, c in sorted(f.items(), key=lambda pair: exponent_key(pair[0]))) + "]"
        for f in model[4]
    ]
    for model in program["spec"]
]

namespace = "MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula"
data = [
    "import EdgeJ01GammaFormula",
    "",
    "/-! Coefficients extracted by EdgeJ01GammaExtract.py. -/",
    "",
    "set_option maxHeartbeats 5000000",
    "set_option maxRecDepth 30000",
    "",
    f"namespace {namespace}",
    "",
    "def suppliedCovariants : Fin 3 → List (Coeffs ℚ) :=",
    "  ![" + ",\n    ".join("[" + ",\n      ".join(model) + "]" for model in covariant_rows) + "]",
    "",
    "def suppliedFactors : Fin 10 → Fin 3 → Biquad × Coeffs Biquad :=",
    "  ![" + ",\n    ".join("![" + ",\n      ".join(factors) + "]" for factors, _ in sampled_rows) + "]",
    "",
    "def suppliedSummands : Fin 10 → Coeffs Biquad :=",
    "  ![" + ",\n    ".join(summand for _, summand in sampled_rows) + "]",
    "",
    f"end {namespace}",
    "",
]
(directory / "EdgeJ01GammaData.lean").write_text("\n".join(data))
