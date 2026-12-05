# The numerator of the 01 Fisher–Yan entry

For `ε=(70,70)`, `η=(21,21)) and `ρ=ε+η), use the existing
oriented pencils and the anchor `Pη` that lifts over
`ℚ(√−3)`. The dual argument is `z=e₁). In this normalization
the trace in Fisher–Yan Theorem 3.20 has quadratic coefficients
equal to those of `(141837884404125/518144) γ`.
The pairing uses `γ/x₁²` by Hilbert reciprocity.
[Oriented pencils and anchor](../lean/MagicSquareResearch/EdgeJ01FisherYan.lean) ·
[Primitive numerator](../lean/MagicSquareResearch/EdgeJ01FisherYanFunction.lean) ·
[Pairing and local symbols](EdgeJ01FisherYan.md)

## Coefficient calculation

The covariant module uses the signed wedge basis
`(01,02,12,03,−13,23)` in the `Q ⋆ H` formula. It computes
the five quartics directly from `H₀,H₁,H₂` by §2.6. For each
pencil, the two determinant numerators used in `E₁,E₃`
are divisible by `x₄²`. A monomial with exponents `a,b,c,d`
has key `a+8b+64c+512d`. All exponents during multiplication
are at most six, so key addition gives the product monomial.

The trace module works with rational coefficients in the
basis `1,s,t,st`, where `s²=105` and `t²=385`. It
enumerates the ten triples containing the root 0, each
representing one unordered partition. For each partition it
checks the entire factorization (56)–(57) on all three
pencils, with the first nonzero pure-square coefficient of
each `Q` normalized to 1. In (59) the specialization is
`u=(1,5,11,19,29,41)` and the signed norms start from
`3080,84,−660`. The two stars in `W* Z Y*` give the
two skew matrices applied to `Hu` and `HGHu` in the code.

The calculation uses the square change in (60) with
`r=1` and checks both its pointwise square identity and
its signed norm. For each partition it forms `μ₀` by (61)
and uses the weight
`μ=μ₀ χρ/(wρ χε χη)`, with
`αε αη = −9 μ² αρ`. The certificate verifies the signed
specializations, the nonzero divisors, and the normalization
of all ten terms before summing. The dual value in Lemma 3.12
is the principal cofactor of the symmetric coefficient matrix
of `Qρ`, divided by four times its determinant. This factor
of four comes from the convention `Q(x)=xᵀBx/2`.
[Fisher–Yan, §2.6, Lemma 3.12 and §3.6](https://arxiv.org/html/2306.06011)

## Lean checks

All declarations below are in
`MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula`.

| Declaration | Arithmetic identity |
| --- | --- |
| `e_numerators_divisible` | Both determinant divisions on each pencil. |
| `oriented_specialization` | The specialized square relations and the signed norm. |
| `partition_count` | The source formula uses ten partitions. |
| `partition_certificate` | The complete factorizations, signed local specializations and trace term on each partition. |
| `sum_of_certified_summands` | The sum of the ten checked terms has the stated rational coefficients. |
| `source_covariant` | Each supplied quartic agrees with the formula evaluated on its pencil. |
| `fisher_yan_gamma_coefficients` | The trace from the source covariants gives the stated multiple of γ. |

`EdgeJ01GammaExtract.py` extracts the coefficient tables from the
existing exact replay. The partition certificate checks those tables
with rational arithmetic. The source certificate connects the extracted
quartics to the pencil formula. Fisher–Yan's geometric identification
of the signed trace, the Cassels–Tate pairing theorem, and the rank-one
disk argument enter through the classical proof.

From the evidence directory, run
`python3 EdgeJ01GammaExtract.py`. Check the Lean modules with
`lake build +MagicSquareResearch.NAME` in the order Covariants, Formula,
Data, Certificate, Source, each with the `EdgeJ01Gamma` prefix.

[Covariants](../lean/MagicSquareResearch/EdgeJ01GammaCovariants.lean) ·
[Trace calculation](../lean/MagicSquareResearch/EdgeJ01GammaFormula.lean) ·
[Partition certificate](../lean/MagicSquareResearch/EdgeJ01GammaCertificate.lean) ·
[Source certificate](../lean/MagicSquareResearch/EdgeJ01GammaSource.lean) ·
[Trace audit](../evidence/logs/EdgeJ01GammaCertificate.lean.log) ·
[Source audit](../evidence/logs/EdgeJ01GammaSource.lean.log)
