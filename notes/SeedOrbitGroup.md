# The seed ladder in the elliptic group

Let `4 | a`, let `b` be odd, and suppose `ab ≠ 0`. Set `k=(a/b)²`. A rational ordinate `y` satisfying `y²=1+k` gives the point `P=(1,y)` on the smooth curve `E: Y²=X³+kX` with discriminant `−64k³`. Either choice of the ordinate works. For every bit list, including the empty list and lists containing padding zeros, write `n=index bits`. The two integer pairs returned by `ladder a b bits` represent the projective abscissae of `nP` and `(n+1)P` in mathlib's group of rational points. Here an integer pair represents an abscissa if its rational coordinates are a common nonzero multiple of `Point.xRep`. This is `(X,1)` at a finite point and `(1,0)` at infinity. [Group interpretation](../lean/MagicSquareResearch/SeedOrbitGroup.lean) · [Curve and seed](../lean/MagicSquareResearch/SeedOrbitGroupLaw.lean)

## Why the projective recurrences work

Write `(X:Z)` and `(U:V)` for the abscissae of two points `R,S`. The tangent law gives the duplication pair

```text
((X²−kZ²)² : 4XZ(X²+kZ²)).
```

For distinct finite abscissae `x,u` and ordinates `y,v`, put `H=(x+u)(xu+k)`. The chord formulas express the two sum and difference abscissae multiplied by `(x−u)²` as `H−2yv` and `H+2yv`. Multiplying and applying the curve equations gives `x(R+S)x(R−S)(x−u)²=(xu−k)²`. The formal statement clears all denominators and uses the abscissa vectors of both output points. It also holds when one input is infinity and when the two input abscissae agree. In the latter case the points are equal or opposite, and one of the outputs is infinity. The tangent proof treats finite points with vertical tangent and the identity separately. [Homogeneous group identities](../lean/MagicSquareResearch/SeedOrbitGroupLaw.lean)

At adjacent multiples `R=nP`, `S=(n+1)P`, the difference is `−P`, with abscissa vector `(1,1)`. The sum therefore has the cross-multiplication identity for

```text
((XU−kZV)² : (XV−UZ)²).
```

Clearing `b⁴` in both coordinates gives the existing integer formula in `addAdjacent`; the same clearing gives `double`. Homogeneity permits different common scales in the two input pairs. Induction uses the indices `(2n,2n+1)` or `(2n+1,2n+2)` according to the low bit. The existing residue theorem makes each output numerator `1 mod 16`, so every integer pair has a nonzero scaling factor. The case analysis needs no assumption on a denominator or on the order of the seed. [Integer ladder](../lean/MagicSquareResearch/SeedOrbitModEight.lean) · [Induction and projective scaling](../lean/MagicSquareResearch/SeedOrbitGroup.lean)

## Torsion and the index restriction

In fact every admissible seed has infinite order. For each multiple, its abscissa numerator is nonzero modulo 16. A finite two-torsion point on this curve has abscissa zero: the duplication identity with output infinity gives `4X(X²+k)=0`, and `k>0`. If `nP=O`, the ladder denominator is zero and its residue gives `n²=0 mod 16`, so `n` is even. The point `(n/2)P` doubles to infinity and its abscissa numerator is nonzero, so it too is infinity. Descent on the positive index excludes such an `n`. The first denominator of the ladder therefore vanishes exactly at index zero. [Order and denominator theorems](../lean/MagicSquareResearch/SeedOrbitGroupOrder.lean)

For any integer `n`, suppose the actual point `nP` has finite abscissa `x²` and `Conditions x (a/b)` holds. Then **`n ≡ 1 or 7 (mod 8)`**. For nonnegative indices, apply the ladder theorem to the canonical binary digits of `n`. A finite abscissa supplies the nonzero denominator and the quotient required by `full_lift_index`. Negation preserves the abscissa, giving the result for negative indices. The conclusion applies to full lifts whose abscissa lies in this cyclic subgroup. A general full lift would additionally need to be placed in the subgroup, and the two surviving residue classes still require analysis. [Restriction for natural and integer multiples](../lean/MagicSquareResearch/SeedOrbitGroup.lean) · [Center-square residue test](../lean/MagicSquareResearch/SeedOrbitModEight.lean)

The three modules use Lean 4.33.1 with the workshop's pinned mathlib and formal-conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [Group-law audit](../evidence/logs/SeedOrbitGroupLaw.log) · [Ladder audit](../evidence/logs/SeedOrbitGroup.log) · [Order audit](../evidence/logs/SeedOrbitGroupOrder.log)
