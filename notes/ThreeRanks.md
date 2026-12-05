# The three corner curves and a positive-rank control

1 December 2026. **For every admissible normalized corner, all three curves have rational torsion `ℤ/2 × ℤ/2`.** At `u=5544/7225` each of the three curves has an explicit nontorsion rational point. Positive rank on all three curves is therefore compatible with the corner hypotheses.

## The corner equations

For `0<u<1` with `1−u,1+u` rational squares, take any two distinct values `λ<μ` from `{1−u,1,1+u}`. These values are themselves positive squares. Put `E: Y²=X(X−λ²)(X−μ²)`. If a full square has this corner and other absolute corner offset `v>0`, then the four cells `λ±v,μ±v` are positive squares. At `X=v²` the two factors `X−λ²` and `X−μ²` are negatives of the products of the respective cell values. Their product is square, so multiplying the four roots by `v` gives a rational ordinate, nonzero by positivity. This applies to each of the three choices.

## Torsion and the proposed isogenies

- **No rational point of order four.** For a rational point with nonzero ordinate, the polynomial obtained by subtracting the square of its tangent line from the cubic is `(Z−X(P))²(Z−X(2P))`. Evaluating at any cubic root `r` shows that `X(2P)−r` is a rational square. At the two lower roots `0,λ²`, the difference from `μ²` is negative. At the top root `μ²` the condition at `λ²` would make `μ²−λ²` a square. Writing `μ=M²`, `λ=L²` and `c²=M⁴−L⁴`, this would give `x=M²/L²>1`, `y=Mc/L³≠0` on `y²=x(x²−1)`. Taking the ordinate positive, the rational legs `(x²−1)/y, 2x/y` and hypotenuse `(x²+1)/y` give area one, excluded by Fermat’s descent. Thus no nonzero 2-torsion point has a rational half. [Conrad, Theorem 2.1 and §3](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf)
- **A rational cyclic four-subgroup.** Over `ℚ(i)` take `P=(−λμ,iλμ(λ+μ))`. The line `Y=−i(λ+μ)X` meets the cubic with polynomial difference `X(X+λμ)²`. It is tangent at `P` and also contains `T=(0,0)`, so `2P=T`. Conjugation sends `P` to `−P`. Therefore `C₄=<P>` is Galois stable, with `C₄[2]=<T>`. This gives a rational cyclic 4-isogeny for any distinct positive rational `λ,μ`.
- **No rational cyclic three-subgroup, via the proposed chain.** Choose `S∈E[2](ℚ)` independent of `T`. Let `φ:E→E'=E/<S>` be the quotient and `ψ:E'→E` its dual. Since `φψ=[2]` and `deg ψ=2`, the image `ψ(E'[2])` has order two and is exactly `<S>`. The Galois-stable group `ψ⁻¹(C₄)` has order eight. Its intersection with `E'[2]` is `ker ψ` because `<S>∩C₄` is trivial. A finite abelian 2-group of order eight with exactly one nonzero point killed by two is cyclic. A rational cyclic 3-subgroup on `E` would map injectively under `φ` to one on `E'`. Summing the subgroups of orders eight and three on `E'` gives a rational cyclic 24-isogeny. The list of rational cyclic isogeny degrees excludes 24. [Silverman, *The Arithmetic of Elliptic Curves*, III.6](https://doi.org/10.1007/978-0-387-09494-6) · [Chiloyan–Lozano-Robledo, Lemma 2.4 and Theorem 2.6, pp. 6–7](https://arxiv.org/pdf/2104.01128#page=7)
- **Shorter three-subgroup exclusion.** Kenku bounds the number `C(E)` of rational cyclic subgroups, including the trivial one, by eight. The trivial subgroup, the three rational 2-subgroups and `C₄` give at least five subgroups of 2-power order. A cyclic 3-subgroup would give two choices on the 3-side. Their sums would give at least ten rational cyclic subgroups. This uses the same cyclic-four construction and dispenses with the dual-isogeny step. [Kenku, J. Number Theory 15 (1982), pp. 199–202](https://doi.org/10.1016/0022-314x(82)90025-7) · [Chiloyan–Lozano-Robledo, Theorem 2.8, p. 7](https://arxiv.org/pdf/2104.01128#page=7)

Mazur’s list with full rational 2-torsion gives `ℤ/2 × ℤ/(2m)` for `m=1,2,3,4`. The exclusions above force `m=1`. In particular a rational point of nonzero ordinate is nontorsion. [Mazur, Theorem (8) and Chapter III (5.1)](https://www.numdam.org/item/PMIHES_1977__47__33_0/)

## Exact example at the same corner

Take the half-angle `t=2/9`. Its offset is `4t(1−t²)/(1+t²)²=5544/7225`, strictly between zero and one. The three square levels are `(41/85)²,1,(113/85)²`. Put `D=7225`. The following rational points are on the models with integral levels `a=Dλ`, `b=Dμ`.

| `a,b` | `x` | `y` |
| --- | --- | --- |
| `1681,7225` | `4022984329/25` | `207885195309792/125` |
| `1681,12769` | `82369` | `6068383104` |
| `7225,12769` | `832610625625/3481` | `378997345326600000/205379` |

The normalized points are `(x/D²,y/D³)`. All have nonzero ordinate, so the torsion theorem makes them nontorsion. The coordinates came from a bounded candidate check with the shared PARI installation. The result uses the exact point identities rather than PARI's reported rank bounds. The abscissae are separate witnesses. The common-abscissa condition and the requirement that the individual cells are squares remain further constraints. [Candidate output](../evidence/logs/ThreeRanksCandidate.log)

Even the abscissa being a positive square below the smaller nonzero cubic root poses no separate rank obstruction. For a nontorsion rational `P`, the tangent-square criterion makes `X(2P)` and its differences from both positive roots nonzero squares, so `X(2P)>μ²`. Translation by `T` sends this abscissa to `λ²μ²/X(2P)`, a positive square strictly below `λ²`. The construction can be performed separately on the three curves. It imposes no equality among the three resulting abscissae.

[ThreeRanks.lean](../lean/MagicSquareResearch/ThreeRanks.lean) checks the corner implication, the tangent and fourth-difference identities, the half-angle, and the scaled and normalized point equations. The classical descent, the group and isogeny arguments, and the inference of nontorsion are given in prose. The audit lists only `propext`, `Classical.choice`, and `Quot.sound`. [Pinned-kernel audit](../evidence/logs/ThreeRanks.log)
