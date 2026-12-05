# Four phase charts for the EFE determinants

Fix distinct odd prime norms $p=N(a)$ and $r=N(c)$ in the Gaussian integers. Write $x=(a/\bar a)^2$ and $y=(c/\bar c)^2$. The signed layout for one of the four EFE words forces the corresponding determinant equation for some choice of three signs. Each phase has complex absolute value one. [Physical determinant](../lean/MagicSquareResearch/EFEPhaseTorus.lean)

## Integrality and size

Suppose a single value at these phases has four integral Laurent presentations. In the first two, the exponent of $x$ is respectively nonnegative and nonpositive. In the other two, the same condition holds for $y$. All four allow arbitrary exponents of the other phase.

In the first pair of formulas the denominators divide powers of $\bar a r$ and $ar$. Since $a$ and $\bar a$ are coprime, Bézout's identity leaves only a power of $r$ in the denominator. The other pair leaves only a power of $p$. A second Bézout identity proves that the value is a Gaussian integer. The triangle inequality bounds its complex absolute value by the sum of the absolute coefficients of a presentation. Lean proves both steps for arbitrary pole orders. [Four-chart theorem](../lean/MagicSquareResearch/EFERungeIntegral.lean) · [Evaluation theorem](../lean/MagicSquareResearch/EFERungeForms.lean) · [Kernel audit](../evidence/logs/EFERungeForms.log)

The same integrality conclusion holds for primitive Gaussian generators of coprime odd composite norms. Primitivity gives a Bézout expression for 2 in terms of the block and its conjugate. Its odd norm supplies the second Bézout relation that produces 1. [Composite integral theorem](../lean/MagicSquareResearch/EFERungeCompositeIntegral.lean) · [Audit](../evidence/logs/EFERungeCompositeIntegral.log)

## Finite calculations

| Family | Absolute coefficient bound | Exact calculation |
| --- | ---: | --- |
| A | 62 or 50 | After the congruence filters, each rational Gaussian point in the remaining fibers has fourth-root-of-unity coordinates. |
| C | 8 | The same fiber calculation leaves only fourth roots of unity or an empty fiber. |
| B | ≤182 | The first boundary resultant leaves four combinations of signs and values, all with $p=5$. None passes the second boundary resultant. |
| D | ≤738 | The first boundary resultant leaves four combinations, with $p=5$ or $241$. None passes the second boundary resultant. |

The A/C replay handles all sixteen sign choices by rotating the coordinates of four seed equations. It checks integer coefficients in all four charts with common scale one. For each surviving value it eliminates $y$ with a nonzero resultant, then computes the common $y$-roots over $\mathbb Q(i)$ at each candidate $x$. The prime-norm phase of a physical generator cannot have fourth power one. [Chart data](../evidence/logs/EFERungeACSmallCharts.py.log) · [Fiber calculation](../evidence/EFERungeACFibersSieve.py) · [Results](../evidence/logs/EFERungeACFibersSieve.log) · [Phase torsion theorem](../lean/MagicSquareResearch/EFERungeACFibersTorsion.lean)

The B/D replay uses a symmetric function and its congruence to its value at $(1,1)$ modulo 64. At a place above $p$, a one-sided formula evaluates on the face $x=0$ modulo the square of the Gaussian prime. The second boundary test uses $y=0$ at a place above $r$. The full list contains no pair of allowed distinct prime norms. [Explicit functions](../lean/MagicSquareResearch/EFERungeBDExplicit.lean) · [Support and evaluation audit](../evidence/logs/EFERungeBDExplicitLean.log) · [Boundary calculation](../evidence/EFERungeBDBoundary.py) · [Results](../evidence/logs/EFERungeBDBoundary.log)

Lean excludes each of the 32 signed determinants for primitive outer blocks of coprime odd norms greater than one. The A/C proof specializes at a prime above a divisor of $N(a)$ and applies the dyadic congruences. The B/D proof uses a prime over each outer norm and the finite integer sieve. All four signed layouts are impossible for every nonzero middle block. [A/C proof](../lean/MagicSquareResearch/EFERungeACComposite.lean) · [B/D proof](../lean/MagicSquareResearch/EFERungeBDComposite.lean) · [Row products](../lean/MagicSquareResearch/EFERungeCompositeAll.lean) · [Kernel audit](../evidence/logs/EFERungeCompositeAll.log)
