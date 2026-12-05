# Coupled restrictions for the fixed triangle (161,240,289)

Let \((c,d,K)\) be the primitive integral second triangle, with \(z=c/K\), \(w=d/K\). The two final square tests in [Circle289.lean](../lean/MagicSquareResearch/Circle289.lean) imply that \(K=n^2\) and that \(289K\pm161c\) and \(289K\pm240d\) are integer squares. The denominator argument uses \(\operatorname{lcm}(\operatorname{den}(161z/289),\operatorname{den}(240w/289))=289K\). Each denominator is a square because adding \(1\) preserves the reduced denominator and each plus corner is a rational square.

[Circle289Coupled.lean](../lean/MagicSquareResearch/Circle289Coupled.lean) gives these necessary conditions at every height:

- \(79\mid cd\), \(97\mid cd\), and \(97\nmid n\).
- Both \(c,d\) are squares modulo 17. If \(17\nmid n\), either \(17^2\mid c\) or \(17^2\mid d\).

The condition at 97 removes infinitely many primitive second triangles that already have square hypotenuse and an even leg divisible by 8. For example, take \(m=22+194k\) for nonnegative integers \(k\), then square the Gaussian integer \((m^2-1)+2mi\). Its real and imaginary parts are the odd and even legs of a primitive triangle with hypotenuse \((m^2+1)^2\). The original parts are coprime and of opposite parity, which also makes the squared parts coprime. Here \(97\mid m^2+1\) and \(8\mid 4m(m^2-1)\).

The theorem `MagicSquareCircle289Coupled.restricted_lift_289` takes the circle equation, the two positive complementary roots, and the two final square tests from [ExternalCircleBrief.md](ExternalCircleBrief.md).

## Local certificates for the joint restrictions

At 17 the center vanishes and the coefficients \(161,240\) are nonzero squares. The two corner pairs make both legs squares modulo 17. If \(K\) is a unit, divide each leg by the square \(K\). Two fourth powers sum to \(1\) modulo 17 only on the axes. For the leg divisible by 17, the corresponding square corner has a root divisible by 17 and hence is divisible by \(17^2\). The center already has that divisibility, and neither coefficient is divisible by 17.

At 97 a zero hypotenuse residue would give \(c=\pm22d\), where both \(\pm22\) are nonzero squares. The primitive legs would both be units. The first square pair and the square coefficient \(161\) then make \(c\), and hence \(d\), square. The second pair would make \(240\) square, which is impossible modulo 97. On the unit chart at 97, the exhaustive two-test certificate leaves only axis residues. The same unit-chart restriction holds at 79, where a primitive Pythagorean hypotenuse is automatically a unit.

[Circle289CoupledLocal.lean](../lean/MagicSquareResearch/Circle289CoupledLocal.lean) also certifies that these restrictions use the two tests jointly. With \(K=1\) modulo 17, the nonaxis residues \((4,6)\) and \((6,4)\) both pass the preliminary products. The former passes just the first remaining test and the latter passes just the second. Modulo 97 the corresponding examples are \((3,34)\) and \((10,17)\). These are residue examples. The restrictions filter reductions of putative points and are compatible with the boundary point and the five positive-rank controls in [ExternalCircleBrief.md](ExternalCircleBrief.md).

## Bounded preliminary-point scan

Both orientations of each primitive Euclidean triple with parameters \(1\le j<m\le1800\) were checked by exact integer square roots. The scan visited 1,313,574 orientations. Two passed the first product square test and none passed both. There was no nonboundary rational point to submit to the final two tests in this range. The bounds apply to the larger primitive Euclidean parameter of the second triangle, with both orientations included. [Scan log](../evidence/logs/Circle289CoupledSearch.log)

The scan can be reproduced with this code through the workshop slot.

```python
from math import gcd, isqrt

attempts = first = both = 0
for m in range(2, 1801):
    for j in range(1 + m % 2, m, 2):
        if gcd(m, j) != 1:
            continue
        a, b, K = m*m - j*j, 2*m*j, m*m + j*j
        for c, d in ((a, b), (b, a)):
            attempts += 1
            r2 = 289**2 * K**2 - 161**2 * c**2
            if isqrt(r2)**2 != r2:
                continue
            first += 1
            s2 = 289**2 * K**2 - 240**2 * d**2
            if isqrt(s2)**2 == s2:
                both += 1
                print(c, d, K, isqrt(r2), isqrt(s2))
print(attempts, first, both)
```

For a second probe, set \(X=25921z^2\) on \(Y^2=X(X-25921)(X-83521)\). The two first-product survivors above gave rational seeds. For each seed the scan checked multiples 1 through 24 and their four translates by the rational two-torsion points, including the identity. It reached 48 distinct abscissae in \((0,25921)\) with the required square values \(X/25921\), \(1-X/25921\), and \(83521-X\). None had \(25921+57600X/25921\) square. This is a finite probe of the first-product quotient. [Orbit log](../evidence/logs/Circle289CoupledOrbit.log)

The remaining problem is to rule out or realize a nonboundary rational point satisfying the preliminary equations and both final tests among the surviving residue classes, with no bound on the Euclidean parameters.
