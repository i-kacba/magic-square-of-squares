# The marked triangle (12593, 31824, 34225)

For the marked primitive triangle in either position of the integer board, all nine entries are positive squares exactly when the center root is 185 and the corner offsets are \((\pm31824,0)\) or \((0,\pm31824)\). All four profiles occur. Each uses precisely \(49^2,185^2,257^2\), and a corner equals the center. The mark specifies the hypotenuse 34225 **and** a leg of absolute value 31824. The triangle equation then gives 12593 for the other leg in absolute value. [Board classification and realizations](../lean/MagicSquareResearch/Circle34225Endpoint.lean)

## Both quartics at one parameter

Write \(L_{a,b}=(am)^2-(bn)^2\),
\(C=L_{13,4}L_{4,13}\), and \(F=L_{17,9}L_{9,17}\). For primitive \((m,n)\) and a signed squarefree integer \(d\), require \(dC=r^2\) and \(dF=s^2\) at the **same** pair \((m,n)\). The complete list is

| \(d\) | Projective slopes \(m/n\) |
|---:|:---|
| \(1\) | \(0,\infty\) |
| \(-1\) | \(1,-1\) |
| \(257\) | \(\pm4/13,\ \pm13/4\) |
| \(-257\) | \(\pm9/17,\ \pm17/9\) |

The last two rows are branch points, with \(C=0\) or \(F=0\). The first two have \(mn(n^2-m^2)=0\). In the circle coordinates these cases give \(z=0\) and \(w=0\), respectively. The theorem covers both directions of the equivalence, including the projective pole. [Signed projective classification](../lean/MagicSquareResearch/Circle34225Directions.lean)

For the individual corner test \(1\pm31824w/34225\), the common parameter satisfies
\[
  (31824/34225)\, w(m^2+n^2)^2=4mn(n^2-m^2).
\]
On \(z^2+w^2=1\), one has \(CF=[z\,\mathrm{off}(4,13)(m^2+n^2)^2]^2\), where \(\mathrm{off}(u,v)=uv(v^2-u^2)\). Conversely a joint solution for any nonzero \(d\) gives a rational \(z\) for this same \(w\). The individual test is equivalent to \(z=0\) or \(w=0\). Adding \(1\pm12593z/34225\) leaves exactly \((z,w)=(0,\pm1)\). [Parameter and converse](../lean/MagicSquareResearch/Circle34225Joint.lean) · [Unconditional circle results](../lean/MagicSquareResearch/Circle34225Endpoint.lean)

## Arithmetic exclusion

The family's prime support is \(185\cdot12593=5\cdot37\cdot7^2\cdot257\). Squarefreeness and \(d\equiv\pm1\bmod8\) initially allow absolute values \(1,7,185,257,1295,1799,47545,332815\). At 5, put \(H=m^2+n^2\), \(P=mn\). Then \(C=52^2H^2-185^2P^2\) and \(F=153^2H^2-370^2P^2\). If \(5\mid d\), the two square conditions give \(H=5v\), and then \(52^2v^2-37^2P^2=153^2v^2-74^2P^2=0\bmod5\), contradicting primitivity. At 13, the same parameter in both equations forces \(d\) to be a square modulo 13. This leaves \(\pm1,\pm257\). [Local proofs](../lean/MagicSquareResearch/Circle34225Twists.lean) · [Independent residue check](../evidence/logs/Circle34225Local.log)

Off the boundary, the substitution \((m,n)\mapsto(m+n,n-m)\) exchanges the quartics up to the factors \(-1,-16\) and reverses the sign of \(d\). Exchanging \(m,n\) if necessary then gives \(L_{4,13}>0\). Write \(L_{17,9}=e r^2\), \(L_{9,17}=f s^2\) with \(e,f>0\) squarefree. Each divides \(208\cdot370\,d\), and \(def\) is a square. Testing all three equations with a common projective coordinate modulo \(32,3,17,125\) leaves two rows. [Factor support](../lean/MagicSquareResearch/Circle34225Factors.lean) · [Kernel-checked congruences](../lean/MagicSquareResearch/Circle34225LocalClasses.lean)

For \(t=m/n\) and \(Z=(884t)^2-272^2\), the quantities \(Z,Z-145040,Z-8180145\) are respectively \(68^2 L_{13,4},52^2 L_{17,9},221^2 L_{4,13}\) at \((t,1)\). The table gives a point \(Y^2=X(X-784h)(X-44217h)\) with \(X>44217h\) in each surviving case.

| \((d,e,f)\) | \(h\) | \(X\) |
|:---|---:|:---|
| \((1,1,1)\) | 185 | \(Z\) |
| \((257,47545,185)\) | 1 | \(Z/185\) |

Translate \(u=X-44217h\). The three positive factors become \(u,u+44217h,u+43433h\). Their squareclasses belong to two rows, \((1,1,1)\) or \((4369,17h,257h)\). Translation by the two-torsion point at \(u=0\) turns the second row into the first and preserves the doubled abscissa. A point in the first row admits an explicit rational half. For a split abscissa \(u\), the abscissa \(D(u)\) of the double satisfies \(v_2(D(u))<0\), and \(v_2(D(v))=v_2(v)-2\) whenever \(v_2(v)<0\). The half, followed when necessary by the translation, strictly decreases the natural number \(-v_2(D(u))\). This excludes both upper components and all simultaneous nonboundary lifts. [Transfer to the cubics](../lean/MagicSquareResearch/Circle34225Secondary.lean) · [Squareclasses](../lean/MagicSquareResearch/Circle34225DescentClasses.lean) · [Dyadic argument](../lean/MagicSquareResearch/Circle34225Halving.lean) · [Terminating descent](../lean/MagicSquareResearch/Circle34225Small.lean)

## Checks

* The known one-sided parameters \((16,69)\) at \(d=1\) and \((4,5)\) at \(d=-1\) each fail the partner quartic and the rational-circle test. The complete 3721 control gives the former \((0,\pm1)\) fiber. Both controls appear in the Lean audit. [Audit](../evidence/logs/Circle34225Audit.log)
* Independently, the product quotient \(y^2=x(x-31824^2)(x-34225^2)\) has PARI rank bounds \([0,0]\) and torsion invariants \([4,2]\). A simultaneous nonaxial lift would give \(x=(31824w)^2\) in \(0<x<31824^2\). Among all eight points the only interior abscissa is 740355200, strictly between \(27209^2\) and \(27210^2\). On the 3721 control the corresponding abscissa is 900482, between \(948^2\) and \(949^2\). The formal proof uses the dyadic descent above. [PARI script](../evidence/Circle34225Quotients.gp) · [Output](../evidence/logs/Circle34225Quotients.log)
* Independent full two-descent on the two secondary cubics recovers precisely their four two-torsion classes. Counts at good primes give torsion-order bound 4 for each. [Script](../evidence/Circle34225Descent.py) · [Output](../evidence/logs/Circle34225Descent.log) · [SHA-256 manifest](../evidence/Circle34225.sha256)
