# The strict seven-times-minimum bound on the transverse axis

Let `u,v,w` be the three oriented half-points modulo torsion, represented in a rank-two integer lattice. Assume its quadratic form is at least $L>0$ on nonzero vectors and that all three values are strictly below $7L$. For each integer relation $au+bv+cw=0$, write $C=a+b+c$. The local inputs are $m\mid C$, with $m=10$ at good reduction or $m=38$ at bad reduction, and $19\mid c-a$ whenever $C=0$. Under these hypotheses the lattice theorem gives $u+w=2v$. The physical group-progression obstruction excludes this equality after doubling.

## Common coordinates

Choose a vector with quadratic value within $\varepsilon$ of the infimum and extend it to an integral basis. Subtract the nearest integer multiple of the first vector from the second and orient the second. In these coordinates the form is $Ax^2+Bxy+Cy^2$, with $0\le B\le A$, $A,C\ge L$, and $C\ge A-\varepsilon$. The strict height margin permits a common choice of $\varepsilon$ with all three values below $7(L-2\varepsilon)$.

Put $N=x^2-|xy|+y^2$. Since $y^2\le2N$, the quadratic value is at least $(L-2\varepsilon)N$. Thus $N\le6$. Completing squares gives $3x^2,3y^2\le4N$, hence $|x|,|y|\le2$. Neither same-sign corner $(2,2),(-2,-2)$ is short, since its quadratic value is at least $8L$. Consequently $|x+y|\le3$.

## Relations in the reduced coordinates

For two vectors in this region, the determinant has magnitude at most six. If one vector has coordinates of the same sign, their absolute values sum to at most three. Otherwise the two determinant products have the same sign, each of magnitude at most four. The three signed pair determinants give a relation with coefficients of magnitude at most six.

If their sum vanishes, the three coordinate points are affinely collinear. Each coordinate of $w-v$ and $v-u$ gives the two endpoint coefficients of a zero-sum relation. Applying the first-digit condition gives $u+w=2v$ modulo 19 coordinatewise. Each coordinate of the difference has magnitude at most eight, so equality holds over the integers. This handles dependent pairs as well.

Otherwise the coefficient sum has magnitude ten. If all coefficients were even or all divisible by five, division would violate the local divisibility condition on the smaller relation. A coefficient divisible by five forces the other two vectors to coincide modulo five, hence to coincide in the coordinate region. Repeated vectors violate the first-digit condition. Two coefficients divisible by three would force the remaining vector to be zero modulo three, and hence zero. A zero vector violates the coefficient-sum condition.

Exactly two coefficients are odd. Their magnitudes are at most three because five has been excluded. If the even coefficient is divisible by three, both odd coefficients have magnitude one. Otherwise the even coefficient has magnitude at most four, and at least one of the odd coefficients has magnitude one. In either case the sum has magnitude at most eight, contradicting ten.

## Equality

For $Q(x,y)=x^2+xy+y^2$, use the ordered triple $(-3,1),(1,0),(-1,3)$. The minimum is one and the three values are $7,1,7$. The relation $3u+8v-w=0$ generates all relations up to integer multiples. Its coefficient sum is ten, and the good-reduction hypotheses hold. The triple does not form a group progression. This model establishes sharpness for the stated lattice hypotheses.
