# Four physical classes and six split primes at the 24/25 edge

The statement takes an original integer square grid and either physical
edge, \(a+b\) or \(a-b\), of normalized magnitude \(24/25\). Transposing
the grid replaces \(b\) by \(-b\) and exchanges the two edge columns.
The corresponding original word in corner column 1 is conjugated.
A half-turn reverses all four offsets and conjugates all four words.
These operations put the edge at positive \(a+b\) on the same board.

For every family of Gaussian words with the correct signed offsets,
the decomposition records both the cell-scale identity and the word
identity \(W_{\mathrm{oriented},j}=k\,w_j\). Here \(e=k(5f)\) is the
original center root, and \(5f\) is the primitive root. The cell scale
is \(k^2\). The primitive words keep their individual unit factors.
For a prime \(p\mid f\), the primitive depth is \(v_p(f)\) and the
original depth is \(v_p(k)+v_p(f)\). The chosen edge has equal split
exponents, and each other column has one exponent zero on the
primitive words. The common rational scale raises the two exponents
by the same amount. The prime 5 has primitive depth one.

The normalized valuation matrix has rank four. Each retained sign
class contributes one row direction from primes of \(f\), and the row
at 5 contributes at most one more direction. At least three classes
occur in every fitted factorization of the primitive words. The
three-class exclusion forces all four. Their full prime-power blocks
are nontrivial, pairwise coprime, and multiply to \(f\). The
balanced-edge relation independently strengthens the bound for any
class block to \(F^4<50f^2\). The symmetry is uniform across primes:
the half-turn flips the three retained signs together, while the
transpose switches only the comparison of the two corners.

Suppose the primitive cofactor had four distinct primes. The four
nontrivial pairwise coprime quartic factors \(D,|A|,|B|/2,|C|/2\) must
each have one prime. Their prime powers coincide with the four full
physical sign blocks, bijectively. The first bit puts
\(m=D|A|\) and \(n=(|B|/2)(|C|/2)\) in opposite fibres. In each fibre
the two primes have opposite second bits and opposite signed branch
comparisons on one common upper lift. The two sign changes cancel
when choosing between the Gaussian linear factors. Thus the whole
rational square \(m^2\) goes into one linear factor in its fibre and
the whole \(n^2\) goes into one linear factor in the other fibre.

The norm of the rational Gaussian scalar \(m^2\) is \(m^4\).
The sum of the two linear factor norms in that fibre is \(100n^2\),
and the analogous sum in the other fibre is \(100m^2\). The two
bounds give \(f=mn\le100\). Every prime of the primitive cofactor
is \(1\bmod8\), and both \(m\) and \(n\) have a prime divisor. Hence
\(m,n\ge17\) and \(f\ge289\), a contradiction. Including the
primitive prime 5 gives at least six split primes in the original
root, regardless of the scale.
