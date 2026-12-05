# Squarefree-part census of positive 3×3 magic squares

**No proved law excludes the all-ones pattern.** It is soluble over the reals and over every \(\mathbb Q_p\) with distinct entries and a primitive local triple.

## Census

The census completed the inclusive center range \(1\le m\le30{,}000{,}000\). The four completed shards took 50 minutes 20 seconds of wall time. Total census runtime was 55 minutes 30 seconds including the preliminary range and the restarted shard. There were **two distinct hits**, both controls.

The census takes one representative per order-eight symmetry orbit with \(0<a<b\), \(a+b<m\), and \(\gcd(m,a,b)=1\). The four positive offsets from the center are \(a,b,b-a,a+b\). A repetition occurs exactly when \(b=2a\), so those triples are discarded. Entries and squarefree parts are in the requested magic layout. All entries are positive and all twists use positive squarefree parts.

The covered domain contains \(1{,}871{,}791{,}295{,}576{,}486{,}613{,}903\) primitive canonical triples before applying the four criteria. The count before imposing primitivity is \(A(M)=\sum_{m=1}^{M}(\lfloor(m-2)^2/4\rfloor-\lfloor(m-1)/3\rfloor)\), where the second term removes \(b=2a\). For the primitive count \(P\), use \(A(M)=\sum_{g=1}^M P(\lfloor M/g\rfloor)\), by grouping triples according to their gcd.

| Criterion | Meaning | Hits |
| --- | --- | ---: |
| (i) | All nine in \(\{1,d\}\) for one squarefree \(d>1\) | 0 |
| (ii) | At most two primes across the nine squarefree parts | 0 |
| (iii) | At least seven ordinary squares | 1 |
| (iv) | At least eight in \(\{1,d\}\) for one squarefree \(d>1\) | 2 |

Criteria overlap. Both (i) and (iii) imply (iv). In (iii), select either residual squarefree part if there are two nonsquare entries. Criterion (i) would include an all-ones board if found.

### Full single-twist pattern classes

| Quotient | Canonical mask | Boards | Values of \(d\) |
| --- | --- | ---: | --- |
| \(D_8\) | None | 0 | None |
| \(D_8\) and class complement | None | 0 | None |

The mask is 1 on the \(d\)-cells and 0 elsewhere. The program uses the lexicographically least row-major mask over the allowed operations. Global complementation exchanges the two squareclasses by multiplying every entry by \(d\), which generally changes primitivity. It is a convention for grouping patterns. Board counts refer to the primitive representatives that actually occur. Parity tests use all eight orientations before quotienting, since choosing a canonical orientation alone can introduce artificial relations.

### Best near hits

| Canonical \((m,a,b)\) | Ordinary squares | \(d\) giving eight matches | Squarefree part of the ninth |
| --- | ---: | --- | --- |
| \((425,104,304)\) | 5 | 17 | \(321=3\cdot107\) |
| \((180625,41496,138600)\) | 7 | \(222121=151\cdot1471\), or \(360721=137\cdot2633\) | \(360721\), or \(222121\), respectively |

The first board is the supplied quadratic-twist control. The second matches the supplied seven-square board with center \(425^2\), after changing the sign of the original coefficient \(a=-41496\). Its residual entries are themselves squarefree. These are all the near hits in the stated range.

The [raw hit list](hits.tsv) includes all overlapping criteria, the nine squarefree parts, and the signed value and factorization of \(J\).

### Completeness and checks

The search precomputes the squarefree part at every integer through twice the upper center bound. It uses three independent necessary conditions to generate candidates, reads all nine parts for surviving candidates, and deduplicates the exact hits.

- For (iv), at least three of the four opposite pairs have both entries in \(\{1,d\}\). This guarantees that either the \(a,b\) pair of offsets or the \(b-a,a+b\) pair of offsets is good. An eligible opposite pair either contains a square, or has both squarefree parts equal to \(d\), in which case \(d\mid 2m\). The search enumerates the corresponding square multiples and combines compatible pairs, allowing a pair of two squares to join any bucket. The same search covers (i).
- For (iii), at least two opposite pairs are entirely square. From each such pair of offsets the search tries every assignment to two of \(a,b,b-a,a+b\) and solves for \(a,b\).
- For (ii), the center and the opposite pairs at offsets \(a,b\) together use at most two primes. When the center has two primes, each pair must stay within that fixed group. With center part \(p\), a pair is compatible with at most one extra prime \(q\). If both entries contain \(q\), then \(q\mid 2m\). Otherwise at least one entry is in \(\{1,p\}\) up to a square. With a square center the search enumerates all offsets and indexes pairs by their prime sets. Singleton sets can combine with each other or with a doubleton containing that prime. Two doubletons must be the same. An empty set can combine with any set.

The optimized output matched [the independent direct enumeration](check.cpp) through \(m=500\), including the \(d=17\) control. This comparison checks for omissions caused by the optimized candidate filters in that interval. The analyzer recomputes the entries, magic-line sums, squarefree parts, criterion flags, and \(J\) for every recorded board. It also checks the product of the factors returned by GNU `factor`. [Analyzer source](analyze.py)

To reproduce in one shard from this directory, compile the [enumerator](census.cpp) with GCC and run it with the inclusive center bounds. Use the same analysis command for any list of completed and disjoint shards.

```bash
g++ -std=c++20 -O3 -march=native -pthread census.cpp -o census
./census 1 30000000 8 parts.tsv
python3 -B analyze.py parts.tsv
```

Earlier shards used up to eight search workers plus a waiting main thread. In the delivered code the main thread does search work, and the final shard was restarted with eight OS threads total. Both versions use the same search and output rules.

## Proved local restrictions

Use the coefficient grid with coordinates \((i,j)\in\{-1,0,1\}^2\) and values \(m+ia+jb\). The grid arranges the same nine positions differently from the displayed magic square. In this section an axis or diagonal refers to the coefficient grid. A *mixed* single-twist board has at least one cell of each squareclass \(1\) and \(d>1\). Primitivity rules out nine \(d\)-cells because \(d\) would divide \(m,a,b\).

| Law | Status | Test on the all-ones mask |
| --- | --- | --- |
| Each odd prime occupies at most three cells. For \(p\ge5\), three cells bearing it are collinear. | Proved modulo \(p\) | Empty support satisfies the bound. |
| In a mixed single twist, \(3\nmid d\). If \(d\equiv1\pmod3\) then \(m\equiv1\), \(a\equiv b\equiv0\pmod3\). If \(d\equiv2\pmod3\) and \(d\ne2\), the twist occupies one axis line. | Proved modulo 3 and 9 | The congruences at \(d=1\) admit primitive local boards. |
| \(d\equiv3\pmod8\) is impossible. The class \(5\) forces a central axis line and \(7\) an outer axis line. Even \(d\) forces a full outer axis line, as detailed below. | Proved modulo 4 and 8 with the odd-prime support bound | \(d=1\) gives \(m\equiv1\), \(a\equiv b\equiv0\pmod8\). |
| A factor 5 forces twist support on a central axis line. A factor 7 forces it on an outer axis line. Complete three-cell supports force quadratic-residue conditions on each odd prime of \(d\). | Proved modulo the indicated primes | No prime divides \(d=1\). |
| A full three-cell line of class \(d\) has arithmetic step divisible by \(24d\). | Proved modulo 3 and 4 after removing common powers of 2 | For \(d=1\), this gives the usual divisibility by 24. |
| \(-J\) has norm conditions from the edge and corner squareclasses. For \(p\ge5\) dividing \(d\), a full twist axis makes \(-J\) a square unit modulo \(p\), while a full twist diagonal forces \(p^2\mid J\). | Proved by two identities and substitution modulo the twist prime | The corner condition is split. The edge condition is a norm from \(\mathbb Q(\sqrt3)\) and is consistent. |
| No nonconstant affine binary equation holds on all the locally soluble mixed masks for one suitable fixed prime \(d\). | Proved using Dirichlet's theorem, Hensel lifting and the Weil bound | The zero mask is itself locally soluble. |

### Prime support and the mod 3 and mod 9 restrictions

At any odd prime \(p\), a primitive affine form \(m+ia+jb\) modulo \(p\) is either constant nonzero or has a nonzero gradient. Each line across the grid in a direction of nonzero coefficient then contains at most one zero. Every cell bearing \(p\) in its squarefree part is a zero, even though a square entry can also be a zero. Three distinct such cells are collinear modulo \(p\). Their integer determinant has absolute value at most 4, twice the largest triangle area in the square \([-1,1]^2\). For \(p\ge5\) the determinant must be zero over the integers. Any line of three points in this grid is an axis line or one of its two main diagonals.

If \(3\mid d\) in a single twist, every entry reduces to a square modulo 3. A nonconstant affine form on the complete \(\mathbb F_3^2\) grid takes the value 2. A constant form with any zero would violate primitivity. Hence \(3\nmid d\). This argument also applies in (ii) if the support includes 3 and the other prime is congruent to 1 modulo 3, or if there is no other prime. When \(d\equiv1\pmod3\), the same square-residue argument forces \((m,a,b)\equiv(1,0,0)\pmod3\).

For \(d\equiv2\pmod3\), a primitive constant form has a nonzero residue and can use only one of the classes 1 and \(d\). In the mixed case the form is nonconstant. All three residue-2 cells are twists and the three residue-1 cells are squares. If \(d\ne2\), an odd divisor \(p\ge5\) bounds the twist support by three. The three residue-2 cells therefore form the entire twist support and lie on a geometric line. If that line is a main diagonal, the residue-0 line is one of its other two parallels over \(\mathbb F_3\), with wraparound on the integer grid. After sign changes, the differences of its three points include \((1,2)\) and \((2,1)\). The three cells are ordinary squares divisible by 3, hence divisible by 9. Therefore \(a+2b\) and \(2a+b\) are both 0 modulo 9. This gives \(a\equiv b\equiv0\pmod3\), a contradiction. So the twist line is an axis line.

The \(d=17\) control has its three twisted positions on the coefficient diagonal \(i=j\). The parallel residue-0 line over \(\mathbb F_3\) contains 225, 729 and 321. The first two are divisible by 9. The exceptional entry 321 has 3-adic valuation 1. This is precisely where that board fails the full single-twist condition.

### The mod 8 restriction

| \(d\bmod 8\) | Necessary condition for a mixed board |
| ---: | --- |
| 1 | Every entry is 1 modulo 8, with \((m,a,b)\equiv(1,0,0)\pmod8\). The two classes coincide modulo 8. |
| 2 | One full outer axis line is twisted and the middle axis line is all ordinary squares. The other outer line may contain twists modulo 8. An odd divisor of \(d\) forces all those other cells to be ordinary squares. |
| 3 | Impossible. |
| 5 | The twist is exactly a central axis line. |
| 6 | The twist is exactly an outer axis line. |
| 7 | The twist is exactly an outer axis line. |

For \(d\equiv1,5\pmod8\), all entries are 0 or 1 modulo 4. A nonzero step cannot maintain a three-term progression in these two residues. Primitivity then gives \(m\equiv1\), \(a\equiv b\equiv0\pmod4\). Thus every entry is odd. For class 1 every entry is 1 modulo 8. For class 5 the indicator of residue 5 is the affine binary function \((m-1)/4+i(a/4)+j(b/4)\) modulo 2. The odd-prime bound leaves at most three twisted cells. A nonconstant affine function on the grid modulo 2 has support size 3, 4, 5 or 6, and the size-3 supports are exactly the central axes.

For \(d\equiv3,7\pmod8\), every even entry is 0 or 4 modulo 8 and odd entries lie in \(\{1,d\bmod8\}\). If \(m\) is odd, an odd coefficient would give an even opposite pair with sum \(2m\equiv2\pmod4\), which is impossible. Then the board is all odd. A nonzero even step modulo 8 has either three distinct residues in a three-term progression or two residues differing by 4, neither of which fits the odd pair of allowed residues. Thus an odd center gives only one class. If \(m\) is even, both coefficients even violate primitivity, and both odd would give even entries differing by 2 modulo 4. So exactly one coefficient is odd. The other is 0 modulo 8 by the same restriction on progressions of odd residues. The opposite odd entries on its two outer axis lines must be distinct modulo 8 and sum to 0 modulo 8. This requires \(1+d\equiv0\pmod8\). The whole outer line of residue 7 is twisted, and the odd-prime bound excludes any further twist cells.

For even \(d\), every odd entry is 1 modulo 8. An even center and an odd coefficient would give two odd opposite entries differing by twice that coefficient, which is impossible. An even center and two even coefficients violate primitivity. With an odd center, two odd coefficients would give odd entries differing by twice an odd coefficient. Two even coefficients would give only odd entries. Thus the center and exactly one coefficient are odd, and the other coefficient is 0 modulo 8 because the three entries on the middle axis line are 1 modulo 8. The two outer lines have even residues summing to 2 modulo 8. The only possible pairs are \(\{0,2\}\) for \(d\equiv2\pmod8\) and \(\{4,6\}\) for \(d\equiv6\pmod8\). In the first case residue 2 forces a twist and residue 0 is ambiguous. In the second case residue 6 forces a twist and residue 4 forces an ordinary square.

### Prime-dependent shapes

If \(p=5\) or \(7\) divides \(d\), every entry reduces to a square modulo \(p\). If both coefficients are nonzero, the grid image contains at least five distinct residues. For \(a\not\equiv\pm b\) use the center and the four values at offsets \(\pm a,\pm b\). For \(a\equiv\pm b\) use the center and offsets \(\pm a,\pm2a\). There are fewer than five possible square residues for either prime, so only one coefficient is nonzero. Its progression uses three distinct residues. Modulo 5 those are \(\{0,1,4\}\), with center 0. Modulo 7 the three nonzero squares \(\{1,2,4\}\) sum to 0 and cannot form a progression with nonzero center. The progression thus contains 0, and 0 cannot be the center because \(-1\) is nonsquare modulo 7. These zero lines contain the respective twist supports.

More generally, a full three-cell twist line is the zero line for each odd \(p\mid d\). On an outer axis, nonzero entries include a residue and its double. On a central axis, they include a residue and its negative. On a main diagonal, they include both signs and both magnitudes. These values must all be squares modulo \(p\). Thus the outer axis requires \((2/p)=1\), the central axis requires \((-1/p)=1\), and the main diagonal requires both. In particular a twist divisible by 10 is impossible, because the mod 8 argument forces a full outer line but 2 is nonsquare modulo 5.

On any full three-cell line of class \(d\), dividing its entries by \(d\) makes a three-term progression of integer squares. Its step is divisible by 3. After dividing the three roots by their common power of 2, their squares are equal modulo 4 because every three-term progression in \(\{0,1\}\) modulo 4 is constant. At least one root is odd, so all are odd and their squares are 1 modulo 8. Multiplying back by the removed square preserves divisibility by 8. Therefore the original line step is divisible by \(24d\).

### J identities and Hilbert symbols

Write \(E=(m-a-b)(m+a+b)(m-a+b)(m+a-b)\) for the product of the four displayed magic-square edge entries. Write \(F=(m-a)(m+a)(m-b)(m+b)\) for the product of the four corner entries. Direct expansion gives

\[
  -J = 4(a^2-b^2)^2-3E
     = (m^2+a^2+b^2)^2-4F.
\]

If \(E=D U^2\) and \(F=C V^2\) with squarefree \(D,C\), then \(-J\) is represented by the norm forms for \(\mathbb Q(\sqrt{3D})\) and \(\mathbb Q(\sqrt C)\). A square radicand gives the split form. For \(J\ne0\) this yields \((3D,-J)_v=(C,-J)_v=1\) at every place \(v\). At an odd prime where a radicand is a nonsquare unit, \(v_p(J)\) is even. This follows directly by reducing the corresponding norm equation modulo \(p\), then removing common factors of \(p^2\). For a single twist the two radicands depend only on the edge parity and corner parity. The identities constrain \(J\) jointly with those two parities.

For a full three-cell twist line and \(p\ge5\) dividing \(d\), substitution into \(J\) gives another local restriction. For an axis line with transverse coefficient \(t\), the parallel coefficient vanishes modulo \(p\) and \(t\) is a unit. Thus \(J\equiv-t^4\pmod p\) on a central axis and \(J\equiv-4t^4\pmod p\) on an outer axis. On a main diagonal, both \(m\) and \(a^2-b^2\) vanish modulo \(p\), so \(p^2\mid J\). The control illustrates the diagonal restriction at 17.

For all ones \(C=D=1\). The corner Hilbert symbol is automatic and the edge symbol is \((3,-J)_v=1\). This alone is compatible with positive, distinct primitive triples, even with \(m\) an integer square and the untwisted mod 24 congruences. For example \((3025,168,2472)\) has edge product \(2{,}894{,}815^2\) and therefore satisfies that norm condition. Its individual entries have other squareclasses.

### Local solubility and affine span

For the all-ones mask, fix any finite set of primes. Choose a positive integer \(L\) divisible by 8 and by all the odd primes in the set. Take \((m,a,b)=(1+5L,L,3L)\). All entries are positive, distinct and congruent to 1 modulo \(L\), and the triple is primitive. Each entry is a square in every selected \(\mathbb Q_p\) by the unit square criterion. Over the reals each entry is positive. In particular there is no placewise residue, sign or Hilbert-symbol obstruction to that mask. This construction allows \(L\) to depend on the primes being tested.

The lack of empirical single-twist masks means there is no measured rank or empirical parity law. A separate local result gives full affine span even using mixed masks only. In fact one can choose a prime \(d\) for which the masks that survive every place separately are exactly the empty mask, the nine singletons, all 36 pairs and the eight geometric three-cell lines. This uses the classical Weil bound for character sums and Dirichlet's theorem, in addition to the elementary local restrictions above.

Set \(B=4{,}000{,}000\). Take a prime \(d\equiv1\pmod{8\prod_{3\le\ell\le B}\ell}\), with the product over odd primes. Then \(d>B\), \(d\) is a square over every \(\mathbb Q_\ell\) for \(\ell\le B\), and \(-1\) and the integers 1 through 8 are nonzero squares modulo \(d\), by quadratic reciprocity. At the small primes use the same local triple as for the all-ones mask, since the two squareclasses coincide there. Over the reals any positive board works for any of the masks.

At the prime \(d\), the zero line of a small integer affine form \(\lambda(i,j)\) can pass through exactly the desired singleton or lie on the line through the desired pair or triple. For a singleton use coefficients 1 and 3. For a pair or triple take the difference of the two coordinates of a pair and rotate the difference to obtain normal coefficients, both of absolute value at most 2. Choose the constant to give zero on the target line. All nonzero values on the grid have magnitude at most 8, so they are squares as units at \(d\). If all cells on the zero line are twists, add \(d\) to \(\lambda\). If a pair lies on a line with a third cell \(z\), choose a coordinate varying on this line and let \(h(i,j)\) be that coordinate minus its value at \(z\). Use \(\lambda+d h+d^2\). At \(z\) the entry is \(d^2\), and at the two twists the entries have valuation 1 and square unit part, since \(h\) there is one of \(\pm1,\pm2\). Distinctness can be enforced in all these constructions by perturbing the offsets by \(d^3\) and \(3d^3\), which preserves the squareclasses. The nonconstant zero line ensures local primitivity. Use the all-ones construction for an empty mask.

For any prime \(\ell>B\) other than \(d\), the only remaining case is when \(d\) is a nonsquare unit. Set \(a=1,b=3\), so the shifts \(s=i+3j\) are the nine distinct integers from \(-4\) to 4. Assign a desired quadratic character \(\epsilon_s\in\{1,-1\}\) to each shift. For the quadratic character \(\chi\) on \(\mathbb F_\ell\), the sum over \(m\) of \(\prod_s(1+\epsilon_s\chi(m+s))\) equals \(512\) times the number of matching \(m\) plus contributions at the nine possible zeros. Those contributions are at most \(9\cdot256\). The nonconstant squarefree degree-\(k\) character sum is bounded by \((k-1)\sqrt\ell\) by the Weil bound, and the degree-one terms vanish. The number of matches is therefore at least

\[
\frac{\ell-1793\sqrt\ell-2304}{512}>0.
\]

These nonzero residues lift to the prescribed squareclasses in \(\mathbb Q_\ell\). A prime \(\ell>B\) at which \(d\) is square uses the same construction as the small primes. This proves local solubility of all 54 masks described above. The upper bound and collinearity for the prime \(d\) exclude all other masks in this family.

The nine singleton masks force all coefficients of any affine binary equation valid on the locally soluble mixed masks to equal its right side. Any two-cell mask then forces that side to be 0. This rules out a nontrivial parity equation based solely on placewise solvability for all \(d\). It leaves open global obstructions that require the same rational point across places or use stronger information than the binary mask.
