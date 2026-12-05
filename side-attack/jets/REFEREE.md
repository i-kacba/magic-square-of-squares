# Independent referee report

*Written by an AI agent of a different model family from the author, with its own independent code. Reproduced with form-only edits: links made relative to this folder, internal labels removed, one table separator fixed. Section numbers (§2, §4.2, …) refer to [REPORT.v1.md](REPORT.v1.md), the version the referee read. Its repairs are incorporated in [REPORT.md](REPORT.md). Code and logs are in [referee/](referee/).*

Scope: §§1–7 of the report. I used the model definitions in §2 and [detcover](../detcover/RESULT.md). I did not use the author's implementation or the later several-prime section. [Report under review](REPORT.v1.md)

| Claim | Verdict | Finding |
|---|---|---|
| 1. Jet profile | **CONFIRMED WITH REPAIRS** | Every independently checked order agrees. Qualify “certified” where the characteristic-zero kernel is inferred from modular runs alone. |
| 2. Base curves | **CONFIRMED WITH REPAIRS** | The small cases support the two axes and exclude the other six branches through the marked point as fixed components. This gives no classification of the full fixed locus. |
| 3. Other twists | **CONFIRMED WITH REPAIRS** | The Galois pair is required at 7. There are eight admissible labelled 7-normalized vectors, including type zero. For the seven nonzero vectors the order ratios are \(0.625\)–\(0.75\) at \(D=1\) and \(0.70\)–\(0.72\) at \(D=2\). |
| 4. Divisibility and cost | **CONFIRMED WITH REPAIRS** | All-order integrality and the valuation hold. The \(10^{15}\) scale survives the coefficient check conditional on nonvanishing. The \(10^{26.5}\) figure measures a coefficient estimate and cannot rule out stronger one-prime forms. |
| 5. T7 | **NOT CONFIRMED** | The two short explicit forms and exclusion of admissible common zeros are both missing. Park this one-prime target and investigate nonvanishing for the several-prime version. |

## Jets and base curves

I reduced every monomial by the spin identities and by \(z_{ij}^2/e^2=1+i\,a/m+j\,b/m\).
Distinct even spin masks give independent deck characters. Within each mask, clearing the common
denominator \(\prod g_L\) permits rational elimination in the squarefree-root basis of the
multiquadratic function field. In particular, the exact dimension of \(X_2\) is
\(39+28\cdot28+70\cdot16=1943\). I extracted ordinary bivariate Taylor coefficients by Newton
iteration, checked the defining equations, and eliminated in order of total degree.
The \(V_2\) dimension and order agree with the auxform control. [Code](referee/jets.py)

| Model | \(D\) | Dimension | \(\nu\) | Kernel dimensions at \(\nu,\nu-1,\nu-2\) |
|---|---:|---:|---:|---|
| \(V\) | 1 | 9 | 4 | 1, 3, 6 |
| \(V\) | 2 | 39 | 10 | 3, 5, 9 |
| \(V\) | 3 | 111 | 18 | 1, 1, 8 |
| \(X\) | 1 | 121 | 16 | 1, 7, 20 |
| \(X\) | 2 | 1943 | 64 | 6, 16, 58 |

The first four jet calculations are exact over \(\mathbf Q\). The \(X_2\) profile agrees
modulo 1009 and 1013. Full column rank using coefficients through order 64 proves \(\nu\le64\) over
\(\mathbf Q\). Six independent even-even sections have exact order 64, so the top kernel dimension and \(\nu=64\) are proved. The two adjacent dimensions in the table are modular. The compressed certificate records coefficients and zero-based monomial indices before averaging over the two coordinate reflections. The exact kernel is not shipped here (6.4 MB); `referee/jets.py X 2 65 --prime 1009 --exact-witness` regenerates it. A rank drop at two primes does not on its own certify
the existence or dimension of a characteristic-zero kernel. This applies to the reported higher
degrees as well. [Logs for \(V_1\)](referee/v1.log) · [\(V_2\)](referee/v2.log) · [\(V_3\)](referee/v3.log) ·
[\(X_1\)](referee/x1.log) · [\(X_2\), 1009](referee/x2-1009.log) · [\(X_2\), 1013](referee/x2-1013.log)

At \(D=1,2\), the two axis restrictions first vanish on the entire nonzero jet kernel
at \(t=3,5\) for \(V\) and \(t=13,29\) for \(X\). The \(X_2\) cutoff is exact. On the curve itself the maximum order of a surviving section is 28, and an exact global order-28 section attains it on the axis. Interchanging the axes gives the other witness. [Axis check](referee/axis.log)
The highest-order systems have nonzero restrictions of order \(\nu\) on each of the
other six branches through \(p\). This is exact also for \(X_2\), by a rational
order-64 form that works on all six. Individual forms can have extra components.
A Bézout inequality allowing just the two axes leaves other fixed curves possible.

The conic control is geometric. The restriction of \(DL\) to a smooth degree-2
conic has degree \(2D\). The parameter along the base line is a uniformizer, so
\(t>2D\) forces the conic. On an axis conic with homogeneous root coordinates
\(r_-,e,r_+\), the cover is given by the square roots of \(r_-/e,\ r_+/e,\)
and \((2e+r_-+r_+)/e\). The last numerator is tangent and has even divisor.
The pairs of zeros of \(r_-\), \(r_+\) and \(e\) give six distinct branch points
and three independent classes. Riemann–Hurwitz gives genus 5 on the degree-8
cover. Its \(L\)-degree is 16, so \(t>16D\) forces these axis curves on \(X\).
The conic degree argument also applies to the split conic on \(Y\).
The number-field control has neither step divisible by 7 and does not enter
the 7-adic disk.

## Divisibility and twists

Put \(x=a/(8m),\ y=b/(8m)\), and let \(z_{ij}=i x+j y\) just in this local calculation.
Use \(f(T)=(\sqrt{1+4T}-1)/2\in\mathbf Z[[T]]\), with the Catalan coefficients.
The all-plus roots are \(R_{ij}=1+2f(2z_{ij})\in1+4\mathbf Z[[x,y]]\).
For a line define \(G=(2R_w+R_{\rm left}+R_{\rm right})/4\). The linear term of
\(G-1\) is \(4z_w\), because the endpoint parameters sum to \(2z_w\). For each
higher degree their powers sum to an even polynomial since the endpoint
parameters are congruent modulo 2. Together with the powers of 2 in \(f(2z)\)
this gives \(G-1\in4\mathbf Z[[x,y]]\). Thus
\[
 U=2\sqrt G,\qquad V=(R_{\rm left}-R_{\rm right})/U
 \quad\text{both belong to }2\mathbf Z[[x,y]].
\]
Use \(1+2f((G-1)/4)\) for \(\sqrt G\), a unit with integral inverse.
This proves all-order integrality.

With centre \(e>0\), sign **all eight other roots** to agree with \(e\) modulo 7.
Deck transformations change relative spin signs. On the 7-normalized board,
\(g_L/e\equiv4\), so all relative \(g_L\)-classes are squares at 7. Primitive
line classes lie in \(\{\pm1,\pm2\}\). At 7, 2 is square and \(-1\) is nonsquare,
so all \(g_L\)'s have the same real sign. For distinct entries \(g_L\) has the sign
of its midpoint by \(|x_L|+|y_L|<2|w_L|\). A central line has \(w_L=e>0\).
Thus the five midpoint roots are positive in this normalization.

Use the integer model with \(\tau_L\in\{1,2\}\) the positive square-class
representative of \(g_L\). The primitive factorization and \(g_Lh_L=b_L^2\)
give integer squares \(g_L/\tau_L,\ h_L/\tau_L\). The spin coordinates and their
products can be chosen integral. The bound \(|g_L|,|h_L|<4\sqrt2\,e\) implies
\(|\text{pair coordinate}|<4\sqrt2\,e\). The roots have the smaller bound \(\sqrt2\,e\).

In the common 2,3 root orientation of auxform, the midpoint roots are positive
and the signed roots are all \(1\bmod8\). The \(g_L\)'s are then positive and
\(4\bmod8\), hence all have class 1. The change to the 7-oriented roots affects
just the four index corners. Flipping one endpoint multiplies its line class
by 2. The six non-middle lines are the edges of the complete graph on those
four corners, so its cuts give eight labelled vectors. The two middle lines
keep class 1. Type zero therefore means every \(\tau_L=1\) **after signing at 7**.

The all-plus 7-fibre of the fixed model comes from \((U,V)/\sqrt{\tau_L}\).
For type zero its chosen point \(p\) is rational. For every other admissible
type, fix an embedding of \(\mathbf Q(\sqrt2)\) into \(\mathbf Q_7\).
Its nontrivial automorphism flips the spins indexed by \(\tau_L=2\).
A deck transformation chooses the specified 7-adic branch, and a rational
form has the same order at the two conjugate points. Since \(e\) is a 7-unit
and \(x,y\in7\mathbf Z_7\), order \(t\) gives
\(v_7(F(P)/e^D)=v_7(F(P))\ge t\). The size conclusion requires \(F(P)\ne0\).

The four singleton cuts give orders \(10,45\) at \(D=1,2\), respectively.
The three two-versus-two cuts give \(12,46\). The degree-1 calculation is exact.
The degree-2 values are modular. The first loss is steeper than the report's
range for Klein-invariant examples. [Degree-1 cut log](referee/x1-cuts.log)

## Coefficient cost

Take \(N\) independent ordinary degree-\(D\) monomials and at most
\(k=r\,s(s+1)/2<N\) integer rows for common order \(s\) at \(r\) distinct
geometric points. At a quadratic point take the two coefficient rows in the
basis \(1,\sqrt2\) or \(1,i\), counting both conjugates in \(r\).
Bombieri–Vaaler, dropping the determinantal divisor, gives a nonzero form with
\[
 \log_2\|F\|_1 \le \log_2 N
 +\frac{\sum_{\rm rows}(\frac12\log_2 N+\log_2 H_{\rm row})}{N-k},
\]
where \(H_{\rm row}\) bounds the maximum absolute entry. Retaining only
independent rows can only improve this bound. The \(X_1\) jet has mean row
bit lengths 73.3 at order 22 and 105.6 at order 31, with maxima 79 and 114.
The raw 3.5-bit model is consistent with those averages.

On \(|x|+|y|<1/8\) the all-plus roots have modulus less than \(\sqrt2\)
and positive real parts, so each \(G\) is nonzero and the indicated spin
branches are analytic. The spin identities bound every coordinate on these
charts, including the signed charts below, by \(C=4\sqrt2\) in both embeddings.
Cauchy radii in proportion \(i:(n-i)\) give
\(\log_2 H_{\rm row}\le D\log_2 C+n(3+H_2(i/n))\) for the row \(x^i y^{n-i}\),
where \(H_2\) is binary entropy and the term proportional to \(n\) is zero
for \(n=0\). The asymptotic mean slope is \(3+1/(2\ln2)\).

I used the reported lower count \(N=10139\) at degree 3. At degrees 4 and 5, Riemann–Roch with \(K=3L\), \(L^2=8192\) and \(\chi=10240\) gives 26624 and 51200, and the reported modular ranks supply those many independent monomials. The raw model gives \(\log_{10}e=12.17,15.56,17.69\)
at \(D=3,4,5\), with limiting value 26.90. Cauchy gives \(11.64,14.96,17.03\),
limit 26.03, using \(C\) for real size as well. The real size bound can be
tightened to \(4\sqrt{3/2}\). Distinct line midpoints satisfy \(|ww'|\le1.5e^2\)
since their squares are among \(m,m\pm a,m\pm b\), and only the centre is
repeated. Each spin product is bounded by \(4\sqrt{|ww'|}\). This raises the
degree-4 value to 15.018 at \(s=111\). For the nonzero twists the one-prime
limits are 18.80 (raw) and 18.12 (Cauchy). All apply off the form's zero locus.
The earlier \(10^{27}\)–\(10^{42}\) figures are unsupported by the calculation.
Optimizing an upper bound for a short vector's height gives no upper bound on
what the actual shortest vectors or another construction could achieve.
Replace “ceiling” and “not reachable” by the scope of the calculation.

My exact \(X_1\) LLL form of order 12 has \(\ell^1\)-norm 4932. Its threshold is
\(7^{12}/(4932\cdot4\sqrt2)=10^{5.697\ldots}\), matching the reported row.
[Form and heights](referee/x1.log) · [Cost script](referee/estimates.py) · [Cost log](referee/estimates.log)

## Several primes

A separate form per case is legitimate. Keep \(P\) on one fixed integer model.
At each prime select its branch by the signed trivial roots and relative spin
signs. For a line let \(\sigma_w\) be the limiting midpoint sign and \(\eta=1\)
if the endpoint signs differ. Its signed branch comes from \((U,V)\) by signs
and a possible swap if \(\eta=0\), or by sums and differences if \(\eta=1\),
times \(\lambda_L\) with \(\lambda_L^2=\sigma_w/(\tau_L2^\eta)\).
For example \(2R_w+R_{\rm left}-R_{\rm right}=(U+V)^2/2\).
Products have factor \(\lambda_L\lambda_M\), and \(U,V\in2\mathbf Z[[x,y]]\)
absorb the worst dyadic denominator. Their coefficients are integral in the
lift's field. At 2 the branch is selected by analytic signs, as reduction
modulo 2 alone does not distinguish it. The condition \(1680\mid a,b\) and primitivity make \(e\) a unit at all four primes and give
\(v_\ell(x),v_\ell(y)\ge1\) at each prime, including \(v_2(1680)-3=1\) at 2.
Common order \(s\) at the marked branches gives \(35^s\mid F(P)\), or \(210^s\mid F(P)\).

At 5, \(-1\) is square and 2 is nonsquare. The local fibre condition forces
\(\eta_L\) to match the 2,3 orientation's endpoint parity up to a common bit.
The six edges of the complete graph rule out bit 1. Relative to the 2,3
orientation, the 5-signs are uniform on the four corners and on each opposite
axial pair. The centre is fixed. Of the eight root cases per twist, two have
rational lifts and six have lifts over \(\mathbf Q(i)\) because the midpoint signs
vary. Each has 128 relative spin choices. Hence there are at most \(8\cdot128=1024\)
cases per twist at \(\{7,5\}\), or 8192 overall. At four primes the rational
2 and 3 lifts share one root orientation with two choices per twist.
Each has up to 128 relative spin choices, giving at most \(2\cdot8\cdot128^3=2^{25}\)
cases per twist, or \(2^{28}\) overall. These are upper counts before other
arithmetic or symmetry. Coincident 2 and 3 lifts consume jets at just one point.

The estimates below use Cauchy, equal order \(s\), and the worst-case number
\(r\) of distinct geometric points. The dimension is the same on each twist
by diagonal rescaling over an algebraic closure. Entries are decimal exponents
of the threshold **off the zero locus**. The limit uses \(N\sim4096D^2\) and
optimizes \(s/D\). Put \(s/D\to x_0\sqrt{8192/r}\), with \(0<x_0<1\).
The asymptotic coefficient penalty in bits per degree is
\[
\frac{x_0^2}{1-x_0^2}\left(\log_2 C+
\frac23\left(3+\frac{1}{2\ln2}\right)x_0\sqrt{8192/r}\right).
\]
This is subtracted from \((s/D)\log_2 M-\log_2 C\) for modulus base \(M\).
The 3.5-bit model gives roughly 0.6–1.4 more decimal digits.

| Primes | Twist coverage | \(r\) | \(D=3\) | \(D=4\) | \(D=5\) | Limit of estimate |
|---|---|---:|---:|---:|---:|---:|
| 7, 5 | Type zero | 3 | 15.69 | 19.98 | 22.65 | 34.19 |
| 7, 5 | All | 4 | 13.21 | 16.96 | 19.30 | 29.46 |
| 7, 5, 3, 2 | Type zero | 5 | 21.37 | 26.97 | 30.46 | 45.46 |
| 7, 5, 3, 2 | All | 6 | 19.24 | 24.38 | 27.58 | 41.39 |

Two-point budgeting at \(\{7,5\}\) works when both marks are rational and distinct.
For those type-zero cases the estimates are 19.85, 25.03, 28.26, and 42.13.
Two geometric points for every case would omit conjugates. [Enumeration and estimates](referee/estimates.log)

## Value and verification limits

T7 at \(10^{15}\) would provide a search-free certificate for a subset of the
range already covered by one AI-validated production search for all primitive
boards. The archive has two sources through \(10^{14}\). The one-prime target
adds no height range. A uniform several-prime theorem for eight primitive
progressions could add several decimal orders of magnitude, even at \(D=3\) or 4.
Park T7 and pursue the several-prime version as a **nonvanishing** problem,
starting with \(7,5\) at degree 4 to limit the number of cases. Bombieri–Vaaler
supplies a short form which may vanish at an admissible board. Two short
independent forms may share a curve. The pair approach requires certificates
for common components and for admissible points of the residual finite
intersection. A uniform argument controlling the common zeros of sufficiently
short sections would avoid a separate explicit high-dimensional lattice
calculation for each case. Search record: companion repository `magic-square-curves-lean`, file `literature/EXHAUSTED.md`.

I did not replay the higher-degree profiles of \(V\) or \(X\), the \(Y\) or radical
profiles, larger LLL experiments, the fixed locus away from the tested branches,
the finite intersection in T7, or the search itself. I did not calculate actual
several-prime jet ranks or shortest vectors. The case counts leave open which
tuples are realized by boards and how much arithmetic or symmetry reduces them.
In §4.2 “order exactly \(t\)” should describe a restriction achieved within the
system, with its degree range specified. The claim that the axes are the only
fixed components remains open.

