# Level-3 structure: results (2 Dec 2026)

Cells (i,j) ∈ {−1,0,1}², entry m+ia+jb, m=e². Names: A=(1,1), B=(−1,1), C=(−1,−1),
D=(1,−1), N=(0,1), S=(0,−1), Ea=(1,0), W=(−1,0), E=centre. In the Lucas layout,
Ea/W/N/S are the physical corners and A/B/C/D the side midpoints.

## 1. Eisenstein side [proved; checked numerically]
* For every one of the 12 affine lines L=(x,y,z), with σ=x+y+z and w=x+yω+zω²=(x−z)+(y−z)ω:
  σ² + 2N(w) = 3(x²+y²+z²) = 9 r_L², where r_L = e on magic lines and r_L = middle root on
  progression lines. 2|w always (roots odd). 3|w ⇔ x≡y≡z (mod 3). With w=2w', u,v=(3r∓σ)/2:
  uv = 2N(w').
* No shared-norm signature: N(w_L) involves σ_L, not a cell root. A centre prime divides w_L
  only if it divides σ_L. Bremner's three full magic lines (eisenstein_table.py) show unrelated
  split primes. Line contents show up only as inert squares.
* The shared-norm object is quaternionic [computed for e ≤ 61, quat_fourier.py]: every primitive
  point of x²+y²+z²=3e² is ±α(i+j+k)ᾱ for a Hurwitz α with N(α)=e. α is unique up to right
  multiplication by the 6 units of Z[ω]; the + and − images are disjoint. Lines sharing a cell
  differ by left multiplication by Q(i), Q(j) or Q(k), the rotation about that coordinate axis.
  So level 3 (the torus Q(ω) about (1,1,1)) and level 4 (the axis tori Q(i)) meet in the
  non-commutative order of (−1,−1)_Q, not in Q(ζ12).
* Fourier: with X=x̂ over (Z/3)², ŝ=(X∗X)/9 = 9m·δ0 + 3a(ω̄−ω)(δ(1,0)−δ(−1,0))
  + 3b(ω̄−ω)(δ(0,1)−δ(0,−1)). Verified on both controls.

## 2. χ12 sign law [proved; computed]
**Lemma.** If x²+y²=2w² is primitive, then xyw ≡ ±1 (mod 12), i.e. χ12(x)χ12(y)χ12(w)=1.
In general the product is χ12(g), where g is the gcd of the triple.
Proof: x+iy = unit·(1+i)(r+si)², so xy = Re γ⁴ = r⁴−6r²s²+s⁴ and w = r²+s² with r,s of
opposite parity. Then xyw ≡ 1 (mod 4) and xyw ≡ 1 (mod 3) by cases. (Primitive progressions
are automatically prime to 6.) Checked on 31,819 progressions with w ≤ 2·10⁵.
χ12(x) is not a function of x² modulo any N: it needs the same sign of the root at 2 and at 3.
Among characters mod N | 144, this is the only constraint that is not a condition on the
entries modulo N. (The mod 9 one, xyw ≡ ±1 (mod 9), is the affine structure of squares mod 9.)

**Grid consequence.** The 8 progression lines have F2-rank 7. Write χ for χ12 and g_L for the
gcd of the roots on line L. Then χ(e) = χ(g_SN g_CA g_BD g_row+ g_row−), and the same holds
with the columns. If all progression lines are primitive, there are exactly 4 sign patterns:
χ(e)=1, χ(A)=χ(C), χ(B)=χ(D), and χ of every edge root equals χ(A)χ(B). Primes of e are
1 mod 4, so this gives **e ≡ 1 (mod 12)**. Using the known residues, the four physical-corner
roots are all ≡ 1 (mod 24) or all ≡ 17 (mod 24).

**Magic lines have no such law**: χ12(xyze) = +1 on 982 lines and −1 on 976 (1,958 primitive
lines, e ≤ 260). Jacobi's identity η(24τ)³ = Σ(−1)ⁿ(2n+1)q^{3(2n+1)²} gives
Σ_{x²+y²+z²=3e², x,y,z>0} χ12(xyz) = χ₋₄(e)·e. Checked for odd e ≤ 150. This forced cancellation
contrasts with the progression case. In a full grid the law only forces equal χ12-products on
the two parallel broken diagonals.

## 3. Controls
* Bremner (e=425): its single consequence is χ(N)χ(Ea) = χ(5)χ(17) = 1, which holds.
  Contents: SN = 5, CA = 17.
* Grids with ≥7 squares and a square centre, e ≤ 20000: only Bremner's grid and its multiples,
  all consistent. 6-square grids, e ≤ 6000: 10/10 consequences hold.
  The shape whose squares are A,B,C,D,N,S,E (where the centre law bites) has no grid with
  e ≤ 60000.
* K = Q(√17,√321): Φ_K(t) = ∏_{𝔭∤6}(3,t)_𝔭 equals 1 on all 8 progression lines and on e = 5√17.
  The K-version is therefore not violated. Over Q the lemma uses class number 1 and units ±1
  through the canonical primitive lift.

## 4. Assessment
The level-3 constraints found are of two kinds. Some are local (mod 9 cube classes, mod 16).
The others are reciprocity on the integral cone: χ12, a ramified class (3, xyw) evaluated on
primitive lifts. Neither kind can obstruct.
