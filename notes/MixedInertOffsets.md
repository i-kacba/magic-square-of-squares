# Inert prime restrictions on the positive mixed placement

Write the normalized physical offsets as (A,B,A+B,A-B), where (A)
is the doubled corner and (A+B) is the doubled edge. The scale is the
square of the center root (e).

An inert prime is coprime to (e) by primitivity. In lowest terms
(r=n/d), the high projection and the circle give a monic equation in
(r). Clearing denominators and setting (d=0) in the residue field
would give (n^2 e^4=0). Thus the denominator is a unit and the
positive-sign low projection reduces at the same (r).

The two equations used in the residue field are
[
 A^2+2rA(A+B)+(A+B)^2+r^2=1,qquad
 B^2+2(2r^2-1)B(A-B)+(A-B)^2=4r^2(1-r^2).
]
For each of the four offsets (D), the grid gives squares (1+D)
and (1-D).

The Lean tables and all four placement transports prove the following.

- At 7, (A=B=0) and (r=1) or (r=-1) in the field.
  In particular (7mid a) and (7mid b) on the unscaled grid.
- At 11 and 19, (B=0). Both primes divide the same light corner offset.
- At 3, the board square conditions alone give (A=B=0), independent of
  the rank or placement.

For the actual Gaussian row groups, `physical_block_axes` gives a
surjective row classification and matches the sorted words to the
physical columns. Let \(B_0,B_1\) be the aggregate generators of the
two types with a balanced position, and \(B_2,B_3\) the generators of
the two full types. Each \(B_j^4\) lies on a nonzero coordinate axis
modulo 7. The real columns force \(B_0^4,B_1^4\) onto the real axis and
\(B_2^4,B_3^4\) onto the same axis as one another.

`MixedInertOffsetsScan.py` enumerates all inert primes below 500. It
finds no other prime forcing both offsets to vanish in this test. It
also forces (A=0) at 31, (A-B=0) at 43, 67, and 103, and (B=0)
at 107. These further tests are recorded in the scan log. Applying
the quartic square condition leaves the same nonzero triples in this
range.
