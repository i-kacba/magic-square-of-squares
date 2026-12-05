# Finite trace support for the Abel principal relation

Write \(p=u_{\mathrm{eleven}}u_{\mathrm{seed}}(X-x)X\) for the support
polynomial. The actual relation in fractional ideals clears to
\((a)I=(b)J\), where \(f=a/b\). Each of the four factors of \(I\) contains
the affine image of \(p\). Consequently \(p^k\in I\) for
\(k=|n|+|m|\). Membership \(ap^k\in(b)J\) gives a representative of
\(f\) with denominator \(p^k\). The same argument applies to any
\(t\in I\), giving \(ft\) in the affine image of \(J\).
[Affine localization](../lean/MagicSquareResearch/MixedAbelTraceSupport.lean)

Over a characteristic-zero field \(K\), the extended function maps to
the quadratic algebra over \(K(X)\) in the basis \(1,y\).
The image of the localization at \(p\) contains the extended \(f\)
and all constants of \(K\). Thus every finite logarithm
\(L_N(f/c-1)=r_0+r_1y\) has a common representative denominator \(p^j\)
for its two coefficients. For any polynomial \(A\), the reduced
denominator of \(r_1 A\) divides \(p^j\).
[Trace denominator](../lean/MagicSquareResearch/MixedAbelTraceSupportPair.lean)

The algebraically closed version applies the quintic residue theorem
to the finite set of roots of \(p\) and to infinity. In the case
\(K=\overline{\mathbb Q_7}\), the linear factor \(A\) is arbitrary.
[Quintic residue sum](../lean/MagicSquareResearch/MixedAbelTraceSupportGlobal.lean)

The two Hensel roots of each of the anchor charts give a factorization
of \(p\) already over \(\mathbb Q_7\). The denominator therefore splits
there as well. The direct residue sum accepts the Laurent chart
series at those fibres and at infinity. The finite support is exactly
the set formed by the four anchor abscissae and \(x,0\).
[Seven-adic splitting and residue sum](../lean/MagicSquareResearch/MixedAbelTraceSupportSeven.lean)

At an unramified fibre, evaluate the actual function on the chosen
sheet. If some \(t\in I\) becomes a unit power series there, the
identity for \(ft\) makes that evaluation regular. The finite
logarithm and its product with \(A/(2y)\) then have zero residue.
A Mumford factor outside the sheet has at least one generator with
nonzero constant term. On the sheet of ordinate \(-b\), a chart
meeting the fibre at ordinate \(b\ne0\) has the generator \(y-v\)
of constant term \(-2b\). The general regularity version also
applies after local cancellation has been shown by other means.
[Opposite sheet](../lean/MagicSquareResearch/MixedAbelTraceSupportSheet.lean)

The direct sum over \(\mathbb Q_7\) uses the Laurent series supplied
by the chart identification. Using the finite identity in reciprocity
also requires the local multiplicities and the passage to the limit
in \(N\).

## Verification

Lean 4.33.1 checked the five modules with `propext`,
`Classical.choice`, and `Quot.sound`. The workspace used FC revision
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`. These SHA-256 values match
on both machines.

```text
0ac6808d5e06d56f5b85602dde0f2e49715ad74d2b9671c22f89527dc3744988  MixedAbelTraceSupport.lean
08e7e8af684f5ed8bcb43eb3ae376056b2c9a52944b29a7f68cd231bf5c0d6f7  logs/MixedAbelTraceSupport.log
604861f07b3ba53bf9533c1654199e3e5ebfb6ed2bdbc3168b3761cea3c016a5  MixedAbelTraceSupportPair.lean
349840a39df3136da667739dfd88cee7add1aa390e19de232d0ce75dfb514d77  logs/MixedAbelTraceSupportPair.log
f5102553f2b48780492df82619161298d1c7c8cb3b499e190eea177bfe48759d  MixedAbelTraceSupportGlobal.lean
9681b849923f9e5b09c20d9617b69ad8448e0f67dfe019e7d340044fef1b1876  logs/MixedAbelTraceSupportGlobal.log
64dcf783a830c60d730cadbf6ec7bde576b2812af7ff7cac078362e2e43a814b  MixedAbelTraceSupportSeven.lean
fb48f19fbc4801c64eb96c11732c1b722c6ee27d055dd266d169eabb68fe4b88  logs/MixedAbelTraceSupportSeven.log
853892f6f6180de240f44e3897dc2baab474d2b7917680bb36a9dfe0795ec6ea  MixedAbelTraceSupportSheet.lean
6ad48fa68374a6574666366a7d272ae18b2baf915dabdfb062bba42ff3dde092  logs/MixedAbelTraceSupportSheet.log
```

