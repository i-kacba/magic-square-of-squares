# A/C for composite Gaussian blocks

Let \(a,c\) be primitive Gaussian integers with coprime odd norms greater than one. The A/C determinant exclusion covers both layouts, all sixteen sign choices and arbitrary prime exponents in either norm.

Primitivity and coprimality give a primitive product \(ac\). Its square has two nonzero coordinates by `EFEComposite.pow_off_axes`, so neither axial factor of the saturated equation can vanish. The same four chart identities give an integral Gaussian value of the small Runge function. The reciprocal symmetry and the odd norms put that value on a coordinate axis and impose the same congruences modulo 64 or 16 as in the prime case.

Choose a prime \(p\mid N(a)\). The split component provided by `EFERunge.exists_split_component` has \(p\equiv1\bmod4\) and sends \(a^2\) to zero. The opposite conjugate and both factors of \(c\) map to units modulo \(p^2\). Hence the phase of \(a\) specializes to zero and the phase of \(c\) to a unit. The sixteen chart evaluations force the same congruence for the square of the integral value as at a prime norm. The existing `EFERungeACFibersBounds` excludes this for the prime \(p\ge5\). Both modules passed the kernel check. The determinant theorem depends on `propext`, `Classical.choice` and `Quot.sound`.

[Determinant theorem](../lean/MagicSquareResearch/EFERungeACComposite.lean) · [Component calculation](../lean/MagicSquareResearch/EFERungeACCompositeFace.lean) · [Lean audit](../evidence/logs/EFERungeACCompositeAudit.log)
