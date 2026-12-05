# Normal profiles at a squarefree center

For a nonzero normal $c$, sort its four absolute coefficients and divide them by their common gcd. The resulting tuple is one of
((0,1,1,1)), ((0,1,1,2)), ((1,1,1,1)), ((1,1,1,2)), ((1,1,2,2)), ((1,1,2,3)), ((1,2,2,3)), and ((1,2,3,4)).
[Profile and physical theorem](../lean/MagicSquareResearch/SquarefreeProfileCertificate.lean)

The finite certificate covers the 69 nonzero sorted quadruples in $[0,4]^4$. For each quadruple it either accepts the gcd-normalized profile or checks a common column defect on every perpendicular ternary row with at most one zero. The defect is a zero column or two columns equal up to a fixed sign. Lean evaluates the finite table with `decide +kernel`. A separate theorem replays the defect on any row family, after permuting its columns and moving the signs of the normal into the columns.
[Finite table](../lean/MagicSquareResearch/SquarefreeProfileCertificateTable.lean)

On a physical squarefree grid, `physical_kernel_squarefree` supplies the coefficient bound and the relation on all prime rows. Row extremality, nonzero offsets and distinct offset magnitudes give the row and column hypotheses. `physical_squarefree_profiles` uses the actual Gaussian word certificate, and `primitive_grid_squarefree_profiles` constructs that certificate directly from the grid and gives either rank four or an allowed normal. The number of prime factors is unrestricted.
[Kernel audit](../evidence/logs/SquarefreeProfileCertificate.log)
