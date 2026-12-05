# Stage-five exclusions for the three-prime catalogue

Kacper / i-kacba. Schwarz's stage five first excludes six keys at revision
`d35c18fd28ed6606e3d0c26c833c2fc2f8c73491`. Key 389 already has a direct
proof. The other five occur in the thirty-element
`ThreePrimeResidual.Audit.remaining` used for this work.
[Schwarz §8, equation (26)](https://github.com/uwe-schwarz/magic-squares-of-squares/blob/d35c18fd28ed6606e3d0c26c833c2fc2f8c73491/research/prime-support/three-block-p2qr.md#L608-L675) · [Scope replay](../evidence/logs/ThreePrimeStageFiveScope.log)

For a retained triple, orient the columns by conjugation and take the signs
given by the layout. Their signed imaginary parts sum to zero. The surviving
corner has coefficient two after a corner omission. The signed sum of the
squared words is therefore real. Its two matched terms have the form
\(Fz\) and \(F\bar z\), with \(z=C^2\). The exceptional word is divisible
by \(\beta\bar\beta\), and \(F\) contains \(\beta^2\), so reality forces
\(\bar\beta^2\) to divide the sum. The exceptional term vanishes modulo
\(\bar\beta^2\). The other prime norms and the orientation of \(\beta\)
make \(F\) coprime to \(\bar\beta^2\), giving the axis or skew divisibility
of the signed pair. The existing axis and skew comparisons then give
\(N(\beta)^2<N(C)\) and \(N(\beta)<N(C)\), respectively.
[Common proof](../lean/MagicSquareResearch/ThreePrimeStageFiveComparison.lean) · [Binary comparisons](../lean/MagicSquareResearch/ThreePrimeBinaryComparison.lean)

| Key | Signed class | Physical contradiction |
| --- | --- | --- |
| 347 | `I0:0000/0011/01*0` | \(p^2<r\), \(q^2<2p^4\), and \(r^4<2p^3q^2\) give \(p<4\). |
| 1742 | `I2:0000/0101/000*` | Two corner omissions give \(p<r\) and \(r<p\). |
| 2070 | `I2:0000/0110/*000` | The skew and axis comparisons give \(p<r\) and \(r^2<p\). |
| 2151 | `I2:0000/*001/011*` | \(q^2<p\) and \(p^2<2q^2\) give \(p<2\). |
| 2480 | `I2:0000/0101/010*` | The same two corner omissions as for 1742 give \(p<r\) and \(r<p\). |

The row proofs expand the actual named weights, including the orientation
change in column 1 between the two EFE rows. The auxiliary content
inequalities for 347 and 2151 come from the retained common divisors. The
exceptional-edge inequality for 347 uses its two corner words directly.
[Row proofs](../lean/MagicSquareResearch/ThreePrimeStageFiveRows.lean) · [Coupled-event replay](../evidence/logs/ThreePrimeStageFiveEvents.log)

`stage_five_excludes_key` takes catalogue membership and a signed layout.
`certified_square_avoids` applies it to both assignments of the two lower
prime norms in the physical square.
[Catalogue entry](../lean/MagicSquareResearch/ThreePrimeStageFive.lean) · [Kernel log](../evidence/logs/ThreePrimeStageFive.log)
