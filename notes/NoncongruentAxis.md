# Fermat's right-triangle theorem and strict grid positivity

[NoncongruentAxisFermat.lean](../lean/MagicSquareResearch/NoncongruentAxisFermat.lean) proves that a rational right triangle cannot have area one. Clearing the three denominators would give an integral right triangle whose area is a positive rational square. Choose one with least hypotenuse and divide out the gcd of its legs. The primitive parameters satisfy \(m>n>0\). The area is now \(mn(m+n)(m-n)\), with four pairwise coprime positive factors. Each factor is a square. Writing \(m=u^2\), \(n=v^2\), and \(m+n=r^2\), \(m-n=s^2\), gives a smaller triangle with legs \(r+s,r-s\), hypotenuse \(2u\), and area \(v^2\).

If \(s^2,m,t^2\) is a rational square progression with \(m=r^2\) and common difference \(d^2\ne0\), the absolute values of \((t+s)/d,(t-s)/d,2r/d\) are the sides of a rational right triangle of area one. The lemma `no_square_progression` therefore also covers progressions that include zero. The corollary `fourth_power_difference_not_square` gives the specific obstruction in [ThreeRanks.md](ThreeRanks.md). For \(0<L<M\), a square \(M^4-L^4\) would give an area-one triangle with a common denominator \(LM\sqrt{M^4-L^4}\) and numerators \(M^4-L^4,\,2L^2M^2,\,M^4+L^4\).

[NoncongruentAxis.lean](../lean/MagicSquareResearch/NoncongruentAxis.lean) applies this to the two triangles of [TriangleCriterion.lean](../lean/MagicSquareResearch/TriangleCriterion.lean). Write their legs as \((A,B)\) and \((C,D)\), their hypotenuses as \(H,K\), and assume \(HK=e^2\). If \(|A||D|=|B||C|\), the circle equations give \(A^2/H^2=C^2/K^2\). Thus \(AC/e^2=\pm(A/H)^2\). When \(AC\ne0\) and \(e^2\pm AC\) are integer squares, dividing those corners by \(e^2\) would give the forbidden progression centered at \(1\).

The exact identity
\[
  (HK)^2-(|AC|+|BD|)^2=(|A||D|-|B||C|)^2
\]
then gives \(|AC|+|BD|<e^2\), so every entry of the centered grid is strictly positive. In the four-corner criterion use `MagicSquareNoncongruentAxis.grid_pos_of_corner_pair T S eq ha ac`, where `eq` certifies the hypotenuse product, `ha` is the nonzero first leg product, and `ac` certifies the first opposite corner pair.
