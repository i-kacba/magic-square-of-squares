\\ Second-reader spot check of the pairing values quoted for the foreign-prime examples (REPORT 4.4).
\\ Run: gp -q spotcheck.gp        (PARI/GP; under a second)
\\ Marks on y^2 = x^3 - D^2 x (isomorphic to C: D W^2 = X^3 - X via x = D X, y = D^2 W):
\\   P_i = (M_i, y_i), y_i = product of the row-i roots;  Q_j = (D N_j/S, D^2 y'_j/(S sqrt(DS))).
\\ PARI's ellheight(E,P,Q) is 2<P,Q> (REPORT 3.3). Roots are taken positive.
f(m, S, D, i, j) =
{
  my(row = [m+i*S-D, m+i*S, m+i*S+D], col = [m-S+j*D, m+j*D, m+S+j*D], r, yr = 1, yc = 1, E, P, Q, h, L);
  for(k = 1, 3, if(!issquare(row[k], &r), error("row")); yr *= r; if(!issquare(col[k], &r), error("col")); yc *= r);
  if(!issquare(D*S, &r), error("DS"));
  E = ellinit([-D^2, 0]);
  P = [m+i*S, yr]; Q = [D*(m+j*D)/S, D^2*yc/(S*r)];
  if(!ellisoncurve(E,P) || !ellisoncurve(E,Q), error("marks"));
  h = ellheight(E, P, Q); L = log(m)/2;
  printf("(%d, %d, %d), (i,j)=(%d,%d): 2<P,Q> = %.4f, <P,Q>/L = %.3f, cos = %.3f\n",
         m, S, D, i, j, h, h/2/L, h/sqrt(ellheight(E,P)*ellheight(E,Q)));
}
f(114689702425, 32414237856, 81962634600, -1, 1);
f(108113927325625, 6315454500264, 97448249078400, 1, -1);
quit
