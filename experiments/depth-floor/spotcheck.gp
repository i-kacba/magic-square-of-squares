\\ Second-reader spot check of REPORT 4.2(d): even multiples of the PART2 1.1 counter-family.
\\ Run: gp -q spotcheck.gp        (PARI/GP; under a second of CPU)
\\ Built from the definitions in PART2 1.1, not from the report's code:
\\   generator G = (3,27) on Y^2 = X(X+24)(X+6); odd multiples kG give X = 3t^2, t = a/b;
\\   F = (t^2+8)(t^2+2)(t^2-4); R1 = (t^2+2, sqrt F), R2 = (-2-16/t^2, 8 sqrt F/t^3) on E_6, i.e. rational points
\\   (F(t^2+2), F^2), (F(-2-16/t^2), 8F^2/t^3) on y^2 = x^3 - (6F)^2 x, moved to E_n, n = sf(2|a^2-4b^2|);
\\   U_i = 2R_i; g_n(R,R') = part of gcd(B(R),B(R')) prime to 2n, x = A/B^2.  Prints log n and log g_n/log n
\\   for [M]U_1, [M]U_2, M = 1, 2, 4.
C = ellinit([0,30,0,144,0]); G = [3,27];
if(!ellisoncurve(C,G), error("G not on curve"));
Bden(x) = my(b); if(!issquare(denominator(x), &b), error("denominator not a square")); b;
strip(g, N) = my(f = factor(g)); prod(i = 1, #f~, if(N % f[i,1], f[i,1]^f[i,2], 1));
{
for(k = 3, 9, if(k % 2 == 0, next);
  my(X = ellmul(C, G, k)[1], t, a, b, F, E6F, R1, R2, n, kk, En, P1, P2, U1, U2, row = []);
  if(!issquare(X/3, &t), error("X/3 not a square")); t = abs(t);
  a = numerator(t); b = denominator(t);
  F = (t^2+8)*(t^2+2)*(t^2-4);
  E6F = ellinit([-(6*F)^2, 0]);
  R1 = [F*(t^2+2), F^2]; R2 = [F*(-2-16/t^2), 8*F^2/t^3];
  if(!ellisoncurve(E6F,R1) || !ellisoncurve(E6F,R2), error("R not on curve"));
  n = core(2*abs(a^2-4*b^2));
  if(!issquare(abs(6*F)/n, &kk), error("class mismatch"));
  En = ellinit([-n^2, 0]);
  P1 = [R1[1]/kk^2, R1[2]/kk^3]; P2 = [R2[1]/kk^2, R2[2]/kk^3];
  if(!ellisoncurve(En,P1) || !ellisoncurve(En,P2), error("map to E_n failed"));
  U1 = ellmul(En, P1, 2); U2 = ellmul(En, P2, 2);
  foreach([1,2,4], M,
    my(V1 = ellmul(En, U1, M), V2 = ellmul(En, U2, M), g);
    g = strip(gcd(Bden(V1[1]), Bden(V2[1])), 2*n);
    row = concat(row, [M, log(g), log(g)/log(n)]));
  printf("k=%d t=%s log n=%.2f  M=1: log g=%.2f ratio=%.3f | M=2: log g=%.2f ratio=%.3f | M=4: log g=%.2f ratio=%.3f\n",
         k, if(k < 9, Str(t), "(19/20-digit quotient)"), log(n), row[2], row[3], row[5], row[6], row[8], row[9]));
}
quit
