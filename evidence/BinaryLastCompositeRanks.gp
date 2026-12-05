\\ PARI/GP independent rank and torsion check for the two affine inputs.
e1 = ellinit([0, 1, 0, 2, 1]);
em5 = ellinit([0, -5, 0, 50, -125]);
r1 = ellrank(e1);
rm5 = ellrank(em5);
t1 = elltors(e1);
tm5 = elltors(em5);
print("E_1 rank bounds and witnesses ", r1, ", torsion ", t1);
print("E_-5 rank bounds and witnesses ", rm5, ", torsion ", tm5);
if(r1[1] != 0 || r1[2] != 0 || t1[1] != 3 || !ellisoncurve(e1, [0,1]) || ellorder(e1, [0,1]) != 3, error("Unexpected rational points for E_1"));
if(rm5[1] != 0 || rm5[2] != 0 || tm5[1] != 1, error("Unexpected rational points for E_-5"));
print("Both rational-point inputs verified by PARI/GP.");
