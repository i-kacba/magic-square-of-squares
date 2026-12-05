report(label,coeff)={
  my(e=ellinit(coeff), m=ellminimalmodel(e));
  print(label, " model=", m[1..5], " rank bounds=", ellrank(m)[1..2],
    " torsion=", elltors(m)[1]);
};
report("quotient",[1,0,0,-1,9]);
report("first sextic companion",[0,-2,0,9,648]);
report("second sextic companion",[0,40,0,-368,1024]);

