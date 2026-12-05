\\ Complete rank and torsion computations for the two surviving 3721 twists.
checktwist(d)={
  my(g=60,h=61,E=ellinit([0,-d*(g^2+h^2),0,d^2*g^2*h^2,0]));
  my(r=ellrank(E),T=elltors(E),G=T[3],O=[0],pts=List(),xs=List());
  if(r[1]!=0 || r[2]!=0,error("nonzero or undetermined rank"));
  if(#G!=2,error("unexpected torsion basis"));
  for(i=0,T[2][1]-1,for(j=0,T[2][2]-1,
    my(P=elladd(E,ellmul(E,G[1],i),ellmul(E,G[2],j)));
    if(!ellisoncurve(E,P),error("off-curve torsion element"));
    listput(pts,P);
    if(P!=O && P[2]!=0,listput(xs,P[1]))
  ));
  if(#Set(Vec(pts))!=T[1],error("incomplete enumeration"));
  if(Set(Vec(xs))!=if(d==-1,[-3660,3660],[]),error("unexpected nonbranch point"));
  print("d=",d," ellrank=",r," torsion=",T," nonbranch abscissae=",Set(Vec(xs)))
};
\\ Independent control on the product quotient with X=b^2*w^2.
productcontrol()={
  my(b=1320,h=3721,E=ellinit([0,-(b^2+h^2),0,b^2*h^2,0]),r=ellrank(E),T=elltors(E));
  my(G=T[3],O=[0],pts=List(),xs=List());
  if(r[1]!=0 || r[2]!=0 || T[1]!=8 || #G!=2,error("unexpected product quotient"));
  for(i=0,T[2][1]-1,for(j=0,T[2][2]-1,
    my(P=elladd(E,ellmul(E,G[1],i),ellmul(E,G[2],j)));
    if(!ellisoncurve(E,P),error("off-curve product point"));
    listput(pts,P);
    if(P!=O && 0<P[1] && P[1]<b^2,listput(xs,P[1]))
  ));
  if(#Set(Vec(pts))!=T[1] || Set(Vec(xs))!=[900482] || issquare(900482),
    error("unexpected product abscissae"));
  print("product quotient [0,b^2,h^2] rank=",r," torsion=",T," open-interval abscissae=",Set(Vec(xs)))
};
checkall()={
  print("PARI version ",version());
  checktwist(-1);
  checktwist(-71);
  print("Both twist point sets certified by PARI.");
  productcontrol();
  print("Product control passed.")
};
iferr(checkall(),E,print("Certificate failed ",E);quit(1));
quit(0);
