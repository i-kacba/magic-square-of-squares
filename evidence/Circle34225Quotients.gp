\\ Enumerate the complete product quotient on two fibers. PARI's upper rank bound is zero.
cert(b,h,expected)={
  my(E=ellinit([0,-(b^2+h^2),0,b^2*h^2,0]),R=ellrank(E),T=elltors(E),G=T[3],O=[0],pts=List(),inside=List());
  if(R[1]!=0 || R[2]!=0 || T[1]!=8 || T[2]!=[4,2],error("unexpected rank or torsion"));
  for(i=0,3, for(j=0,1,
    my(P=elladd(E,ellmul(E,G[1],i),ellmul(E,G[2],j)));
    if(!ellisoncurve(E,P),error("point off curve"));
    listput(pts,P);
    if(P!=O && 0<P[1] && P[1]<b^2,listput(inside,P[1]))
  ));
  if(#Set(Vec(pts))!=8 || Set(Vec(inside))!=[expected] || issquare(expected),error("unexpected interior square"));
  my(s=sqrtint(expected));
  if(!(s^2<expected && expected<(s+1)^2),error("square bound"));
  print([b,h]," rank bounds ",R[1..2]," Cassels obstruction dimension ",R[3]," torsion ",T[2]);
  print("points ",Set(Vec(pts))," interior ",expected," between ",s,"^2 and ",s+1,"^2")
};
main()={print("PARI ",version());cert(31824,34225,740355200);cert(1320,3721,900482)};
iferr(main(),E,print(E);quit(1));
quit(0)
