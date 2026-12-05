\\ Direct genus-one quotients and an independent arithmetic cross-check.
jac(f)={
  my(a=polcoef(f,4),b=polcoef(f,3),c=polcoef(f,2),d=polcoef(f,1),e=polcoef(f,0));
  ellminimalmodel(ellinit([0,c,0,b*d-4*a*e,a*d^2+e*b^2-4*a*c*e]))
};
cert(label,E,r,t)={
  my(h=ellrank(E),T=elltors(E));
  if(h[1]!=r || h[2]!=r || T[2]!=t,error("incomplete certificate: ",label));
  print(label," model ",E[1..5]," rank ",h," torsion ",T)
};
print("PARI version ",version());
for(i=1,2,k=[161/289,240/289][i];cert(["sign + (and sign - by reflection)",k],jac((1-x^2)*(1+k*x)),1,[[2,2],[4,2]][i]);cert(["even quartic",k],jac((1-x^2)*(1-k^2*x^2)),i,[[8,2],[4,2]][i]));
cert("mixed corners on the conic",jac((289*x^2+322*x+289)*(49*x^2+529)),3,[2,2]);
for(i=1,4,d=[-1,119,161,-391][i];cert(["cover",d],ellinit([0,-353*d,0,18496*d^2,0]),0,if(i==1,[4,2],[2,2])));
print("All rank intervals and torsion checks passed.");
