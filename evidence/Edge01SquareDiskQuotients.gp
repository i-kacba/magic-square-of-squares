check(E,P) = {
  if(!ellisoncurve(E,P), error("point is off the curve"));
  print([ellrank(E), ellorder(E,P), ellmul(E,P,2), ellmul(E,P,3)]);
};
E=ellinit([0,-9651,0,23284800,0]);
P=[4620,13860];
check(E,P);
check(ellinit([0,0,0,-420,0]),[-20,-20]);
check(ellinit([0,0,0,-55440,0]),[-231,-693]);
Q=ellmul(E,P,3);
if(!(issquare(Q[1]/4620,&z) && issquare((4851-Q[1])/231,&u) && issquare((4800-Q[1])/180,&v)), error("unexpected square classes"));
print([z,u,v,Mod(z,43),issquare(z)]);
G=[720,110160];
H=[1155,124740];
best=0;
result=[];
for(i=-6,6,for(j=-6,6,if(i || j, \
  T=elladd(E,P,elladd(E,ellmul(E,G,2*i),ellmul(E,H,2*j))); \
  if(#T==2 && T[1]>0 && T[1]<4800 && issquare(T[1]/4620,&z) && numerator(z)!=denominator(z) && denominator(z)%43 && Mod(z,43)==1 && !issquare(z) && issquare((4851-T[1])/231,&u) && issquare((4800-T[1])/180,&v), \
    h=max(numerator(z),denominator(z)); \
    if(!best || h<best, best=h; result=[i,j,z,u,v])))));
print(result);
quit;

