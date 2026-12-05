\\ Exact rational Cantor replay in the small coordinates of model 01.
F = 3*x*(21-20*x^2)*(80-77*x^2);
modulus = 43^2;
exact_divide(a,b) = {
  my(qr = divrem(a,b));
  if(qr[2] != 0, error("nonzero polynomial remainder"));
  qr[1];
};
reduce_pair(u,v) = {
  my(w,lc);
  if(lift(Mod(F-v^2,u)) != 0, error("input is not on the curve"));
  if(poldegree(u)>2,
    w=exact_divide(F-v^2,u);
    lc=pollead(w);
    if(lc==0 || numerator(lc)%43==0 || denominator(lc)%43==0,error("nonunit leading coefficient"));
    u=w/lc;
    v=-v;
  );
  v=lift(Mod(v,u));
  if(poldegree(u)>2 || pollead(u)!=1 || lift(Mod(F-v^2,u))!=0,error("invalid output"));
  [u,v];
};
inverse_at(a,u) = {
  my(e=gcdext(a,u));
  if(e[3]!=1,error("inverse does not exist"));
  lift(Mod(e[1],u));
};
secant(A,B) = {
  my(u=A[1],v=A[2],U=B[1],V=B[2]);
  my(w=v+u*lift(Mod((V-v)*inverse_at(u,U),U)));
  reduce_pair(u*U,w);
};
tangent(A) = {
  my(u=A[1],v=A[2]);
  my(w=v+u*lift(Mod(exact_divide(F-v^2,u)*inverse_at(2*v,u),u)));
  reduce_pair(u^2,w);
};
reduction(A) = {
  [vector(poldegree(A[1])+1,i,lift(Mod(polcoef(A[1],i-1),modulus))),
   vector(poldegree(A[2])+1,i,lift(Mod(polcoef(A[2],i-1),modulus)))];
};
record(label,A,U,V)={
  my(r = reduction(A));
  if(r!=[U,V],error(Str("residue mismatch at ",label)));
  print([label,r]);
  A;
};
P=[x-1,3];
W=[x,0];
D1W=record("P+W",secant(W,P),[0,1848,1],[0,3]);
D2=record("2P",tangent(P),[1,1847,1],[1063,789]);
D2W=record("2P+W",secant(W,D2),[1682,94,1],[17,707]);
D3=record("3P",secant(D1W,D2W),[1489,829,1],[201,573]);
D4=record("4P",tangent(D2),[787,1804,1],[329,129]);
D7=record("7P",secant(D3,D4),[1451,56,1],[655,106]);
D4W=record("4P+W",secant(D2,D2W),[566,1821,1],[534,658]);
D8=record("8P",tangent(D4W),[1715,287,1],[409,825]);
D15=record("15P",secant(D7,D8),[1281,1770,1],[1782,985]);
D30=record("30P",tangent(D15),[490,1600,1],[1229,669]);
D7W=record("7P+W",secant(D3,D4W),[1055,1057,1],[533,589]);
D15W=record("15P+W",secant(D7W,D8),[1514,702,1],[492,1003]);
D30W=record("30P+W",secant(D15,D15W),[577,1597,1],[315,1063]);
D60W=record("60P+W",secant(D30,D30W),[1318,1454,1],[1757,78]);
D120=record("120P",tangent(D60W),[1584,1751,1],[1610,1413]);
D60=record("60P",tangent(D30),[1132,1210,1],[1336,699]);
D16=record("16P",tangent(D8),[1385,1806,1],[283,1081]);
D31=record("31P",secant(D15,D16),[548,1478,1],[991,1356]);
D61=record("61P",secant(D30,D31),[679,1169,1],[1770,76]);
D121=record("121P",secant(D60,D61),[82,1688,1],[1244,1218]);
D241=record("241P",secant(D120,D121),[71,0,1],[1419,1290]);
D8W=record("8P+W",secant(D4,D4W),[429,632,1],[1406,435]);
D16W=record("16P+W",secant(D8,D8W),[1152,36,1],[1659,1657]);
D31W=record("31P+W",secant(D15,D16W),[1184,431,1],[1044,588]);
D61W=record("61P+W",secant(D30,D31W),[912,1598,1],[953,573]);
D121W=record("121P+W",secant(D60,D61W),[246,631,1],[1815,1198]);
D242W=record("242P+W",secant(D121,D121W),[824,1699,1],[936,1389]);
D483W=record("483P+W",secant(D241,D242W),[0,85,1],[1118,1551]);
sizes=vector(4,i,0);
for(i=1,2,for(j=1,2,my(z=polcoef(D483W[i],j-1));sizes[2*(i-1)+j]=[logint(abs(numerator(z)),10)+1,logint(denominator(z),10)+1]));
print(["digits (num, den), u0/u1/v0/v1",sizes]);
print(["first exact ordinates",D1W[2],D2[2]]);
print(["first exact quotients",exact_divide(F-D1W[2]^2,D1W[1]),exact_divide(F-D2[2]^2,D2[1])]);
print("anchor=483P+W-(P+W)=482P");
quit;

