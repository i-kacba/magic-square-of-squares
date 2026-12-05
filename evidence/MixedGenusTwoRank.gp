\\ Exact arithmetic for the 2-descent and the two Chabauty disks.
require(ok, msg) = { if(!ok, error(msg)) };

qclass(a) = {
  my(v = valuation(a, 2), u = lift(Mod(a/2^v, 8)));
  [v % 2, u % 4 == 3, u == 3 || u == 5]
};

kclass(a, i) = {
  my(v = nfeltval(N, a, P[i]), u = a/pi[i]^v);
  concat([v % 2], Vec(lift(Mod(ideallog(N, u, M[i]), 2))))
};

aclass(a, b) = concat(concat(qclass(a), kclass(b, 1)), kclass(b, 2));

rankmod(L) = matrank(Mod(1, 2)*matrix(#L[1], #L, i, j, L[j][i]));

cantor(A, B) = {
  my(u1=A[1], v1=A[2], u2=B[1], v2=B[2], G, H, d, s1, s2, s3, u, v, m);
  G = gcdext(u1, u2); H = gcdext(G[3], v1+v2); d = H[3];
  s1 = H[1]*G[1]; s2 = H[1]*G[2]; s3 = H[2];
  u = u1*u2/d^2;
  require(type(u) != "t_RFRAC", "nonexact composition of u");
  u = u/pollead(u);
  v = (s1*u1*v2+s2*u2*v1+s3*(v1*v2+g))/d;
  require(type(v) != "t_RFRAC", "nonexact composition of v");
  v %= u;
  require((v^2-g) % u == 0, "invalid composed divisor");
  while(poldegree(u)>2,
    m = (g-v^2)/u;
    require(type(m) != "t_RFRAC", "nonexact reduction");
    u = m/pollead(m); v = (-v) % u;
  );
  require((v^2-g) % u == 0, "invalid reduced divisor");
  [u,v]
};

multiple(n, P) = {
  my(R=[1,0]);
  while(n, if(n%2, R=cantor(R,P)); n = n\2; if(n, P=cantor(P,P)));
  R
};

root49(u,h) = {
  my(r);
  for(j=0,6,r=h+7*j; if(subst(u,x,r)%49==0,return(r)));
  error("missing simple root")
};

certificate() = {
  my(B, theta, eta, U, E, FF, F, G, resv, precision, tor, a, qtor, w,
     u, rem, trace, normR, k0, valK, precK, loc, glob, masks, realMasks,
     ord, model, P41, base, lift41, old4, new4, old2, new2, L4, L2, L,
     bad3, bad37, f37, good);
  D = x^4-16*x^3+126*x^2+80*x+1; g = x*D;
  require(poldisc(g) == -2^25*3^3*37 && polisirreducible(D),"quartic evidence");
  B = bnfinit(D,1); N=B.nf;
  require(bnfcertify(B)==1 && B.no==1 && N.disc==-31968 && N.sign==[2,1], "uncertified class group");
  theta=Mod(x,D);
  eta=Mod((5*x^3-81*x^2+659*x+409)/64,D);
  U=bnfisunit(B,theta); E=bnfisunit(B,eta);
  require(#U==3 && #E==3 && abs(U[1]*E[2]-U[2]*E[1])==1 &&
    norm(theta)==1 && norm(eta)==1 && B.tu==[2,-1], "unit generators");
  print("Field discriminant, signature, class number: ",[N.disc,N.sign,B.no]);
  print("Certified unit coordinates: ",[U,E]);

  P=idealprimedec(N,2); bad3=idealprimedec(N,3); bad37=idealprimedec(N,37);
  require(#P==2 && vector(2,i,[P[i][3],P[i][4]])==[[2,1],[2,1]], "dyadic splitting");
  require(#bad3==1 && [bad3[1][3],bad3[1][4]]==[4,1], "3-adic splitting");
  f37=factormod(D,37);
  require(#bad37==2 && Set(apply(pr->[pr[3],pr[4]],bad37))==Set([[2,1],[1,2]]) &&
    Set(vector(matsize(f37)[1],i,[poldegree(f37[i,1]),f37[i,2]]))==Set([[1,2],[2,1]]),
    "37-adic splitting");
  print("Factorization mod 37: ",f37);
  pi=[Mod((7*x^3-115*x^2+929*x+171)/64,D),Mod((-x^3+17*x^2-135*x-9)/32,D)];
  for(i=1,2,
    require(norm(pi[i]) == -2 && idealhnf(N,pi[i])==idealhnf(N,P[i]), "prime generator")
  );
  M=vector(2,i,idealstar(N,idealpow(N,P[i],5),2,2));
  require(vector(2,i,M[i].cyc)==[[2,2,2],[2,2,2]], "dyadic unit groups");

  FF=[x^2+193142*x+959929,x^2+855418*x+774281]; F=FF[1]; G=FF[2];
  resv=valuation(polresultant(F,G),2);
  precision=20-resv;
  require(lift(Mod(F*G-D,2^20))==0 && resv==4 && 20>2*resv && 2*precision>9,
    "Hensel lift precision of the two quadratics");
  require(vector(2,i,nfeltval(N,Mod(F,D),P[i]))==[4,40] &&
    vector(2,i,nfeltval(N,Mod(G,D),P[i]))==[40,4], "factor assignment");
  tor=aclass(1,-theta);
  a=-124;
  require(qclass(subst(g,x,a))==[0,0,0], "rational abscissa over Q2");
  qtor=concat(concat(qclass(subst(F,x,0)),kclass(Mod(F,D),1)),kclass(-theta*Mod(G,D),2));

  u=x^2-30*x-23; rem=g%u; trace=16921152; normR=-236297216;
  require(rem==537248*x+401856 && (rem^2-trace*rem+normR)%u==0 && poldisc(u)!=0,
    "quadratic divisor norm identity");
  k0=751456;
  valK=valuation(k0,2); precK=valuation(k0^2-normR,2)-valuation(2*k0,2);
  require(precK==21 && precK>valK+1 && precK+1>valuation(trace+2*k0,2)+2 &&
    qclass(trace+2*k0)==[0,0,0], "quadratic divisor square lift");
  print("Dyadic root certificate: ",[resv,precision,k0,valK,precK,trace+2*k0]);
  w=aclass(-23,Mod(u,D));
  loc=[tor,aclass(a,a-theta),qtor,w];
  require(rankmod(loc)==4,"local dyadic images do not generate");
  print("Dyadic image basis: ",loc);

  glob=[-1,theta,eta,pi[1]*pi[2]];
  masks=List(); realMasks=List();
  print("Coordinates of global basis: ",apply(z->aclass(1,z),glob));
  for(mask=0,15,
    a=prod(i=1,4,glob[i]^bittest(mask,i-1));
    if(rankmod(concat(loc,[aclass(1,a)]))==4,
      listput(masks,mask);
      if(nfeltsign(N,a)==[1,1],listput(realMasks,mask));
    )
  );
  require(Vec(masks)==[0,1,2,3,4,5,6,7] && Vec(realMasks)==[0,3,4,7], "squareclass intersection");
  print("Global masks after the dyadic and real tests: ",Vec(realMasks));

  good=[5,7,17];
  ord=vector(#good,i,subst(hyperellcharpoly(Mod(1,good[i])*g),x,1));
  require(ord==[32,40,348] && gcd(ord[1],ord[3])==4 &&
    ord[1]%17!=0 && ord[3]%5!=0, "good reduction torsion bound");
  print("Jacobian orders at 5, 7, 17: ",ord);
  model=[x^2-6*x+1,22*x-2];
  require((model[2]^2-g)%model[1]==0 && polresultant(model[1],g)!=0 &&
    rankmod([tor,aclass(1,Mod(model[1],D))])==2,
    "independent rational divisor");
  print("Torsion and rational divisor 2-classes: ",[tor,aclass(1,Mod(model[1],D))]);

  P41=multiple(41,model);
  base=lift(Mod(model,49)); lift41=lift(Mod(P41,49));
  require(base==[x^2+43*x+1,22*x+47] && lift41==[x^2+15*x+8,29*x+5],
    "41D reduction in a regular chart");
  print("D mod 49: ",base); print("41D mod 49: ",lift41);
  old4=root49(base[1],4); new4=root49(lift41[1],4);
  old2=subst(base[2],x,root49(base[1],2))%49;
  new2=subst(lift41[2],x,root49(lift41[1],2))%49;
  require([old4,new4,old2,new2]==[32,11,14,35] &&
    subst(deriv(g),x,2)%7==1 && subst(base[2],x,4)%7==2, "local parameters");
  L4=Mod((new4-old4)/7,7)/4;
  L2=Mod((new2-old2)/7,7);
  L=lift([L4+L2,4*L4+2*L2]);
  require(L==[4,3], "abelian log direction");
  print("Log(40D) / 7 mod 7: ",L);
};

iferr(certificate(), e, print(e); quit(1));
print("Mixed genus two certificate passed");
quit(0);

