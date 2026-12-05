\\ Independent full 2-Selmer computation for J01: W^2 = Z(Z^2-A)(Z^2-B).
\\ Run from the evidence directory.  gp -q -s 1G EdgeJ01SelmerAudit.gp < /dev/null
\\ Independent of EdgeOtherJacobiansFullTwo: local square classes are read off
\\ from PARI Hilbert symbols (nfhilbert) against selected local bases, local
\\ points are random rational points and random degree-two divisors over Q_v,
\\ class groups are certified with bnfcertify, S-units come from bnfunits.
setrand(20261201);
A = 22411620; B = 22176000;
F = 'Z*('Z^2-A)*('Z^2-B);
Fp = deriv(F,'Z);
SP = [2,3,5,7,11,17];
EXTRA = if(type(EXTRA)=="t_POL", [], EXTRA);   \\ optional additional primes
SP = concat(SP, EXTRA);
PL = concat([0], SP);

K1 = bnfinit(y^2-105,1); K2 = bnfinit(y^2-385,1);
print("bnfcertify 105: ",bnfcertify(K1),"   385: ",bnfcertify(K2));
print("class groups: ",K1.cyc,"  ",K2.cyc);
th1 = Mod(462*y,y^2-105); th2 = Mod(240*y,y^2-385);
Sid(K) = concat(vector(#SP,i,idealprimedec(K,SP[i])));
S1 = Sid(K1); S2 = Sid(K2);
print("S-class groups: ",bnfsunit(K1,S1)[5],"  ",bnfsunit(K2,S2)[5]);
U1 = bnfunits(K1,S1); U2 = bnfunits(K2,S2);
gens(K,U) = vector(#U[1],i,nfbasistoalg(K,nffactorback(K,U[1][i])));
G1 = gens(K1,U1); G2 = gens(K2,U2);
print("generators 105: ",G1); print("generators 385: ",G2);
Qg = concat([-1],SP);
{GL = concat([vector(#Qg,i,[Qg[i],Mod(1,y^2-105),Mod(1,y^2-385)]),
             vector(#G1,i,[1,G1[i],Mod(1,y^2-385)]),
             vector(#G2,i,[1,Mod(1,y^2-105),G2[i]])]);}
N = #GL; print("dim L(S,2) = ",N);

\\ coordinates of an S-unit triple in the basis GL (mod 2)
coords(a) = {
  my(q=a[1], e1=bnfisunit(K1,a[2],U1), e2=bnfisunit(K2,a[3],U2));
  if(#e1==0 || #e2==0, error("not an S-unit: ",a));
  Mod(concat([[q<0], vector(#SP,i,valuation(q,SP[i])), Vec(e1), Vec(e2)]),2)~;
}
normvec(a) = { my(n = a[1]*norm(a[2])*norm(a[3]));
  Mod(concat([n<0], vector(#SP,i,valuation(n,SP[i]))),2)~; }
if(matid(N) != lift(matconcat(vector(N,i,coords(GL[i])))), error("coords"));

\\ local square-class coordinates via Hilbert symbols against a local basis
hbit(s) = (s==-1);
selectbasis(pair, cand, m) = {   \\ pair(c,b) in {+1,-1}
  my(Bs=List(), M=matrix(#cand,0), r=0);
  my(col, M2);
  for(j=1,#cand,
    col = Mod(vector(#cand,i,hbit(pair(cand[i],cand[j]))),2)~; M2=matconcat([M,col]);
    if(matrank(M2)>r, M=M2; r++; listput(Bs,cand[j]));
    if(r==m, break));
  if(r!=m, error("local basis rank ",r," < ",m));
  Vec(Bs);
}
smallK(D) = { my(v=List([-1,3,5,7,13,19]));
  for(j=-6,6, listput(v,1+j*y); listput(v,j+y); listput(v,2*j+1+2*y));
  for(j=1,4, listput(v,1+2^j*y));
  Vec(v); }
localdata = Map();
basisQ(p) = selectbasis((c,b)->hilbert(c,b,p), concat([-1,2,3,5,7,11,13,17,19,23,p],[]), if(p==2,3,2));
basisK(K,G,pr,D) = { my(cand = select(z->z!=0, concat([Vec(G), apply(z->Mod(z,K.pol), smallK(D))])));
  selectbasis((c,b)->nfhilbert(K,c,b,pr), cand, if(pr.p==2, 2+pr.e*pr.f, 2)); }
setupbases() = {
  for(k=2,#PL, my(p=PL[k]);
    mapput(localdata,p,[basisQ(p),
      apply(pr->[pr,basisK(K1,G1,pr,105)], idealprimedec(K1,p)),
      apply(pr->[pr,basisK(K2,G2,pr,385)], idealprimedec(K2,p))]));
}
setupbases();
phi(v,a) = {
  if(v==0, return(Mod(concat([[a[1]<0], apply(s->s<0, nfeltsign(K1,a[2])), apply(s->s<0, nfeltsign(K2,a[3]))]),2)~));
  my(d = mapget(localdata,v), out=List());
  foreach(d[1], b, listput(out, hbit(hilbert(a[1],b,v))));
  foreach(d[2], pb, foreach(pb[2], b, listput(out, hbit(nfhilbert(K1,a[2],b,pb[1])))));
  foreach(d[3], pb, foreach(pb[2], b, listput(out, hbit(nfhilbert(K2,a[3],b,pb[1])))));
  Mod(Vec(out),2)~;
}
\\ expected dim J(Q_v)/2J(Q_v) = dim J(Q_v)[2] + g [v=2] (real: - g)
expdim(v) = { my(r1); if(v==0, r1=polsturm(F); return(r1+(5-r1)/2-1-2));
  #factorpadic(F,v,30)[,1]-1+2*(v==2); }
issqQ(a,v) = { if(a==0, return(0)); if(v==0, return(a>0));
  my(e=valuation(a,v), u=a/v^e); if(e%2, return(0));
  if(v==2, Mod(u,8)==1, issquare(Mod(u,v))); }
\\ at the real place the branch intervals reach |x| = sqrt(A) ~ 4734
randQ(v) = if(v, (random(2001)-1000)/(random(60)+1) * v^(random(5)-2), (random(1200001)-600000)/100);
\\ degree-two divisor over Q_v with Mumford u = Z^2+sZ+t irreducible over Q
deg2(v,s,t) = {
  my(d = lcm(denominator(s),denominator(t)), uw = 'w^2+s*d*'w+t*d^2, E, tau, Ft);
  if(issquare(poldisc(uw)), return(0));
  E = nfinit(uw); tau = Mod('w,uw)/d; Ft = subst(F,'Z,tau);
  if(Ft==0, return(0));
  Ft *= denominator(content(lift(Ft)))^2;   \\ integral, same square class
  if(v==0, if(poldisc(uw)<0, return(1)); return(vecmin(nfeltsign(E,Ft))>0));
  foreach(idealprimedec(E,v), P, if(!iferr(nfislocalpower(E,P,Ft,2), err, 0), return(0)));
  1;
}
localimage(v) = {
  my(m=expdim(v), W=matrix(#phi(v,GL[1]),0), r=0, n1=0, n2=0, tries=0);
  my(ok, pt, x, fx, s, t, c, W2);
  while(r<m && tries<4000, tries++; ok=0;
    if(random(2),
      x=randQ(v); fx=subst(F,'Z,x); if(fx!=0 && issqQ(fx,v), pt=[x,x-th1,x-th2]; ok=1),
      s=randQ(v); t=randQ(v); if(t!=0 && deg2(v,s,t),
        pt=[t, th1^2+s*th1+t, th2^2+s*th2+t]; ok=2));
    if(ok, c=phi(v,pt); W2=matconcat([W,c]);
      if(matrank(W2)>r, W=W2; r++; if(ok==1,n1++,n2++))));
  print("place ",v,": expected dim ",m,", reached ",r," (",n1," degree-1, ",n2," degree-2 generators, ",tries," trials)");
  if(r!=m, error("local image incomplete at ",v));
  W;
}
rows = List();
NM = matconcat(vector(N,i,normvec(GL[i])));
for(i=1,matsize(NM)[1], listput(rows, NM[i,]));
{for(k=1,#PL, my(v=PL[k], W, Ph, Ann, C); W=localimage(v); Ph=matconcat(vector(N,i,phi(v,GL[i])));
  Ann=matker(W~); C=Ann~*Ph; for(i=1,matsize(C)[1], listput(rows, C[i,])));}
CM = matconcat(Vec(rows)~);
rk = matrank(CM);
print("constraint rank ",rk," on ",N," columns; dim Sel_2 = ",N-rk);
SEL = matker(CM);

\\ cross-check against the classes of EdgeOtherJacobians / EdgeJ01SecondDescent
tor0 = [A*B, -th1, -th2];
torA = [-A, subst(Fp,'Z,th1)*(-2*th1), th2^2-A];
torB = [-B, th1^2-B, subst(Fp,'Z,th2)*(-2*th2)];
DP   = [4620, 4620-th1, 4620-th2];
rowE = [70, (35+y)/2+0*th1, 22+0*th2];
rowH = [21, (483-47*y)/2+0*th1, 1+0*th2];
rowR = [30, (15+y)/2+0*th1, 22+0*th2];
insel(a) = matrank(matconcat([SEL,coords(a)]))==matrank(SEL);
print("T0+TA+TB trivial: ", coords(tor0)+coords(torA)+coords(torB)==0*coords(tor0));
print("in Sel: TA ",insel(torA)," TB ",insel(torB)," D_P ",insel(DP)," (70) ",insel(rowE)," (21) ",insel(rowH)," (30) ",insel(rowR));
KN = matconcat([coords(torA),coords(torB),coords(DP),coords(rowE),coords(rowH)]);
{print("span{TA,TB,D_P,(70),(21)} has dim ",matrank(KN),"; (30)=(70)+(21)+known: ",
  matrank(matconcat([KN,coords(rowR)]))==matrank(KN));}
quit;
