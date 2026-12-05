D = x^4-16*x^3+126*x^2+80*x+1;
print("Discriminant of D: ", poldisc(D), " = ", factor(poldisc(D)));
print("D(0), D(-1): ", [subst(D,x,0), subst(D,x,-1)]);

Dstar = sum(j=0,4,polcoef(D,j)*x^j*(1-x)^(4-j));
charts = [D, subst(D,x,x-1), Dstar];
for(i=1,3, F=charts[i]; k=polcoef(F,1)/polcoef(F,3); print("Branch chart ", i, ": ", F, ", reciprocal candidate k = ", k, ", leading check: ", polcoef(F,4)*k^2==polcoef(F,0)));

places = [5,7,11,13];
for(i=1,2, F=(x+1)*D*x^(i-1); print("New quotient ", i); for(j=1,#places, p=places[j]; if(poldisc(F)%p==0,error("bad reduction")); T=hyperellcharpoly(Mod(1,p)*F); print(p,": ",subst(T,variable(T),1))));
