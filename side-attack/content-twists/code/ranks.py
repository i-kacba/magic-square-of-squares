"""Degenerate points on parallel-type twists, decided by rank zero and exact torsion lifting.

A degenerate point on a twist whose non-primitive lines are index rows (contents D_-, D_0, D_+,
odd squarefree) is a point of the plane quartic
        D_-^2 A^4 + D_+^2 B^4 = 2 D_0^2 C^4,      A B C != 0
(primitive conic point R_i = +-D_i A_i^2 on R_-^2 + R_+^2 = 2 R_0^2, see REPORT.md section 6.1).
Its three genus-one quotients are V^2 = u U^4 + v with
   (u,v) = (2D_-^2, 2D_+^2)  U = A/B, V = 2 D_0 C^2 / B^2   (remaining condition V/(2D_0) square)
   (u,v) = (2D_0^2, -D_+^2)  U = C/B, V = D_- A^2 / B^2     (remaining condition V/D_- square)
   (u,v) = (2D_0^2, -D_-^2)  U = C/A, V = D_+ B^2 / A^2     (remaining condition V/D_+ square)
and (U,V) -> (X,Y) = (u U^2, u U V) maps each to E: Y^2 = X^3 + uv X, with X, Y != 0.
E is 2-isogenous to E': Y^2 = X^3 - 4uv X.  If ellrank gives upper bound 0 on E or E', then
E(Q) is its torsion; every torsion point with X Y != 0 is tested for a lift exactly.
Verdict per triple: 'point' (a lift exists), 'none' (some rank-0 quotient has no lift),
'open' (no quotient certified of rank zero).

usage:  python3 ranks.py            (writes ranks.gp, runs `gp`, writes tables/ranks_rows.tsv)
        GP=/path/to/gp python3 ranks.py
"""
import csv, os, re, subprocess, sys
from collections import Counter
from core import LNAME

GP = os.environ.get("GP", "gp")

triples = {}
for r in csv.DictReader(open("tables/census_els.tsv"), delimiter="\t"):
    lines = [LNAME.index(x) for x in re.findall(r"row-1|row0|row\+1|col-1|col0|col\+1|diag|anti", r["lines"])]
    if not all(L in (0, 1, 2) for L in lines):
        continue                    # columns: transposes of the row patterns
    d = [1, 1, 1]
    for L, x in zip(lines, r["contents"].split(",")):
        d[L] = int(x)
    triples[tuple(d)] = f'{r["lines"]} {r["contents"]}'
extra = {(1, 1, 1): "control: trivial square", (239, 1, 1): "control: 239^2+1=2*13^4"}
for p in (577, 3001, 3217, 3433, 4513):
    extra[(1, p, 1)] = "single central (outside range)"
for p in (431, 479, 577, 1151, 1153, 1487, 1583, 1823, 2063, 2111, 2113):
    extra[(p, 1, 1)] = "single outer (outside range)"

GPCODE = r"""
default(parisizemax, 10^9);
allpts(E)={my(T=elltors(E),G=T[3],L=List());
  if(#G==0, return([]));
  if(#G==1, for(k=1,T[2][1]-1, listput(L,ellmul(E,G[1],k))),
            for(a=0,T[2][1]-1, for(b=0,T[2][2]-1, if(a||b,
              listput(L,elladd(E,ellmul(E,G[1],a),ellmul(E,G[2],b)))))));
  Vec(L)};
quot(dm,d0,dp,j)={my(uv=[[2*dm^2,2*dp^2],[2*d0^2,-dp^2],[2*d0^2,-dm^2]][j],u=uv[1],v=uv[2],
    dv=[2*d0,dm,dp][j],E=ellinit([u*v,0]),E2=ellinit([-4*u*v,0]),
    r1=ellrank(E)[2],r2=ellrank(E2)[2],P,X,Y,U,lift=0);
  if(min(r1,r2)>0, return([j,r1,r2,"pos-bound"]));
  P=allpts(E);
  for(k=1,#P, if(#P[k]==2, X=P[k][1]; Y=P[k][2];
     if(X!=0 && Y!=0 && issquare(X/u,&U),
        if(issquare(abs(Y/(u*U))/dv), lift=1))));
  [j,r1,r2,if(lift,"lift","nolift")]};
decide(dm,d0,dp)={my(q=vector(3,j,quot(dm,d0,dp,j)),s="open");
  for(j=1,3, if(q[j][4]=="lift", s="point"));
  if(s=="open", for(j=1,3, if(q[j][4]=="nolift", s="none")));
  [s,q]};
"""


def main():
    keys = sorted(triples) + sorted(set(extra) - set(triples))
    with open("ranks.gp", "w") as f:
        f.write(GPCODE)
        for t in keys:
            f.write(f'print("{t[0]} {t[1]} {t[2]}\\t", decide({t[0]},{t[1]},{t[2]}));\n')
        f.write("quit;\n")
    out = subprocess.run([GP, "-q", "ranks.gp"], capture_output=True, text=True, check=True).stdout
    found = {tuple(map(int, l.split("\t")[0].split())): l.split("\t")[1].strip()
             for l in out.splitlines() if "\t" in l}
    conic = set()
    if os.path.exists("tables/conic_found.tsv"):
        for row in csv.reader(open("tables/conic_found.tsv"), delimiter="\t"):
            conic.add(row[0] + " " + row[1])
    stat = Counter()
    with open("tables/ranks_rows.tsv", "w") as f:
        f.write("D_minus\tD_0\tD_plus\tpattern\tverdict\tquotients[j,rank bound E,rank bound E',lift]\n")
        for t in keys:
            v = found[t]
            verdict = re.match(r'\["(\w+)"', v).group(1)
            label = triples.get(t, extra.get(t))
            if t in triples:
                stat[verdict] += 1
                if label in conic and verdict == "none":
                    sys.exit(f"inconsistent: {t} has a conic point but verdict none")
            f.write(f"{t[0]}\t{t[1]}\t{t[2]}\t{label}\t{verdict}\t{v}\n")
    print("ELS row patterns of the census:", len(triples), dict(stat))
    for t in sorted(set(extra) - set(triples)):
        print("  ", extra[t], t, found[t][:12])


if __name__ == "__main__":
    main()
