"""Short PARI stages on the degree-28 bitangent field."""
import re
import subprocess
import sys
from pathlib import Path

SOURCE=Path("logs/EFECoordinateRankElimination.log")
def field_stages():
    from cypari2 import Pari
    pari=Pari(48*1024**2,384*1024**2)
    fstr=re.search(r"^eliminant (.+)$",SOURCE.read_text(),re.M).group(1).replace("**","^")
    f=pari(fstr)
    print("input degree",pari.poldegree(f),flush=True)
    red=pari.polredbest(f)
    print("integral polynomial",red,flush=True)
    nf=pari.nfinit(red)
    dis=pari.nfdisc(red)
    print("signature",nf.nf_get_sign(),"field discriminant",dis,flush=True)
    print("field discriminant factorization",pari.factor(dis),flush=True)
    for p in (2,3,599699):
        dec=pari.idealprimedec(nf,p)
        print("prime decomposition (e,f)",p,[(int(pr.pr_get_e()),int(pr.pr_get_f())) for pr in dec],flush=True)
    cls=pari.bnfinit(red)
    print("class invariants",cls.bnf_get_cyc(),flush=True)
    print("certified class group quotient",pari.bnfcertify(cls,1),flush=True)
if len(sys.argv)>1:
    field_stages()
else:
    try:
        subprocess.run([sys.executable,__file__,"field"],check=True,timeout=45)
    except subprocess.TimeoutExpired:
        print("45-second PARI stage budget exhausted",flush=True)

