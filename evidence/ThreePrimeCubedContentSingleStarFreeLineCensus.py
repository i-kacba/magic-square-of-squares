"""Check the joint free-component equations over the rational Laurent ring."""
import argparse
from itertools import product
from pathlib import Path
import re

from sympy import expand, groebner, symbols


def remaining():
    source = Path("ThreePrimeCubedContentSingleStarRemaining.lean").read_text()
    table = source.split("theorem remaining_exact : remaining =", 1)[1].split("]", 1)[0]
    codes = [tuple(f"{int(s):04}" for s in row)
             for row in re.findall(r"\((\d+), (\d+), (\d+)\)", table)]
    assert len(codes) == len(set(codes)) == 18
    return codes


def exponents(code):
    p, q, r = code
    if "1" in r:
        q, r = r, q
    assert "1" in q and "1" not in r
    return tuple((int(a),int(b)) if c == "2" else (6-int(a),2-int(b))
                 for a, b, c in zip(p,q,r))


def equations(code, signs):
    x,y = symbols("x y")
    z = [sign*x**a*y**b for sign,(a,b) in zip(signs,exponents(code))]
    return z[2]-z[0]-z[1], z[3]-z[0]+z[1]


def audit(codes):
    x,y,t = symbols("x y t")
    for code in codes:
        unit_ideal_signs = []
        for tail in product((1,-1), repeat=3):
            sig = (1,*tail)
            e,f = equations(code,sig)
            basis = groebner((e,f,t*x*y-1),t,x,y,domain="QQ",order="grevlex")
            if list(basis)==[1]:
                unit_ideal_signs.append(tail)
        print("/".join(code), exponents(code), unit_ideal_signs, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corner", action="store_true", help="print the corner determinant")
    parser.add_argument("start", type=int, nargs="?", default=0)
    parser.add_argument("stop", type=int, nargs="?", default=18)
    args = parser.parse_args()
    codes = remaining()
    if args.corner:
        code = ("1000","0012","0202")
        print(exponents(code))
        x,y = symbols("x y")
        for tail in product((1,-1), repeat=3):
            e, f = equations(code, (1,*tail))
            ec = expand(x**6*y**2*e.subs({x:1/x,y:1/y},simultaneous=True))
            fc = expand(x**6*y**2*f.subs({x:1/x,y:1/y},simultaneous=True))
            print((1,*tail),e,f,expand(e*fc-f*ec),flush=True)
    else:
        audit(codes[args.start:args.stop])
