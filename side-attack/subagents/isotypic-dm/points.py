"""Print every multiplicity >= 3, with maps from each character to its representative."""
from refine import run,affine
from contextlib import redirect_stdout
from io import StringIO
for fam in ['u','t']:
    with redirect_stdout(StringIO()): groups,_=run(fam)
    print('family',fam,' ; columns = target subset, source subset, a, b, c, ordinate multiplier squared')
    for g,n,ls in groups:
        if g!=1 or n<3: continue
        target=tuple(map(int,ls[0]))
        for tag in ls:
            src=tuple(map(int,tag)); a,(b,c),sq=affine(fam,src,target)
            print(ls[0],tag,a,b,c,sq,sep='\t')
