"""Re-enumerate with three projective charts and both signs of sweep."""
from fractions import Fraction as F
from pathlib import Path
from subprocess import run
from tempfile import NamedTemporaryFile
from wiring import wiring
from rs import comm_data
here=Path(__file__).resolve().parent
for offset,t in [((0,0),F(19,7)),((0,0),F(-4,7)),((1,0),F(19,7)),((1,1),F(19,7))]:
    a,b=offset
    lines=[(1,i+a,j+b) for i in (-1,0,1) for j in (-1,0,1) if i+a or j+b]
    left,moves,rels=wiring(lines,t=t)
    print('offset',offset,'slope',t,'commutator dimension',comm_data(8,rels)[1],flush=True)
    with NamedTemporaryFile(mode='w',dir=here) as f:
        f.write('8 '+str(len(rels))+'\n'+'\n'.join(' '.join(map(str,r))+' 0' for r in rels)+'\n');f.flush()
        run([here/'todd',f.name,'1000000'],check=True)
