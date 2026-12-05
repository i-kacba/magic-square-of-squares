"""Reproduce the staged study using at most six Python workers plus this process."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
from fields import prime_factors
from experiment import TYPES


def odd_primes():
    return [p for p in range(5, 751) if prime_factors(p)==(p,)]


def large_primes():
    xs=[int(x) for x in Path("../symbols/plan6.txt").read_text().split()]
    mod48=sorted({p%48 for p in xs})
    return sorted({min(p for p in range(12000+r-12000%48,16000,48) if prime_factors(p)==(p,))
                   for r in mod48} | {max(y for y in xs if y%48==r) for r in mod48} |
                  {y for y in xs if y>=8000 and y%8 in (1,7)})


def run(args, log):
    with open(log,"w") as out:
        subprocess.run([sys.executable,"-B","experiment.py",*map(str,args)],
                       stdout=out,stderr=subprocess.STDOUT,check=True)
    print("finished",log,flush=True)


def worker(job):
    t, stage, ix = job
    prefix=f"{t}-{stage}{ix}"
    if stage=="local":
        run(["locals",t,prefix+".pkl","--n2",72,"--n3",72,"--signs",2],prefix+".log")
        return
    primes=odd_primes() if stage=="small" else large_primes()
    primes=primes[ix::2] if t=="00000000" else primes
    run(["sample",t,prefix+".pkl",*primes,"--seed",144+ix,"--cap1",8,"--lifts2",5],prefix+".log")


if __name__=="__main__":
    stage=sys.argv[1]
    sel=TYPES if len(sys.argv)==2 else tuple(sys.argv[2:])
    jobs=[(t,stage,ix) for t in sel for ix in range(2 if t=="00000000" and stage!="local" else 1)]
    with ThreadPoolExecutor(max_workers=int(os.environ.get("KSYMBOL_WORKERS",6))) as pool:
        list(pool.map(worker,jobs))
