"""Reproduce the three-shard Gaussian quartic pilot."""
from concurrent.futures import ThreadPoolExecutor
import subprocess
import sys
from run_jobs import odd_primes


def main(index, ps):
    prefix=f"quartic-{index}"
    with open(prefix+".log","w") as out:
        subprocess.run([sys.executable,"-B","quartic_run.py","sample",prefix+".pkl",
                        *map(str,ps),"--seed",str(144+index)],stdout=out,stderr=subprocess.STDOUT,check=True)
    print("finished",prefix,flush=True)


if __name__=="__main__":
    ps=[p for p in odd_primes() if p<400]
    with ThreadPoolExecutor(max_workers=3) as pool:
        list(pool.map(main,range(3),(ps[i::3] for i in range(3))))
