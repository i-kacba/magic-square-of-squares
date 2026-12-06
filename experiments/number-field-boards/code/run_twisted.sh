#!/bin/sh
# twisted boards over Q(sqrt d): centre m <= 1e10 for d = 1,2,3 and m <= 1e9 for squarefree 5 <= d <= 200
cd "$(dirname "$0")/.."
for d in $(seq 1 200); do
  python3 -c "import sys; d=$d; sys.exit(0 if all(d%(p*p) for p in range(2,15)) else 1)" || continue
  M=1000000000; [ $d -le 3 ] && M=10000000000
  nice -n 19 ./code/tzoo $d $M > data/twisted/d$d.txt 2>> data/twisted/log.txt
done
echo ALLDONE >> data/twisted/log.txt
