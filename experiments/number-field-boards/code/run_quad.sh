#!/bin/sh
# boards with coordinates in Q(sqrt d): >= 7 F-square cells at root height B=12, >= 8 at B=20
cd "$(dirname "$0")/.."
for d in -1 -2 -3 -7 2 3 5 6 7 10 11 13; do
  nice -n 19 ./code/qzoo $d 12 7 > data/quad/d${d}_B12_m7.txt 2>> data/quad/log.txt
  nice -n 19 ./code/qzoo $d 20 8 > data/quad/d${d}_B20_m8.txt 2>> data/quad/log.txt
done
echo ALLDONE >> data/quad/log.txt
