#!/usr/bin/env bash
# Run a referee script with SageMath's Python, one thread, from inside referee/.
# Example: ./run-sage.sh jets.py V 2 12
set -eu
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
exec nice -n 19 sage -python -B -u "$@"
