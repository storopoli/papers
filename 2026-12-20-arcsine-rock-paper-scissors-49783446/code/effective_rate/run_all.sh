#!/bin/sh
# Reruns the whole computation (about 15 minutes on 11 threads); logs go to ../../data/effective_rate.txt.
# What each program does for Appendix B of the paper (T_m in the comments is the script T_m of the text):
#   B.3   brownian_constants, zero_row (x<=0.002), smallm (m<=12), near1_table (the grid), m0 (included), sum1: rows 1-2 of Table 5
#   B.4   nearm1: row 3          B.5  middle path: row 4
#   B.6   middle far: row 5      B.7  total; tests only: middle region (the lemma on D_m, proved by hand in B.2), tailtest, selftest, endtoend
#   Proposition 4 (not run here): exact_counts.jl for n<=500, finite_dp.jl 2500 420 for n<=2500 (about 45 minutes on 8 threads)
# Usage: ./run_all.sh [threads]     Julia >= 1.10; FastGaussQuadrature for endtoend.jl only, BitIntegers for exact_counts.jl only.
T=${1:-8}; OUT=../../data/effective_rate.txt; export JULIA_PROJECT=.
run() { echo "== $*"; julia -t "$T" "$@" || { echo "FAILED: $*"; exit 1; }; }
{
run brownian_constants.jl; run zero_row.jl; run smallm.jl; run near1_table.jl; run sum1.jl 2500; run nearm1.jl 2500
run middle.jl path 2500; run middle.jl region; run middle.jl far; run total.jl; run tailtest.jl; run selftest.jl; run endtoend.jl
} 2>&1 | grep -v ' / ' | tee $OUT
