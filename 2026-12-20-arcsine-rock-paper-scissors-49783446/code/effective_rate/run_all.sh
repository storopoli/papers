#!/bin/sh
# Reruns the whole computation (about 15 minutes on 11 threads); logs go to ../../data/effective_rate.txt.
# Usage: ./run_all.sh [threads]     Julia >= 1.10; BitIntegers and FastGaussQuadrature for the last two steps only.
T=${1:-8}; OUT=../../data/effective_rate.txt; export JULIA_PROJECT=.
run() { echo "== $*"; julia -t "$T" "$@" || { echo "FAILED: $*"; exit 1; }; }
{
run brownian_constants.jl; run zero_row.jl; run smallm.jl; run near1_table.jl; run sum1.jl 500; run nearm1.jl 500
run middle.jl path; run middle.jl region; run middle.jl far; run total.jl; run tailtest.jl; run selftest.jl; run endtoend.jl
} 2>&1 | grep -v ' / ' | tee $OUT
