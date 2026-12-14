#!/bin/bash
# Build a host-only CuTe oracle: build_oracle.sh <cutlass checkout> <output binary> [source, default cute_gmma_oracle.cpp].
# Only CuTe headers are compiled; no CUTLASS build or script runs.
set -euo pipefail
cutlass="$1"
output="$2"
source="${3:-cute_gmma_oracle.cpp}"
here="$(cd "$(dirname "$0")" && pwd)"
cuda="${CUDA_INCLUDE:-/usr/local/cuda/include}"
g++ -std=c++20 -O1 -w -I"$cutlass/include" -I"$cuda" -o "$output" "$here/$source"
