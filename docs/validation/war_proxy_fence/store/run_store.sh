#!/bin/bash
# STORE / GENERIC-REFILL litmus. Run on one GH200 under a GPU lock. No torch or repo needed.
# Usage: [GPU_LOCK=/path/to/gpu.lock] GPU_UUID=<uuid> bash run_store.sh [PYTHON]
# Writes gh200-store{1,2,3}.json: 10 rounds x 5 forms x 20 launches x 264 CTAs x 4096 stages per process.
# The runner flocks $GPU_LOCK around each child; every wait is bounded (~2 s) and each child has a 120 s timeout.
set -u
D=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}
GPU_LOCK="${GPU_LOCK:-${TMPDIR:-/tmp}/kcert-gpu.lock}"
touch "$GPU_LOCK"
export PYTHONDONTWRITEBYTECODE=1 GPU_LOCK
for i in 1 2 3; do
  nvidia-smi --query-compute-apps=gpu_uuid,pid,used_memory --format=csv,noheader
  "$PY" "$D/run_store.py" batch "$D/gh200-store$i.json" 10 20 4096
  date
done
