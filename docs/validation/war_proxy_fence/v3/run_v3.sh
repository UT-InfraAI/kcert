#!/bin/bash
# LITMUS v3. Run on one GH200 under a GPU lock. No torch or repo needed.
# Usage: [GPU_LOCK=/path/to/gpu.lock] GPU_UUID=<uuid> bash run_v3.sh [PYTHON]
#   optional env: ROUNDS (default 10), SCALE (launch-count scale, default 1.0)
# Writes gh200-v3-{1,2,3}.json: ROUNDS rounds x 29 forms per process (each form its own child process).
# The runner flocks $GPU_LOCK around each child; every wait is bounded and each child has a 120 s timeout.
set -u
D=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}
GPU_LOCK="${GPU_LOCK:-${TMPDIR:-/tmp}/kcert-gpu.lock}"
touch "$GPU_LOCK"
export PYTHONDONTWRITEBYTECODE=1 GPU_LOCK
for i in 1 2 3; do
  nvidia-smi --query-compute-apps=gpu_uuid,pid,used_memory --format=csv,noheader
  "$PY" "$D/run_v3.py" batch "$D/gh200-v3-$i.json" "${ROUNDS:-10}" "${SCALE:-1.0}"
  date
done
