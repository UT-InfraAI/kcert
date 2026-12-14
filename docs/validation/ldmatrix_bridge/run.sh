#!/usr/bin/env bash
# ldmatrix bridge litmus (#1697) on the GH200 host. usage: GPU_LOCK=<lock file or -> [PYTHON=python3] ./run.sh [--quick]
# Needs torch with CUDA and libcuda. Writes gh200.json and gh200.log next to this script. The lock is held around
# kernel launches only. The prebuilt cubin is used if present; otherwise it is rebuilt with nvcc (sm_90a).
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
: "${GPU_LOCK:?set GPU_LOCK to the GPU lock file, or - for none}"
py="${PYTHON:-python3}"
cub="$here/litmus.sm90a.cubin"
if [ ! -f "$cub" ]; then nvcc -arch=sm_90a -cubin -O3 -std=c++17 -o "$cub" "$here/litmus.cu"; fi
nvidia-smi --query-gpu=name,driver_version --format=csv,noheader | tee "$here/gh200.log"
nvidia-smi --query-compute-apps=pid,used_memory --format=csv,noheader | tee -a "$here/gh200.log"
"$py" "$here/run.py" "$cub" "$GPU_LOCK" "$here/gh200.json" "$@" 2>&1 | tee -a "$here/gh200.log"
"$py" - "$here/gh200.json" <<'PY'
import json, sys
R = json.load(open(sys.argv[1])); t = R['tests']
dirty = [k for k, v in t.items() if not v['control_clean']]
quiet = [k for k, v in t.items() if v['outcome'] != 'observed']
print(f"{R['device']}: {len(t)} tests; controls not clean: {dirty or 'none'}; hazards not observed: {quiet or 'none'}")
PY
