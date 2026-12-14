#!/bin/bash
# GH200 litmus for the mbarrier phase rule (#1697), second batch. usage: batch.sh   (env: PYTHON with torch; nvcc on PATH, else the prebuilt cubin)
# One process per form, controls first; each writes NAME-FORM.json before the next starts. A control must be clean; a trap
# in a control is a failure, in a hazard form an observation. RING_OVER_TX runs last and is expected to trap: it is the
# first batch's STAGE_RING hazard form unchanged. Exit 1 if a control failed.
cd "$(dirname "$0")" || exit 1
export CC=gcc CXX=g++ NVCC_PREPEND_FLAGS="-ccbin /usr/bin/g++"
nvcc -cubin -arch=sm_90a -std=c++17 phases.cu -o phases.cubin > nvcc.log 2>&1 || { echo "nvcc failed, using the prebuilt cubin"; cp phases-prebuilt-13.0.cubin phases.cubin; }
rc=0
one(){ timeout -k 5 150 "${PYTHON:-python3}" phases.py phases.cubin "$1" "$2" "$1-$2.json" > "$1-$2.log" 2>&1; local r=$?; echo "$1 $2 rc=$r $(tail -n 1 "$1-$2.log")"; sync; return $r; }
for t in STAGE_RING CONVERTER LEAD_WAIT LEAD_TX; do one $t control || rc=1; done
for t in LEAD_TX LEAD_WAIT CONVERTER STAGE_RING RING_OVER_TX; do one $t hazard; done
echo "controls failed: $rc"; exit $rc
