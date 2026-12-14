#!/bin/bash
# Launch every scan job on the CPU (GPU hidden). Results: results/*.jsonl; logs: logs/*.log
export CUDA_VISIBLE_DEVICES=""
PY="<workspace>/alpha-evolve-sparsity/venv/bin/python -I -B"
D=<home>/dev/kdv/.claude/worktrees/agent-adacf3775c542c78d/outputs/subnormal-scan
S="$D/scan.py"
L1S="20261026 20261027 20261154"
L2S="20261026 20261154"
mkdir -p $D/results $D/logs
$PY $S l1 57 64 58 61 --seeds $L1S --package kernelbench_conv_transpose --out $D/results/l1-ct-a.jsonl > $D/logs/l1-ct-a.log 2>&1 &
$PY $S l1 70 65 68 69 73 74 77 78 79 81 --seeds $L1S --package kernelbench_conv_transpose --out $D/results/l1-ct-b.jsonl > $D/logs/l1-ct-b.log 2>&1 &
$PY $S l1 76 --seeds $L1S --package kernelbench_conv_standard --out $D/results/l1-cs-a.jsonl > $D/logs/l1-cs-a.log 2>&1 &
$PY $S l1 50 54 55 56 59 60 62 63 66 80 --seeds $L1S --package kernelbench_conv_standard --out $D/results/l1-cs-b.jsonl > $D/logs/l1-cs-b.log 2>&1 &
$PY $S l1 67 --seeds 20261025 $L1S --package kernelbench_conv1d --out $D/results/l1-conv1d.jsonl > $D/logs/l1-conv1d.log 2>&1 &
$PY $S l1 87 --seeds $L1S --package kernelbench_pointwise_conv2d --out $D/results/l1-pw.jsonl > $D/logs/l1-pw.log 2>&1 &
$PY $S l2 19 4 1 2 3 5 7 10 11 15 16 17 --seeds $L2S --try-alt --out $D/results/l2-a.jsonl > $D/logs/l2-a.log 2>&1 &
$PY $S l2 20 21 25 26 27 31 32 34 35 36 37 38 42 --seeds $L2S --try-alt --out $D/results/l2-b.jsonl > $D/logs/l2-b.log 2>&1 &
$PY $S l2 43 44 46 47 48 49 52 54 58 60 61 66 67 --seeds $L2S --try-alt --out $D/results/l2-c.jsonl > $D/logs/l2-c.log 2>&1 &
$PY $S l2 73 74 77 78 79 81 87 88 89 90 91 92 93 94 95 100 6 13 --seeds $L2S --try-alt --out $D/results/l2-d.jsonl > $D/logs/l2-d.log 2>&1 &
$PY $S split 1 2 3 6 7 9 10 11 13 16 18 --seeds 42 731 --out $D/results/split.jsonl > $D/logs/split.log 2>&1 &
$PY $S dwsep --seeds 20261026 20261027 20261154 --threads 8 --out $D/results/dwsep.jsonl > $D/logs/dwsep.log 2>&1 &
$PY $S sdpa --seeds 42 731 --threads 16 --out $D/results/sdpa.jsonl > $D/logs/sdpa.log 2>&1 &
wait
echo ALL DONE
