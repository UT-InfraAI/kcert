# GH200 batch for the shfl.sync premise. Usage: run.sh DIR_OF_THIS_FOLDER OUT.jsonl  (take the GPU device lock around it; python3 without torch)
# Order: defined cases, then the undefined ones, which may hang: one process each, 60 s timeout, then a health check; stop if that fails.
H=$1; O=$2; P=${PYTHON:-python3}
timeout -k 10 600 $P $H/litmus.py safe >> $O 2>&1 || { echo "safe set failed ($?)" >> $O; exit 1; }
timeout -k 10 600 $P $H/litmus.py safe --cubin $H/sm_90 >> $O 2>&1 || { echo "safe cubin set failed ($?)" >> $O; exit 1; }
for c in $($P $H/litmus.py list); do
  timeout -k 10 60 $P $H/litmus.py $c --cubin $H/sm_90 >> $O 2>&1; r=$?
  [ $r = 0 ] || echo "{\"case\":\"$c\",\"exit\":$r,\"note\":\"124 or 137 = timeout\"}" >> $O
  timeout -k 10 60 $P $H/litmus.py premise_d1_b128 --cubin $H/sm_90 --rounds 1 > /dev/null 2>&1 || { echo "health check failed after $c: stopped" >> $O; exit 2; }
done
echo done >> $O
