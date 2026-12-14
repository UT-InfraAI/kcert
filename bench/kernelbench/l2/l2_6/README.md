# KernelBench Level 2 #6

Conv3d → channel softmax → MaxPool3d → MaxPool3d, at the original
`[128, 3, 16, 32, 32]` input shape.

The two fresh original-shape confirmations give 1.41–1.42× speedup in device
events and 1.25× in graph replay against the faster baseline. **Win, certified
to the evaluator's tolerance:** maximum bound/tolerance 0.06510, measured
error/tolerance 0.0007763. Both seeds pass pinned eager allclose and every stage,
input, inactive-word, guard and post-timing check.

See the shared proofs, complete records and reproduction commands.
[workload.py](workload.py) supplies the registered pipeline;
experiment.py supplies complete original-shape checks and bounds;
run.py supplies nine compact modeled/native callers and fresh replay.
