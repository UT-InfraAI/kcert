# KernelBench Level 2 #89

ConvTranspose3d → MaxPool3d → channel softmax → subtraction → swish → channel maximum,
at the original `[128, 3, 16, 32, 32]` input shape.

The two fresh original-shape confirmations give 7.54–7.56× speedup in device
events and 7.42–7.48× in graph replay against the faster baseline. **Win,
certified to the evaluator's tolerance:** maximum bound/tolerance 0.02324,
measured error/tolerance 0.001403. Both seeds pass pinned eager allclose and every
stage, input, inactive-word, guard and post-timing check.

See the shared proofs, complete records and reproduction commands.
[workload.py](workload.py) supplies the registered pipeline;
experiment.py supplies complete original-shape checks and bounds;
run.py supplies nine compact modeled/native callers and fresh replay.
