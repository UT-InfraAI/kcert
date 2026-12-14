# KernelBench Level 2 #13

ConvTranspose3d → depth mean → bias → channel softmax → tanh → ×2,
at the original `[16, 16, 32, 128, 128]` input shape.

The pipeline sums depth before convolution. The three input planes are the
total depth sum, that total minus the first plane, and that total minus the
last plane. A spatially flipped weight gather and a direct convolution over
these planes replace the full 32-plane transposed convolution.
[DepthMeanPolicy.v](../../../../src/policies/kernelbench_l2_softmax_conv/DepthMeanPolicy.v) proves the
real identity, including boundaries and flattening; `l2c13_exact_model` connects
it to the numerical theorem's reference through the entire model tail.

Both fresh original-shape runs pass all stage traces and complete output
checks. **Win, certified to the evaluator's tolerance:** 8.37–8.40× faster
than the faster eager/compile baseline in device-event timing, and 8.37× in
checked graph replay. The maximum bound/tolerance is 0.30237; the maximum
measured error/tolerance is 0.001270. The independent FP64 identity check agrees
within 1.12e-15. Every numerical premise, input, inactive word and guard is
checked, including post-timing validation.

The selected registered convolution tile is `[64,128,4,32,64,2,1]`: 224 registers
and no stack, compared with 255 registers and 496 stack bytes for the earlier
tile. It preserves the ordered source FMAs.

See the shared results, proofs, records and reproduction commands.
[workload.py](workload.py) supplies the five-stage pipeline;
experiment.py checks and times the original shape;
run.py supplies nine compact modeled/native callers and fresh replay.
