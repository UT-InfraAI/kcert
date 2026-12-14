# KernelBench Level 2 #90

**Win, certified to the proved bound.** The pinned workload applies Conv3d, convolution bias, LeakyReLU, learned channel sum, clamp, and exact-erf GELU.

| Seed | Events speedup | CUDA graph speedup | Max real bound / tolerance | Max real error / tolerance |
| ---: | ---: | ---: | ---: | ---: |
| 20261026 | 1.487× | 1.457× | 62.692 | 3.4475 |
| 20261154 | 1.484× | 1.459× | 62.409 | 3.3960 |

Speedups compare with the faster of pinned eager and warmed fullgraph PyTorch
in each scope. Both seeds pass pinned eager tolerance. The real-reference
columns use the separately evaluated exact-real Model bound.

## Schedule

The guarded NCDHW TF32 convolution uses grid 216. The vector-four exact activation stage adds the convolution bias, applies the FP32 slope word, adds the learned per-channel tensor, clamps to [−1, 1], and evaluates the declared erf GELU.

## Proof and validation

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_90/ChainPolicy.v) composes the published convolution envelope
through the ordered arithmetic. The original runner checks all
440,860,672 convolution words per seed against a rounded-product
envelope and independently checks 96 exact integer TF32 budgets per seed.
The certificate accounts for the difference between the FP32 slope word and 0.2. The exact-real comparator uses FP64 Conv3d, the decimal slope, the pinned learned sum and the real erf GELU.

The original full, partial, zero, poisoned graph replay and post-timing cases
check every intermediate and output word, unchanged inputs, guards and
inactive output. The compact matrix covers 12 modeled and 12 native cases
with uniform, zero, rounding and special values. The same native cases pass
memcheck, racecheck and synccheck. Original-capacity admission accepts three
callers and refuses five illegal callers.

Evidence manifest
