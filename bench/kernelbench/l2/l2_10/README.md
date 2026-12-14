# KernelBench Level 2 #10

**Win, certified to the proved bound.** The pinned workload applies stride-one ConvTranspose2d, 2×2 MaxPool, Hardtanh, spatial mean, and Tanh.

| Seed | Events speedup | CUDA graph speedup | Max real bound / tolerance | Max real error / tolerance |
| ---: | ---: | ---: | ---: | ---: |
| 20261026 | 1.342× | 1.324× | 72.252 | 1.3137 |
| 20261154 | 1.346× | 1.316× | 72.316 | 1.3153 |

Speedups compare with the faster of pinned eager and warmed fullgraph PyTorch
in each scope. Both seeds pass pinned eager tolerance. The real-reference
columns use the separately evaluated exact-real Model bound.

## Schedule

The existing stride-one pre-layout flips the two weight axes and exchanges the input and output channels. It emits the declared TF32 rounded word for every weight. The guarded padded Conv2d then operates on that layout. Separate exact stages apply bias, MaxPool and Hardtanh, sum along height and width, divide by the spatial count, and apply Tanh.

## Proof and validation

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_10/ChainPolicy.v) composes the published convolution envelope
through the ordered arithmetic. The original runner checks all
536,870,912 convolution words per seed against a rounded-product
envelope and independently checks 96 exact integer TF32 budgets per seed.
The pre-layout is checked word for word, including zero activity because its weight transformation is independent of rows. The two ordered sum paths use the proved forward envelope and exact rounded division. The real reference uses FP64 transposed convolution and the pinned model order.

The original full, partial, zero, poisoned graph replay and post-timing cases
check every intermediate and output word, unchanged inputs, guards and
inactive output. The compact matrix covers 12 modeled and 12 native cases
with uniform, zero, rounding and special values. The same native cases pass
memcheck, racecheck and synccheck. Original-capacity admission accepts three
callers and refuses five illegal callers.

Evidence manifest
