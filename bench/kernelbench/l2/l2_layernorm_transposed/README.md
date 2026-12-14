# KernelBench Level 2 #3 and #34

Both models normalize the last spatial dimension of a transposed convolution.
The channel-wise convolution bias is added before width-wise statistics. #3
then adds its learned scalar, applies affine LayerNorm, averages a 2×2×2
window, and applies GELU. #34 applies affine LayerNorm, GELU, and its fixed
output scale.

- **#3 is now a win** (1.188 / 1.193× events, 1.110 / 1.110× graph), certified
  to a proved bound (991×; measured error 4.54× the tolerance), through the
  tap-exact phase pairs read in place in PHASE_POOL.md (#540).
- **#34 is now a win** (1.142 / 1.153× events, 1.123 / 1.120× graph), certified
  to a proved bound (4,262×), through the paired-phase row runs in
  PHASE_PAIRS.md (#525). The table below is the earlier
  grid-324 mapping of both problems, which was below baseline.
- **#34 on h100@v0, 3D phase route with a fused tail** (#964, not yet measured): `wgmma3d.spec(fused_tail=G)`
  replaces `bias`, `stats` and `normalize_gelu` by one gathered warp-row LayerNorm stage over the eight phase
  planes, certified by `l234_wgmma_fused` in [ChainPolicy.v](../../../../src/policies/kernelbench_l2_layernorm_transposed/ChainPolicy.v). It is behind `--fused-tail` and off by
  default. See study/compiler_requests/l2-34-volume-fused-tail/README.md.

| Problem | Seed | Events | Events ratio | CUDA graph | Graph ratio | Max bound / tol | Max real error / tol |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 20261026 | 6.991 ms | 0.789× | 6.960 ms | 0.749× | 985.53 | 4.4919 |
| 3 | 20261154 | 7.010 ms | 0.788× | 7.002 ms | 0.745× | 990.82 | 4.5375 |
| 34 | 20261026 | 10.254 ms | 0.964× | 10.229 ms | 0.934× | 4170.64 | 17.9821 |
| 34 | 20261154 | 10.280 ms | 0.949× | 10.256 ms | 0.936× | 4261.79 | 18.5198 |

Each ratio compares to the faster of pinned eager and warmed fullgraph
PyTorch in that scope. Both problems pass pinned eager tolerance and are
certified to their proved exact-real bounds. The real-reference and eager
comparisons use separate reference outputs.

## Pass sequence

The registered phase-staged TF32 contraction emits the unbiased NCDHW
convolution. The shifted moments stage computes the bias and optional scalar
addition at each input word. The final stage recomputes the same additions.
This removes a full tensor allocation and a separate bias launch. #3 also
combines normalization, window pooling, and GELU in one stage. The initial
split screens took 10.14 ms for #3 and 11.93 ms for #34 on graphs. The retained
screen evidence records the matched block and grid choices.

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_layernorm_transposed/ChainPolicy.v) composes the phase budget through the bias
operation and the two GELU tails. The shared LayerNorm proof checks the
shifted moments, normalization, and affine steps. The original runner checks
every contraction word against a rounded-product envelope, samples 96 exact
integer budgets per seed, and independently reconstructs every LayerNorm
statistic and output word. Full, partial, zero, poisoned graph replay, and
post-timing checks verify unchanged inputs and guards.

The compact matrix covers uniform, zero, rounding, and special words for
both workloads. Each workload runs 12 modeled and 12 native cases, plus
the compact matrix under memcheck, racecheck, and synccheck. Original-capacity
admission checks accept three legal callers and refuse five illegal ones.
The default statistics source, contracts, bindings, and schedules remain
byte-for-byte equal in 12 historical GEMM GroupNorm configurations.

Evidence manifest

## Cooperative width normalization on GH200

The original #3 has an opt-in route that gathers the eight convolution phases,
adds the channel bias and learned scalar, and normalizes each width row in one
stage. Eight lanes accumulate the mean and centered variance in the declared
FP32 tree. The next stage reads the affine values and accumulates the eight
pool taps in the original order before GELU. The route uses the existing
sealed warp-row LayerNorm pass and the original guard-free volumetric producer.

Both original seeds passed the `1e-2` and literal Torch TF32 tiers. There were
5 and 2 violations of `1e-4`. The weakest whole-model speedup was 1.207× across
both seeds and event and graph timing. All 268,435,456 normalized words and
33,554,432 final words per seed matched the declared source trace bitwise.
Original #3 receipts

```sh
KCERT_WGMMA_CONV3D=1 KCERT_WGMMA_CONV_PREMISED=1 KCERT_WGMMA_CONV_PINGPONG=0 \
  python3 -B -m bench.problems.kernelbench_l2_layernorm_transposed.experiment_shifted3 \
    --full-checks --graph-timing --torch-tf32 --grid 132 --seed 20261026 \
    --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/cooperative-3"
```

The existing #34 G8 tail already performs cooperative normalization. A separate
same-source test reduced its thread block from 128 to 64 and kept the producer,
reduction order and output unchanged. The CTA128 control was faster on both
original seeds. Original #34 receipts

## Retained width-axis LayerNorm tail

The retained variant binds the original materialized-NCDHW bias, statistics,
and affine normalization stages for #3 and #34. Each lane owns a complete
last-axis width row. It folds the shifted population variance in the original
FP32 order, with epsilon 1e−5. Channel bias comes from the original NCDHW
plane, and gamma and beta are indexed by the last spatial coordinate. #3's
scalar bias is included. The result feeds its existing pool and GELU. #34's
retained stage includes its original GELU and output scale.

Both original 32×64×64 output-spatial geometries admitted the mapping at
grid 32768 and block width 128. The modeled cases compare two smaller
geometries against the independent trace, with full, partial, and empty
plane counts. The binder checks the exact sources, contracts, and bindings
before selecting the mapping. Mutation tests change epsilon, the variance
arithmetic, and the affine axis. Source binder ·
[Plane and affine index proof](../../../../src/policies/kernelbench_l2_layernorm_transposed/Persistent.v)

At both pointer residues on GH200, the two smaller source shapes matched
all 1,536 active output words bitwise. Inputs, inactive output, and external
guards remained unchanged. The tests supply materialized convolution output.
Native receipt

```sh
python3 -B test/native/check_persistent_layernorm.py --output "$OUT/retained-layernorm"
```

The original workload experiment accepts `--retained-grid` and an optional
`--retained-block`. The checked pipeline couples the retained width-row
activity with the convolution's active NCDHW planes. It preserves the input
convolution producer and #3's following ordered pool and GELU stages, and
removes the three retired normalization allocations. The original-capacity
H100 pipelines passed checked source replay for full, partial, and empty
plane counts. Native coverage above supplies materialized convolution
outputs to the tail.

```sh
python3 -B -m bench.problems.kernelbench_l2_layernorm_transposed.experiment \
  --problem 34 --retained-grid 32768 \
  --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/retained-34"
```
