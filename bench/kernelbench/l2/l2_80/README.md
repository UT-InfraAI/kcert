# KernelBench L2 #80: Gemm Max Subtract GELU

Part of [#480](https://github.com/ut-infraai/kcert/issues/480) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)). The pinned upstream model `80_Gemm_Max_Subtract_GELU.py` (KernelBench `423217d9`, SHA-256 `44dff2e3c3e9b014…` in upstream_sha256.txt; not committed, loaded by `kernelbench_l2_common.upstream`) computes `addmm -> max -> sub -> gelu` with `addmm [1024, 8192]x[8192, 8192] +bias` on FP32 inputs from `torch.rand`.

**Historical staged route: win (1.013–1.029x); certified to the evaluator's tolerance through the L1 #26 GELU bound** against the faster of eager PyTorch and warmed `torch.compile(fullgraph=True)`, over 2 seeds × 2 scopes (device events and CUDA-graph replay). The contraction is the exact registered `contraction.ordered_fp32_tiles` with tile `[128, 128, 16, 32, 64, 4, 2]`; every stage uses registered passes only. The shared module, harness and conventions are in kernelbench_l2_gemm.

`torch.max(x, dim=1, keepdim=True)` gives a `[rows, 1]` tensor, whose `mean(dim=1)` is its single value divided by 1, so `x - mean` is +0 for every finite maximum and the output is GELU(+0) = +0. The source computes every step: the maximum, the division by 1, the difference and the declared-erf GELU.

## Checked singleton centering

The pinned model reduces dimension 1 and keeps that dimension, then takes
its mean along the same dimension. The observable model output has shape
`[rows, 1]`. The [singleton-centering proof](../../../../src/analyses/numerics/SingletonCentering.v)
checks the ordered FP32 FMA and bias addition through every active row at
depth at most 8192 when all raw operand magnitudes are below 2^54. A
nonempty partitioned row maximum then selects a finite word. Division by
positive one preserves both zero signs, exact self-subtraction under
round-to-nearest-even produces positive zero, and the declared GELU
word program preserves that positive zero.

The source binder matches the original ordered contraction, both maximum
folds, the singleton mean and declared GELU, with only the final tensor
observed. The runner selects this output-only route in a no-grad scope
after checking the immutable caller's operand shapes and complete bit
ranges. Caller refusal selects the unchanged ordered pipeline. The
ordinary source still handles exceptional maxima and its intermediate
workspaces. When admitted, the timed resident graph has one output fill
launch with no operand reads or guards, and the scan and source checks
run outside timing.

The archived Torch TF32 profile runs a biased cuBLAS ADDMM and one
Triton reduction kernel. Its emitted source divides the row maximum by
positive one and subtracts it from itself. The archived output body still
loads and reduces the complete biased row. This explains why the checked
singleton route can eliminate the contraction as well as the reduction.

```sh
python3 -B -m bench.problems.kernelbench_l2_80.experiment_singleton \
  --upstream "$UPSTREAM" --output "$OUT/singleton"
```

On Vista job `1173564`, the accepted original no-grad caller passed
full, 32-row and zero-row bitwise publication and guard checks on two
seeds. Both eager reference precisions had zero output error. The
candidate achieved **11.345286×** in its slowest matched cell and
**23.768977×** in its slowest matched graph cell. The operand check
and activity validation took 0.806 and 0.235 seconds outside timing.
Native medians, caller scope and receipt hashes

`--build-only` checks both source graphs and lowers the fill without
loading a device. The native runner checks both original seeds, both
Torch reference precisions, the active output prefix, and guards before
and after the direct and graph timings.

## Pipeline

One exact `SourcePipeline` of 3 stages over a shared caller (`x, weight, bias, gemm, partial, out`). `i` is the flat index of the `[1024, 8192]` GEMM output and `c = i mod 8192` its column. The original-shape sources, contracts, compact witnesses and plans are in [stages/original](stages/original); in a fold, `e` is the element and `N` the GEMM width. The small fixture is in [stages/small](stages/small) (dimensions `[16, 32, 8]`, tile `[16, 32, 4, 16, 32, 4, 1]`).

| Stage | Registered plan | Computation |
|---|---|---|
| `gemm` | `contraction.ordered_fp32_tiles` `[128, 128, 16, 32, 64, 4, 2]` | `gemm[r, c] = sum_k x[r, k] * weight[c, k]`: one FP32 `math.fma` per increasing k from +0 (1024 x 8192 x 8192, B transposed) |
| `partial` | `loop.map_output_folds` at `[6]` `[1024, 256]` | 1024 x 256 outputs `(partial)[o*256 + j]`: over `k < 32`, element `e = o*8192 + j*1 + k*256`, a max (`v <= acc ? acc : v`) from -inf of `gemm[e]`, `+ bias[e mod N]` |
| `final` | `loop.map_output_folds` at `[9]` `[32, 32]` | 32 x 32 outputs `(out)[o*32 + j]`: over `k < 256`, element `e = o*8192 + j*256 + k*1`, a max (`v <= acc ? acc : v`) from -inf of `partial[e]`; then `d = t - t/1.0` (the mean over the size-1 dimension) and GELU(`d`) |

## Numerics

The GELU uses the declared `fp32-erf-approx/v1` (#398) in PyTorch's exact-GELU form, as in L1 #26. Relative to the exact GELU `g` of its FP32 input `x`, the L1 #26 policy (`test/local/test_gelu_erf_policy.py`) gives `|Y - g| <= 2^-23 |g| + 2^-22 min(|x|, 6) + 2^-147`, below 1/64 of the evaluator's tolerance; every earlier stage is exact. Label: certified to the evaluator's tolerance, through the L1 #26 GELU bound.

| Seed | Stage words vs trace | vs eager: allclose, largest error / bound, differing words | vs float64 Model: KDSL, eager, compile (error / bound) | compile vs eager |
|---|---|---|---|---|
| 20261026 | 0 of 8,651,776 differ | True, 0, 0 | 0, 0, 0 | True, 0 |
| 20261027 | 0 of 8,651,776 differ | True, 0, 0 | 0, 0, 0 | True, 0 |

## Results

Medians in ms of 40 interleaved resident samples per operation and scope (`resident.measure`: 2 rounds of 20 after 5 warm-ups), in a fresh process per seed. Compilation, setup and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
|---|---|---:|---:|---:|---:|
| 20261026 | device | 8.413 | 8.654 | 8.772 | 1.029x |
| 20261026 | graph | 8.373 | 8.543 | 8.521 | 1.018x |
| 20261027 | device | 8.417 | 8.612 | 8.725 | 1.023x |
| 20261027 | graph | 8.394 | 8.504 | 8.528 | 1.013x |

Every run passed public intake, the registered passes, contract-facts emission, fresh replay of every stage and of the pipeline in separate processes, and receipt-bound cubins; then every workspace and output word matched the independent trace, inputs, parameters and 4096-byte guards were unchanged, and the post-timing recomputation matched again.

**Small checks** (`[16, 32, 8]`, tile `[16, 32, 4, 16, 32, 4, 1]`): 15 modeled cases (5 value families at complete, zero and partial activity), all pass: the candidate pipeline equals the ordered original sources, which equal the independent trace over every caller byte. Natively, 30 runs with 4096-byte external guards at pointer residues [0, 4]: all pass against both.

## Survey estimate

The survey modeled 8.5972 ms (1.021x against its baseline 8.7782 ms, eager; GEMM alone 8.5735 ms from cuBLAS 8.3163 ms / 0.97). Measured (device events, mean of the seeds): KDSL 8.415 ms, faster baseline 8.633 ms, 1.026x; the KDSL time is 0.979x the estimate.

## Reproduce

Fetch the pinned level2 files into a directory of their own (UPSTREAM), as in the survey; `kernelbench_l2_common.upstream` refuses any file whose hash differs.

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
python3 bench/problems/kernelbench_l2_gemm/small.py --problems 80 --output OUT/small [--native]
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
cd EMPTY_DIR && CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_gemm/run.py --problem 80 --upstream UPSTREAM --seed 20261026 --output OUT/run --data OUT/data
```
