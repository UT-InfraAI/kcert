# GEMM packages: KernelBench L1 #6, #7, #9, #14 and #15

These five packages are part of the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). They were prepared on the CPU while GPU access was paused, then validated and timed on the A100 (physical GPU 1). The ratios are against the faster of eager PyTorch and warmed `torch.compile`, over two seeds (731, 19) and four scopes: device events, queued, CUDA graph and graph-queued.

| L1 | Package | Expression (pinned `423217d9`) | Actual cuBLAS kernel | Strict order vs Model, ratio to the 1e-4 bound | Tile | KDSL vs faster | Label |
|---|---|---|---|---:|---|---:|---|
| #6 | [large K](../large_k_matmul/README.md) | `A[256,524288] @ B[524288,256]` | `ampere_sgemm_128x32_sliced1x4_nn` | 0.80–0.84 (6 seeds) | `[16,32,32,16,32,4,8]` | 0.203–0.207x | **below**: needs split-K |
| #7 | [small K](../small_k_matmul/README.md) | `A[32768,64] @ B[64,32768]` | `ampere_sgemm_128x64_nn` | 0 (bitwise) | `[64,128,8,32,64,4,3]` | 0.967–0.971x | **parity**: ncu ceiling |
| #9 | [tall-skinny](../tall_skinny_matmul/README.md) | `A[32768,32] @ B[32,32768]` | `ampere_sgemm_128x64_nn` | 0 (bitwise) | `[64,128,16,32,64,4,4]` | 0.996–1.010x | **parity**: equal cycles |
| #14 | [upper triangular](../upper_triangular_matmul/README.md) | `triu(triu(A) @ triu(B))`, 4096² | `ampere_sgemm_128x64_nn` + `triu` | 0 (bitwise) | `[64,128,8,32,64,4,3]` | 0.998–1.007x | **parity**: #1 ceiling |
| #15 | [lower triangular](../lower_triangular_matmul/README.md) | `tril(tril(A) @ tril(B))`, 4096² | `ampere_sgemm_128x64_nn` + `tril` | 0 (bitwise) | `[64,128,8,32,64,4,3]` | 0.998–1.008x | **parity**: #1 ceiling |

There is no win. #14 and #15 have the clearest next lever: zero-tile skipping removes 48% of their tiles. It needs the masked epilogue below, which is a shared pass change and is left for later.

## Common source and contract

Each package uses the ordered GEMM template of the [irregular package](../irregular_matmul/README.md) at its pinned shape. Each output starts at +0 and receives one nearest-even FP32 `math.fma` for each increasing K. The contract accepts:
- arbitrary initialized FP32 words in A and B;
- a write-only C that is separated from A and B;
- runtime row and K counts from zero to the capacity, with the column count fixed.

`source.mlir`, `contract.json` and `witness.json` hold the modeled fixture: 2x3x5, or 4x4x4 for the triangular problems. `full/` holds the original capacities with a zero-active witness. `workload.py` here defines the pins, the pinned `get_inputs` sequences and the faithful masked triangular sources.

The inputs follow the pinned `get_inputs` call sequence on the CPU, from one seeded generator. A seeded `torch.Generator` gives the same words as the evaluator's `torch.manual_seed`. The check of 1,000 words was equal, so the evaluator's own trial inputs can be reproduced. Those trial seeds are 734796314, 576165995, 2197670066, 839703249 and 2584932063, from `torch.manual_seed(42)`.

## What ran on the CPU

| Check | Command | Result |
|---|---|---|
| Intake and fresh replay | `check_cpu.py` | Pass. All five `full/` and fixture sources and both masked sources are admitted. Each unscheduled emission replays identically in a fresh process. |
| Modeled source callers | `check_cpu.py` | Pass. There are 112 complete callers: four value families and four (rows, K) counts on each fixture, plus the masked sources. Every caller byte equals an independent host-libm `fmaf` chain. |
| Masked triangular sources | `check_cpu.py` | Intake admits them, and they equal the template sources on triangular `rand` callers. `contraction.ordered_fp32_tiles` refuses them with `unproved-premise`. The generic `loop.map_output_folds` accepts them. |
| Strict-order numerics | `numerics_cpu.py` | Every output at the original shape is checked against a CPU FP64 product. No outputs are sampled. All five meet `atol = rtol = 1e-4`. |
| Candidate schedules | `candidates.py` | 19 tiles are constructed and replayed fresh. Their cubins are built on the CPU and inspected with `cuobjdump`. Three BK≥32 tiles are refused. |
| Modeled schedule callers | `schedule_small.py` | Pass. The 9 distinct built tiles are mapped on one-block neighbouring shapes (rows = BM, columns = BN, K = BK + 1). In 90 complete callers, `execute` equals `execute_original` on every byte. Each emission selects the tiled kernel and replays fresh. The two refused tiles refuse here too. See `evidence/schedule-small.json.gz`. |
| CI | `check_layers`, `check_extraction`, `check_admitted`, cached `check_assumptions` | Pass. The protected-path manifest is left for the coordinator. |

`candidates.py` builds only the CPU half of `runtime.build.source_artifact.build`. That half is lowering, ptxas and cuobjdump. The other half, `inspect_native_limits`, loads the cubin into a CUDA context, so it is a GPU step. The extracted resource check and the receipt-bound `build`/`verify` of `tiled.py` depend on it.

## What ran on the GPU

| Check | Command | Result |
|---|---|---|
| Actual kernels and Model margins | `model_gpu.py` | The kernels are in the table above (`torch.profiler`, eager and `torch.compile`). For #7, #9, #14 and #15 the Model equals the strict source bit for bit. For #6 the ratios against the Model are 0.796–0.840 on the five evaluator trial seeds and seed 731, with no violations. |
| Native edge cases | irregular `tiled_small.py` with `tiled_small_cases.json` and `tiled_small_cases_b4.json` | 42 + 9 multi-block cases over all 10 tiles, FMA and multiply/add. All active outputs match an nvcc ordered oracle. Inactive bytes, guards and inputs are unchanged. memcheck and synccheck give 0 errors, and racecheck gives 0 hazards (`--launch-timeout 0`). |
| Sweep | package `tiled.py`, 1 round x 5 | One short validated run per built tile on seed 731 (`evidence/gpu-sweep-summary` in each package). |
| Matched timing | package `tiled.py` | Two seeds, 4 rounds x 15 (2 x 10 for #6), with complete validation before and after timing. |
| Ceiling | `profile_launch.py` under ncu | One launch each of KDSL and cuBLAS at the locked base clock, for #7 and #9 (`evidence/gpu-ncu-*`). |

The GPU lock was held only by the harnesses around builds, launches, validation and timing. Two sweep runs overlapped other device work: every operation, including PyTorch, took about twice as long. They were re-run or discarded.

## Draft #415

None of the five needs the layouts of draft #415 (`claude/gemm-variants-411`). All five are row-major `A[M,K] @ B[K,N]` in two dimensions, with no transposed, batched or flattened operand. The #9 docstring mentions `(K, M)` operands, but its pinned `get_inputs` makes row-major `A[M,N]` and `B[N,M]`. The only other change in #415 is the `gcd(NT, BN)` B strip width, which admits `BN = 192` tiles. Those tiles did not help #10, so they were not constructed here. Every schedule here uses the pass on current main.

## Pass features that are missing

These are described for later work and are not implemented. They need shared proofs.

1. **Split-K with a fixed join tree (#6).** The strict order allows only one block per output tile, so there are no more than 128 one-warp blocks for 256x256 outputs. The source must instead declare S fixed K slices, each a k-ascending chain from +0, and a fixed join, with a #243 policy. See [#6](../large_k_matmul/README.md#what-split-k-needs).
2. **A masked epilogue (#14, #15).** `GemmSourceTemplate.gm_source_checkb` must accept `cmpi` and `select` with +0 between the K fold and the store. Today the tail must be exactly `cidx = cbase + column`, and the stored word must be the fold result. The printer would store +0 where the mask is false.
3. **Zero-tile skipping (#14, #15).** With the masked epilogue, a tile with every output in the zero triangle can store +0 without staging or FMAs. This is exact for every input, because `select` discards the chain, and loads and FP32 operations have no effects. Skipping K windows inside tiles above the diagonal needs input value facts. The v1 contract cannot state them: it has scalar ranges, initialized byte regions, alignment and separation, but no word values.
4. **Small-K tiles (#7, #9).** The `blocks` hint 4 brought #9 from 0.94x to parity, because 128 registers allow 4 CTAs per SM. #7 stays at 0.97x: the hint gives 126 registers, but it is not faster. Two printer features remain, and neither is needed for parity:
   - The printer double-buffers every K window, and its static shared memory is limited to 48 KB. For example, `[64,128,32,…]` needs 50,176 B and is refused. When `kact <= BK` is known from the contract, one buffer would be sufficient.
   - The epilogue uses scalar `STG.E`, 64 per thread. A 16-byte vector store would cut the store instructions by four for the 4 GiB outputs.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
export CUDA_VISIBLE_DEVICES=
PYTHONPATH=. python3 -m bench.problems.kernelbench_gemm_preload.check_cpu --output OUT/check-cpu
PYTHONPATH=. python3 -m bench.problems.kernelbench_gemm_preload.candidates --output OUT/candidates
PYTHONPATH=. python3 -m bench.problems.kernelbench_gemm_preload.schedule_small --output OUT/schedule-small --tile 64 128 8 32 64 4 3
PYTHONPATH=. python3 -m bench.problems.kernelbench_gemm_preload.collect_evidence --directory OUT
TORCH=<workspace>/alpha-evolve-sparsity/venv/bin/python   # torch 2.11.0+cu128, CPU use only
$TORCH -m bench.problems.kernelbench_gemm_preload.numerics_cpu --problem kernelbench_large_k_matmul \
  --data NFS/data/large-k-731 --output OUT/numerics/large-k-731.json --seed 731 --split 16 128
# GPU 1 (the harnesses take /tmp/kcert-gpu.lock around device work):
export CUDA_VISIBLE_DEVICES=1
$TORCH -m bench.problems.kernelbench_gemm_preload.model_gpu --problem kernelbench_large_k_matmul --data NFS/data/large-k \
  --output OUT/model/large-k.json --seeds 734796314 576165995 2197670066 839703249 2584932063
compute-sanitizer --tool racecheck --launch-timeout 0 --kernel-name kns=kernelbench $TORCH -m \
  bench.problems.kernelbench_irregular_matmul.tiled_small --cases bench/problems/kernelbench_gemm_preload/tiled_small_cases.json --output OUT/edge
$TORCH bench/problems/kernelbench_tall_skinny_matmul/tiled.py --output OUT/9-731 --data NFS/data/tall-skinny-731 --seed 731 --rounds 4 --repetitions 15
ncu --section SpeedOfLight --kernel-name regex:'kernelbench|sgemm' $TORCH -m bench.problems.kernelbench_gemm_preload.profile_launch \
  --problem kernelbench_tall_skinny_matmul --receipt OUT/9-731/candidate/native/build.json
PYTHONPATH=. python3 -m bench.problems.kernelbench_gemm_preload.collect_gpu_evidence --directory OUT
```

`numerics_cpu.py` writes the inputs and the ordered-FMA oracle output through the same `prepare` that the GPU harness reuses. Put `--data` on NFS: #7 and #9 write 4 GiB outputs. The CPU runs take 10–60 s each on a100-host.
