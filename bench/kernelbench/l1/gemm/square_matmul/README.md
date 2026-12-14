# KernelBench L1 #1: square FP32 GEMM

This package is [#386](https://github.com/ut-infraai/kcert/issues/386) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). It computes `torch.matmul(A, B)` with FP32 `A, B: [4096, 4096]` from `torch.rand`. The upstream model and license are pinned under `upstream/` to KernelBench `423217d9` (SHA-256 `7626d611…`).

**Current status (#445): win, 1.433–1.438×, certified to a proved bound (18.4× the tolerance).** The split-TF32 result is in [split-TF32 results](../split_tf32/README.md#results). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md).

The exact FP32 result follows; #445 supersedes it. **Earlier status: parity (within 1.4%), not a win.** The registered tiled pass is exact, and every output bit matches the pinned Model. Over two seeds and four scopes it runs at **0.986–1.014x** the faster of eager and `torch.compile`; seed 731 gives 7.769 ms against 7.689 ms. Only one of the eight comparisons is above 1, so the result is not a repeatable win. The cap is power, not cycles (below). [#388](../symmetric_matmul/README.md) shares this schedule.

## Source, contract and numerics

The source is the ordered GEMM template of the [irregular package](../irregular_matmul/README.md) at this shape: `Shape(4096, 4096, 4096, 'kernelbench_square_matmul')`. Each output starts at +0 and receives one nearest-even FP32 `math.fma` per increasing K.

The contract takes:
- arbitrary initialized FP32 words in A and B;
- a write-only C separated from both;
- runtime row and K counts `0..4096`, with the column count fixed at 4096.

`source.mlir`, `contract.json` and `witness.json` are the 2x3x5 modeled fixture. `full/` holds the original capacities with a zero-active witness.

**Reference.** torch 2.11.0+cu128 with `allow_tf32=False` and precision `highest`. At this shape `torch.matmul` runs cuBLAS `ampere_sgemm_128x64_nn`, a k-ascending FMA chain per output. On seed 731 the strict source equals eager and compiled PyTorch bit for bit on all 16,777,216 outputs. Against an FP64 product, its largest error is 0.0047, which is 0.045 of the `allclose(1e-4, 1e-4)` bound. No numerical policy is needed (#243).

## Schedule

`contraction.ordered_fp32_tiles` with `[BM,BN,BK,WM,WN,LM,blocks] = [64, 128, 8, 32, 64, 4, 3]`:
- four warps of 32x64;
- 8x8 outputs per thread;
- grid 2,048 by block 128;
- 137 registers and 12,544 B static shared memory.

**Tile sweep.** About 30 registered tiles were swept at this shape; the summary is in `evidence/tile-sweeps`. All were bitwise equal to cuBLAS. The best tiles are within about 1% of cuBLAS, and none is faster in a repeatable way:
- `[48,64,8,48,64,4,8]`, the #8 tile, is about 3% slower; 4096 is not a multiple of 48.
- 12x8 thread tiles cannot divide 4096.
- 16x8 thread tiles need 230+ registers, and their occupancy is too low.

## Results

Medians in ms over 60 interleaved resident samples per operation and scope. Setup, compilation and transfers are excluded.

| Seed | Scope | KDSL | eager | torch.compile | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 731 | device | 7.769 | 7.689 | 7.824 | 0.990x |
| 731 | queued | 7.505 | 7.424 | 7.422 | 0.989x |
| 731 | graph | 7.747 | 7.657 | 7.660 | 0.988x |
| 731 | graph, queued | 7.504 | 7.420 | 7.424 | 0.989x |
| 19 | device | 7.602 | 7.711 | 8.024 | 1.014x |
| 19 | queued | 7.281 | 7.251 | 7.249 | 0.996x |
| 19 | graph | 7.554 | 7.499 | 7.501 | 0.993x |
| 19 | graph, queued | 7.339 | 7.270 | 7.238 | 0.986x |

Each seed's run passed these checks:
- **Pipeline:** public intake, the registered pass, contract-facts emission, a fresh replay in an independent process, and a receipt-bound cubin.
- **Outputs:** all 16,777,216 outputs match the independent CPU ordered-FMA oracle and the pinned Model bit for bit. A 64-sample libm `fmaf` spot check also matches.
- **Memory:** input bytes and the 4096-byte guards are unchanged, both after validation and after timing.
- **Isolation:** no other compute process was on GPU 1 during timing.

**After #393 (alignment facts).** The merged compiler no longer emits 4-byte alignment assumes, which was the only change to the emitted MLIR. The SASS instruction mix is identical: 1,600 FFMA, 100 `LDS.128`, scalar `LDG.E` and 48 `STS`. The global loads stay `ld.global.b32`, not `.nc`. A seed-731 re-run gives 7.392 ms against eager 7.364 ms, 0.991–0.996x, which is within run-to-run noise (`evidence/post393-seed731-*`).

## Where the gap is

Profiles are in `evidence/profile`.

- **Locked base clock (ncu).** The profiled tile is the sibling `[64,128,8,32,64,2,4]` (`LM = 2`), which is within 0.1% of the selected tile in the sweeps. It takes 10.262 M cycles against 10.305 M for cuBLAS, 0.4% fewer. Both run grid 2,048 by block 128 at 97% SM throughput and IPC 2.27–2.28.
- **Sustained, 300 W cap.** cuBLAS holds 1,320–1,335 MHz and the KDSL kernel 1,290–1,305 MHz, at the same power. The KDSL kernel uses about 2–3% more energy per cycle, which is the whole wall-clock gap.
- **Likely cause.** The likely source is ptxas codegen: operand-reuse flags on 1,011 of 1,600 FFMAs, and scalar `LDG.E`/`STS` staging. The tile parameters do not reach these.

This is the power-capped regime #8 hit. There cuBLAS's 64x64 kernel left a 0.8% cycle margin; here the faster `128x64` kernel removes it.

## Small and edge checks

- **Modeled (`check_small.py`).** One 128-thread block is checked for FMA and multiply/add bodies over eight row/K counts, with complete memory equal to `execute_original`. The emission selects the tiled kernel and replays fresh. The model's budget refuses the full 64-row, 9-step count.
- **Native (`tiled_small_cases.json` with the irregular `tiled_small.py`).** 15 multi-block cases (131x259x41 and 256x256x64; FMA and multiply/add) are checked against an nvcc ordered oracle. Inactive bytes and guards are checked too. All pass, with memcheck 0 errors and racecheck 0 hazards.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_square_matmul/tiled.py \
  --output OUT/square-731 --data OUT/data/square-731 --seed 731 --rounds 4 --repetitions 15
python3 bench/problems/kernelbench_standard_matmul/numerics.py --data OUT/data/square-731 \
  --model bench/problems/kernelbench_square_matmul/upstream/1_Square_matrix_multiplication_.py --output OUT/square-731/numerics.json
PYTHONPATH=. python3 -m bench.problems.kernelbench_square_matmul.check_small --output OUT/check-small
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_irregular_matmul.tiled_small \
  --cases bench/problems/kernelbench_square_matmul/tiled_small_cases.json --output OUT/tiled-small
```

`tiled.py` generates the seeded inputs and the CPU oracle in `--data` when they are absent; put them on NFS. Records are listed in `evidence/manifest.json`.
