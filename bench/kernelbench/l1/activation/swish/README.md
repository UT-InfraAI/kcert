# KernelBench FP32 Swish

This package tracks [issue #332](https://github.com/ut-infraai/kcert/issues/332), part of the wave-3 tracker [#264](https://github.com/ut-infraai/kcert/issues/264). It is the first consumer of the declared approximate operations of [#343](https://github.com/ut-infraai/kcert/issues/343).

The pinned KernelBench Level 1 problem 25 computes `x * torch.sigmoid(x)` on a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`. The input and the output each have 1,610,612,736 elements (6 GiB).
The upstream model, evaluator, license and provenance are pinned to KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The evaluator criterion is `torch.allclose(model, candidate, atol=1e-4, rtol=1e-4)`.

**Status: the target is met with the declared hardware profiles of [#370](https://github.com/ut-infraai/kcert/issues/370).** The registered schedule `loop.parallelize 3145728x128` + `loop.vectorize 4` of the hardware source measured 7.580 ms and 7.572 ms against 7.655 ms and 7.653 ms for warmed, graph-captured `torch.compile` (1.0% and 1.1% faster) and 18.96 ms and 18.94 ms for eager PyTorch, in two evaluator trials. Every output word met the declared policy and the evaluator criterion. The result rests on the hardware model `hw` of profile `a100-fp32-approx-instructions/v1`, written `hw_ex2` and `hw_rcp` below, and on the device premise that the A100 instructions compute a documented model (`a100_fp32_approx_instructions_conformance`; no axioms) ([section](#hardware-profiles-370)).

With the proved software approximations of #343 (no device premise) the target is not met. That schedule passes the same checks and is 2.5 times faster than eager PyTorch, 4.4% faster than a same-arithmetic kernel for the previous strict source, and 0.7% slower than `torch.compile` (7.702 ms against 7.651 ms and 7.704 ms against 7.653 ms in two trials). The [blocker](#blocker) section gives the measured gap.

## Source

[source.mlir](source.mlir) is a 64-element fixture. [workload.py](workload.py) gives the same source at any static capacity, including the original one:

```mlir
%negated = arith.mulf %x, %minus_one : f32
%e = math.exp %negated {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
%denominator = arith.addf %one, %e : f32
%sigmoid = arith.divf %one, %denominator {kcert.arithmetic = "fp32-div-approx/v1"} : f32
%y = arith.mulf %x, %sigmoid : f32
```

- The expression has the PyTorch CUDA sigmoid operation order, `1 / (1 + exp(-x))`, followed by the separate multiplication.
- Both declared operations are fixed graphs of strict primitives with proved bounds ([guide](../../../../../docs/FP32_APPROX_GUIDE.md)). No hardware approximation is used.
- Negation is the exact multiplication by `-1`. Public intake refuses `arith.negf`, an unannotated `math.exp`, unknown profile versions and fast-math flags.
- The caller contract permits any FP32 input encoding, four-byte alignment and an active count from zero through capacity. The output is write-only. Inactive output bytes and allocation tails stay observable.

The native observation is `arithmetic-nan-outputs/v1`. Every non-NaN output must have exact bits. Output NaNs are compared by class.

## Numerical policy

All KDSL stages are exact refinements of this source. The bound below relates the source to the exact Swish `y* = x * s` with `t = exp(-x)` and `s = 1 / (1 + t)`. It uses only the proved bounds `fp32_exp_approx_finite_accuracy` and `fp32_div_approx_finite_accuracy` and one rounding per strict operation (`u = 2^-24`).

1. For `-88.72 < x <= 87`, the exponential `E` is finite with `|E - t| <= 2^-20 t + 2^-125`. Then `|1/(1+E) - s| <= 2^-20 (1+2^-19) s (1-s) + 2^-125`.
2. `D = round(1 + E)` has relative error `u`. For `D < 2^125` the division gives `|S - 1/D| <= 2^-21 / D + 2^-149`. The final product rounds once more.
3. Together: `|Y - y*| <= 6.0e-7 * |y*| + 2^-20 * |x| s (1-s) + 2^-110`. The function `|x| s (1-s)` is at most 0.2241, so the absolute term is below `2.2e-7`.
4. For `x > 87`, `E = +0`, `D = 1`, `|S - 1| <= 2^-21` and `|1 - s| <= exp(-87)`. The relative bound in step 3 still holds.
5. If `D >= 2^125` or `E = +inf` (`x <= -86.64`), the reciprocal class is `+0` and `Y` is a signed zero. Here `|y*| <= |x| exp(x) < 3e-36`.

The source therefore meets `|Y - y*| <= 1e-4 + 1e-4 * |y*|` with a margin of more than 100 times for every finite input. The remaining term is the error of PyTorch itself, which rests on the CUDA `expf` and division accuracy and on the measured agreement below. It is not a KDSL proof obligation.

[test/local/test_swish_reference.py](../../../../../test/local/test_swish_reference.py) checks the step 3 budget exactly. It uses rational source values and an 80-digit decimal `exp` on 12,000 sampled inputs. The complete original-shape comparisons measured a maximum absolute difference of `1.19e-7` and a maximum relative difference of `3.35e-7` between the KDSL output and the eager and compiled PyTorch models.

## Independent references

- [workload.py](workload.py) has a Python trace that uses NumPy FP32 operations and the host `fmaf`. It agrees with the shared approximate fixtures word for word.
- oracle.c is a separate C trace for complete outputs. It uses SSE scalar arithmetic, `fmaf` and `-ffp-contract=off`. [oracle.py](oracle.py) builds it and checks it against the Python trace on 400,000 words before each use.

## Registered schedule and results

Start from the source at the original capacity, `fixture(FULL)`:

```python
compiler.apply(compiler.propose('loop.parallelize', [4], integers=[3145728, 64]))
compiler.apply(compiler.propose('loop.vectorize', [11], integers=[4]))
```

- Both passes are existing registered passes. The schedule space for this elementwise source is `loop.parallelize` with `(grid, block)` and `loop.vectorize` with width 4. `index.narrow_readonly` and `loop.unroll_hint` do not apply.
- The experiment reconstructs every candidate in a fresh process. It builds the candidate with the pinned `baseline` recipe.
- The PTX has `v4` global loads and stores, 65 `fma.rn.f32` and no `div`, `rcp`, `.approx`, `.ftz` or `ex2` operation. The binary uses 31 registers and no stack, local or shared memory.

### Complete original-shape checks

Each run uses one correctness trial of the pinned evaluator. The input is generated on the host with `torch.rand` and copied to the device. No tensor is written to disk.

| Trial | Seed | Input SHA-256 |
| --- | ---: | --- |
| 0 | 734796314 | `277685533332404cf21c215b2ee72fd8dba3b2e4df69dfb921719f1afa619943` |
| 1 | 576165995 | `b257f4e529c554a3d2fb601f8223d73970456181d54956a2d95a053e042aad7d` |

- For the three registered vector schedules, every KDSL output word equals the C trace for all 1,610,612,736 outputs. The same is true for an active count of 1,610,612,699.
- The input bytes, the inactive output bytes and both 32-byte allocation tails stay unchanged.
- The eager and compiled models pass the evaluator `allclose` against the KDSL output, before and after graph capture. Captured outputs are poisoned before an independent replay and then checked again.

### Matched measurements

The table gives median CUDA-event times in milliseconds on A100 GPU 1. Each operation has 32 randomized, interleaved samples per trial. A captured row times one replay of a CUDA graph that contains the complete operation. Builds, transfers, checks and compilation are excluded.

| Operation | Trial 0 captured | Trial 0 uncaptured | Trial 1 captured | Trial 1 uncaptured |
| --- | ---: | ---: | ---: | ---: |
| **KDSL vector `3145728x64`** | **7.702** | 7.706 | **7.704** | 7.711 |
| KDSL vector `1572864x128` | 7.710 | 7.709 | 7.710 | 7.709 |
| KDSL vector `786432x128` | 7.806 | 7.804 | 7.804 | 7.804 |
| `torch.compile(Model)` | 7.651 | 8.055 | 7.653 | 8.000 |
| Eager `Model` | 18.947 | 19.078 | 18.958 | 19.074 |

The captured KDSL minimum (7.687 ms) is above the captured `torch.compile` maximum (7.678 ms) in both trials. The uncaptured `torch.compile` rows include host dispatch inside the event interval and are not a device-time comparison.

### Blocker

These rows come from explicitly unverified prototypes in the same matched scopes. They are not compiler output and support no accepted result.

| Unverified prototype, trial 0 / trial 1 captured (ms) | Arithmetic | Launch | Time |
| --- | --- | --- | ---: |
| Same arithmetic as the KDSL source, by hand | proved graphs | grid-stride `1572864x128` | 7.711 / 7.707 |
| Same arithmetic | proved graphs | two `float4` per thread, no loop | 7.722 / 7.717 |
| Hardware `ex2.approx` and `div.approx` | no proof | grid-stride `1572864x128` | 7.726 / 7.728 |
| Hardware `ex2.approx` and `div.approx` | no proof | two `float4` per thread, no loop | **7.614 / 7.614** |
| Previous strict `fp32-exp-software/v2` source | strict | grid-stride `786432x128` | 8.054 / 8.069 |
| `torch.compile(Model)` (Triton, `ex2.approx` + `div.full`) | no proof | two `float4` per thread, no loop | 7.651 / 7.653 |

- The registered KDSL emission is as fast as a hand-written kernel with the same arithmetic.
- A separate launch sweep found the best copy at 7.60 ms. With the proved arithmetic, no launch shape was faster than 7.70 ms. A leaner variant (degree-5 polynomial, two quadratic Newton steps, one fewer multiplication) reached 7.717 ms. A variant with no special-value guards reached 7.74 ms. The guards are therefore not the cost.
- Only the combination of hardware approximations and a Triton-like launch beats `torch.compile`, by 0.5%. Neither part helps alone.

#### Two packets per thread with the proved arithmetic

A follow-up run asked whether the second load in flight, rather than the hardware approximations, makes the 7.614 ms row fast. Three hand kernels run the proved graphs (FORM 1) with two `float4` packets per thread. The SASS of `proto_two_loads` and `proto_two_adjacent` issues both `LDG.E.128` before the first FMA. `proto_stride_two` issues the second load after 8 of the first packet's FMAs (patterns). All of these kernels passed the complete original-shape checks for both active counts, in both trials (run 0, run 1).

| Captured median (ms), trial 0 / trial 1 | Time |
| --- | ---: |
| KDSL vector `3145728x64` (registered) | 7.704 / 7.703 |
| Proved graphs, two loads `base`, `base+128`, no loop (`1572864x128`) | 7.727 / 7.720 |
| Proved graphs, grid-stride, packets `i` and `i+stride` per iteration | 7.692 / 7.691 |
| Proved graphs, one packet, grid-stride | 7.709 / 7.708 |
| Proved graphs, two adjacent packets, no loop | 8.649 / 8.642 |
| Hardware `ex2.approx` and `div.approx`, two loads, no loop | 7.617 / 7.618 |
| `torch.compile(Model)` | 7.654 / 7.655 |

The second packet in flight is worth at most 0.2% (7.709 to 7.692 ms) with the proved arithmetic. No proved shape reaches `torch.compile`, whose time is 0.5% lower. The hardware approximations take 1.4% off the same Triton-like launch (7.727 to 7.617 ms). The remaining gap is therefore the arithmetic cost, not the transport.

Registered schedules probed on a 4096-element fixture (results):

- `loop.vectorize` with width 8 is refused (`unproved-premise`). Width 4 is the only admitted width.
- `loop.unroll_hint` on the mapped packet loop is refused, both after `loop.vectorize` and before it, as is `loop.parallelize` after an unroll or `loop.tile_serial` of the serial source. `memory.load.hoist` does not apply because the load is the first body instruction. `gpu.coarsen_participants` is refused on the owned vector stage.
- `loop.parallelize`, `loop.vectorize 4`, `source.own_complete_launch` and `loop.unroll_hint [2]` on the packet loop are admitted. At the original capacity the bridge admits `65535x128` and `65536x128` and returns `rewrite-rejected` for `3145728x64`. The backend keeps one packet in flight: the second `LDG.E.128` follows the first `STG.E.128`, with `none` and with `contract-noalias` argument metadata.
- The admitted original-shape schedule `vector-unroll2:65536x128` passes intake, fresh replay and the complete checks (run 0, run 1). It uses 40 registers. Its captured median is 8.008 / 8.012 ms, against 7.956 / 7.954 ms for the same launch without unroll and 7.704 / 7.707 ms for the registered `3145728x64` schedule. The unroll makes it slower.
- Changing the `loop.parallelize` thread count only changes the grid-stride trip count. It does not put two loads in flight.

A two-packet transport pass would not close the gap by itself, so no capability issue for it was opened.

Closing the last 0.7% needs either a trusted device premise for `ex2.approx` and `div.approx`, which #343 excludes without a separate decision, or a much cheaper strict exponential and reciprocal. Issue #370 adds that premise (for `ex2.approx.f32` and `rcp.approx.f32`; `div.approx.f32` exceeds its documented 2 ulp on this A100); the [hardware profiles](#hardware-profiles-370) section gives the result.

## Hardware profiles (#370)

[source_hw.mlir](source_hw.mlir) is the same source with the declared hardware profiles of [#370](https://github.com/ut-infraai/kcert/issues/370) ([guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md)):

```mlir
%e = math.exp %negated {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%sigmoid = arith.divf %one, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
```

`workload.fixture(capacity, 'hw')` gives it at any capacity. The exponential prints as `mul.rn.f32` by `0x3fb8aa3b` and `ex2.approx.f32`; the division prints as `rcp.approx.f32` and `mul.rn.f32`.
The source meaning is deterministic: `E = hw_ex2(mul.rn(-x, 0x3fb8aa3b))` and `S = mul.rn(1, hw_rcp(D))` with `D = RN(1 + E)`, where `hw_ex2` and `hw_rcp` are the functions of the hardware model.
The native observation is `hardware-arithmetic-outputs/v1`. The CPU model computes the consistency witnesses (the nearest FP32 `2^t` and `1/D`), so model and device agree bitwise up to the hardware sites and may differ after them: inputs, inactive outputs and allocation tails are compared bitwise, and each output word is compared within the policy below.

### Numerical policy

The hypothesis `fp32_hardware_documented` states only that `E` and the reciprocal `r = hw_rcp(D)` are permitted results. The bound below therefore holds for every permitted `E` and `r`: for the device under the device premise and for the CPU model alike. With `t = exp(-x)`, `s = 1/(1+t)`, `y* = x s`, `u = 2^-24` and `rho(x) = 2^-20 + 2^-23 |x|`:

1. `fp32_exp_hw_permitted_declared`: `E` is nonnegative and `|E - t| <= rho(x) t + 2^-125`, or `E = +inf`. Then `1 + E = (1 + t)(1 + g)` with `|g| <= rho(x) sigma(-x) + 2^-125`, where `sigma(-x) = t/(1+t)`.
2. `D = (1 + E)(1 + d2)` with `|d2| <= u`, and `D >= 1`.
3. For `D < 2^126`, `fp32_div_hw_permitted_core` gives `S = (1/D)(1 + d3) + e3` with `|d3| <= 2^-21` and `|e3| <= 2^-149`. The final product rounds once more.
4. Together: `|Y - y*| <= (2^-21 + 2u + rho(x) sigma(-x) + 2^-40) |y*| + |x| 2^-148 + 2^-150`. For `x >= 0`, `|x| <= 2|y*|`, so the `|x|` term is relative. For `x < 0` here, `|x| < 88`.
5. For `D >= 2^126` (`x < -87.3`), `|S - 1/D| <= 2^-148`. For `E = +inf` or `D = +inf` (`x <= -88.72`), `S = +0` and `|y*| <= 89 * 2^-128`.

Every finite input therefore meets the declared policy

```text
|Y - y*| <= (2^-19 + 2^-23 |x| sigma(-x)) |y*| + 2^-110,
```

and `|x| sigma(-x) < 89` where the relative term matters, so `|Y - y*| <= 1.25e-5 |y*| + 2^-110`. This is inside the evaluator's `1e-4 + 1e-4 |y*|` by a factor of 8 on the relative term. [test_swish_hw_policy.py](../../../../../test/local/test_swish_hw_policy.py) checks the policy with exact host arithmetic at the extremes of every declared set (and at the model value) for 633 inputs, including zero, values of magnitude up to 3e38 and the underflow and overflow edges. Each strict operation is monotone in the declared result it consumes, so the extremes bound every source result.

### Registered schedule

```python
compiler.apply(compiler.propose('loop.parallelize', [4], integers=[3145728, 128]))
compiler.apply(compiler.propose('loop.vectorize', [11], integers=[4]))
```

- Both are existing registered passes. With the deterministic hardware semantics their proofs apply unchanged; the compiler admits them on the hardware source.
- With `3145728 x 128` threads and width 4, each thread runs one packet: the grid-stride loop executes once.
- The PTX has `v4` global loads and stores, 5 `ex2.approx.f32` and 5 `rcp.approx.f32` (four lanes and the scalar tail), no `.ftz`, no `div` and no FMA. The SASS has 160 instructions and 28 registers, with no stack, local or shared memory.
- optimizations/hardware/experiment.py builds each candidate with the pinned `baseline` recipe and replays it in a fresh process.

### Complete original-shape checks

The two evaluator trials use the inputs of the [table above](#complete-original-shape-checks) (seeds 734796314 and 576165995). For all four registered candidates and both active counts (1,610,612,736 and 1,610,612,699), in both trials, before and after graph capture:

- every output word meets the declared policy in binary64 (worst `0.113` of the bound; maximum absolute error `1.30e-7`, maximum relative error `2.18e-7` against `y*`);
- the evaluator criterion `allclose(eager model, KDSL, atol=1e-4, rtol=1e-4)` holds;
- the input bytes, the inactive output bytes and both 32-byte allocation tails stay unchanged.

The eager and compiled models meet `allclose(model, y*, 1e-4, 1e-4)`.
The guarded native checks (`--profile hw`) pass 32 small callers for each of the source, parallel and vector stages (96 launches), with external guards and pointer residues 0, 4, 8 and 12 modulo 16. The model equals an independent witness oracle (workload.hardware_reference_word) bitwise, and the parallel and vector models equal the source model. Per stage, 15,920 bytes were compared bitwise and 628 output words within the policy (588 of them equal to the model word).

### Matched measurements

Median CUDA-event times in milliseconds on A100 GPU 1, 32 randomized, interleaved samples per operation and trial. A captured row times one replay of a CUDA graph that contains the complete operation.

| Operation | Trial 0 captured | Trial 0 uncaptured | Trial 1 captured | Trial 1 uncaptured |
| --- | ---: | ---: | ---: | ---: |
| **KDSL hardware vector `3145728x128`** | **7.580** | 7.582 | **7.572** | 7.577 |
| KDSL hardware vector `6291456x64` | 7.588 | 7.592 | 7.582 | 7.588 |
| KDSL hardware vector `3145728x64` | 7.732 | 7.734 | 7.729 | 7.732 |
| KDSL hardware vector `1572864x128` | 7.727 | 7.734 | 7.724 | 7.731 |
| `torch.compile(Model)` | 7.655 | 7.742 | 7.653 | 7.742 |
| Eager `Model` | 18.962 | 19.002 | 18.942 | 18.991 |

- The `3145728x128` schedule is 1.0% and 1.1% faster than warmed, graph-captured `torch.compile` and 2.5 times faster than eager PyTorch. Its captured maximum (7.595 and 7.584 ms) is below the captured `torch.compile` minimum (7.646 and 7.640 ms) in both trials.
- One packet per thread matters: the two-iteration grid-stride launches are 2% slower.
- An earlier run of the same schedule (commit `ea2433b9`, before the axiom semantics) measured 7.563 and 7.568 ms against 7.651 and 7.649 ms; it also had hand-written comparison kernels, which this run omits.
- Records: hw-run0, hw-run1, hw-native-guarded.

## Reproduce

Build the compiler from this tree with the pinned toolchain, then run:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 -m unittest discover -s test/local -p test_swish_reference.py -q
python3 bench/problems/kernelbench_swish/preflight.py --output outputs/issue-332/intake-small
python3 bench/problems/kernelbench_swish/preflight.py --full --output outputs/issue-332/intake-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_swish/guarded_checks.py --output outputs/issue-332/native-guarded
```

The original-shape experiment needs PyTorch and about 40 GiB of free device memory. It writes no input or output tensor to disk. Use the pinned PyTorch environment with the toolchain environment:

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 <pytorch-python> \
  bench/problems/kernelbench_swish/optimizations/vectorize/experiment.py \
  --output <large-output-directory> --trial 0 --tails --repetitions 16 --rounds 2 \
  --candidate vector:3145728x64 --candidate vector:1572864x128 --candidate vector:786432x128
```

Add `--prototype NAME=CUBIN:ENTRY:GRIDxBLOCK` for the unverified rows; build each form as described in the prototype source.

For the hardware profiles, use the hardware experiment and the hardware guarded checks:

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 <pytorch-python> \
  bench/problems/kernelbench_swish/optimizations/hardware/experiment.py \
  --output <large-output-directory> --trial 0 --tails --repetitions 16 --rounds 2 \
  --candidate vector:3145728x128 --candidate vector:6291456x64 --candidate vector:3145728x64 --candidate vector:1572864x128
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_swish/guarded_checks.py --profile hw --output outputs/issue-370/native-guarded
python3 -m unittest discover -s test/local -p test_swish_hw_policy.py -q
```

The native checks and the experiment acquire `/tmp/kcert-gpu.lock`. The guarded checks refuse to run while another process uses the selected GPU.

## Evidence

evidence/ keeps the small records of this checkpoint:

- `intake-small` and `intake-full`: admission, boundary refusals (unannotated exp, unknown versions, division fast-math flag, `arith.negf`), registered passes, model cases and fresh-process replay.
- `native-guarded`: 32 small callers for each of three stages, with complete allocations, external guards and pointer residues 0, 4, 8 and 12 modulo 16.
- `final-run0` and `final-run1`: the complete original-shape validations and the matched timings for evaluator trials 0 and 1.
- `two-packet-run0`, `two-packet-run1`, `two-packet-unroll-run0`, `two-packet-unroll-run1` and `two-packet-schedules`: the two-packets-per-thread follow-up, with the registered-schedule probes and the PTX and SASS load patterns.
- `v2-checkpoint`: the earlier draft #340 records with the strict `fp32-exp-software/v2` source.
- `hw-run0`, `hw-run1` and `hw-native-guarded`: the hardware-profile source of #370 with the registered schedule, with the candidates' MLIR, PTX, SASS, inspection, proposals and replay records and the guarded checks' comparison counts.

The capability's own native conformance (65,536 words per operation, serial and mapped) is under study/compiler_requests/fp32-approx. Parser, printer, external backend, ABI, driver and device correspondence remain explicit premises.
