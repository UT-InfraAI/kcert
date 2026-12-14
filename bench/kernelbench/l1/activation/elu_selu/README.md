# KernelBench FP32 ELU and SELU

This package tracks [issue #334](https://github.com/ut-infraai/kcert/issues/334), part of the wave-3 tracker [#264](https://github.com/ut-infraai/kcert/issues/264). It holds two problems that use one source shape:

| Level 1 | Upstream model | Expression |
| --- | --- | --- |
| #31 | `31_ELU.py` | `F.elu(x, alpha=1.0)` |
| #27 | `27_SELU_.py` | `torch.selu(x)` |

- **Workload:** each model reads a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`. The input and the output each have 1,610,612,736 elements (6 GiB).
- **Pins:** the models, the evaluator, the license and the provenance are pinned to KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.
- **Criterion:** the evaluator requires `torch.allclose(model, candidate, atol=1e-4, rtol=1e-4)`.

**Status:** The target is met for both problems. The registered schedule `loop.parallelize` with `[393216, 1024]`, followed by `loop.vectorize`, passes public intake and fresh replay. It also passes complete original-shape checks, guarded native checks and a memcheck run. It is 1.016× faster than eager PyTorch, which is faster than `torch.compile`. This holds on two evaluator trials for each problem, in the captured scope:

- ELU: 7.566 and 7.560 ms against 7.686 and 7.685 ms.
- SELU: 7.559 and 7.558 ms against 7.684 and 7.682 ms.

The [results](#registered-schedule-and-results) give the measurements.

## Source

[elu.mlir](elu.mlir) and [selu.mlir](selu.mlir) are 64-element fixtures. [workload.py](workload.py) generates the same sources at any static capacity, including the original one:

```mlir
%x = memref.load %input[%i] : memref<64xf32>
%positive = arith.cmpf ogt, %x, %fzero : f32
%ordered_nonpositive = arith.cmpf ole, %x, %fzero : f32
%unordered = arith.cmpf uno, %x, %x : f32
%nonpositive = arith.ori %ordered_nonpositive, %unordered : i1
%e = scf.if %nonpositive -> (f32) {
  %exp = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
  scf.yield %exp : f32
} else {
  scf.yield %x : f32
}
%expm1 = arith.subf %e, %fone : f32
%negative = arith.mulf %expm1, %negcoef : f32
%scaled = arith.mulf %x, %scale : f32
%y = arith.select %positive, %scaled, %negative : f32
memref.store %y, %output[%i] : memref<64xf32>
```

- **Branch condition:** PyTorch's CUDA kernel and its decomposition both compute `x > 0 ? x * scale : expm1(x) * negcoef`. The source uses the same `x > 0` select. Thus zeros, negative values, negative infinity and NaN take the exponential side. The conditional runs the exponential only for these inputs. The intake converter supports only the `ogt`, `ole` and `uno` predicates, so `ole` combined with `uno` forms the complement.
- **Laziness:** the conditional is part of the source for every input. It is not a specialization to the benchmark's input range. A positive input yields `x` from the conditional, and the select discards that value.
- **Exponential:** the declared software exponential of [#248](https://github.com/ut-infraai/kcert/issues/248) ([guide](../../../../../docs/FP32_SOFTWARE_EXP_GUIDE.md)). An unannotated `math.exp` is refused.
- **Constants:** the FP32 constants follow PyTorch's CUDA ELU kernel, `negcoef = fl32(fl32(alpha) * fl32(scale))`:

  | Problem | `scale` | `negcoef` |
  | --- | --- | --- |
  | ELU | `0x3F800000` (1) | `0x3F800000` (1) |
  | SELU | `0x3F867D5F` (fl32 of 1.0507009873554804934193349852946) | `0x3FE10966` (fl32(fl32(1.6732632423543772848170429916717) × fl32(scale))) |

- **Caller contract:** any FP32 input encoding, four-byte alignment, and an active count from zero through capacity. The output is write-only. Inactive output bytes and allocation tails stay observable.
- **Observation:** `arithmetic-nan-outputs/v1`. Finite outputs must have exact bits. Output NaNs are compared by class.

[elu_select.mlir](elu_select.mlir) and [selu_select.mlir](selu_select.mlir) compute the same values without the conditional: they evaluate the exponential on every element. They are only a comparison.

## Compiler capability

The lazy conditional needed a shared extension, [issue #347](https://github.com/ut-infraai/kcert/issues/347). On `main` at `feb47ea6`, `loop.parallelize` refuses this source (`unproved-premise`), because the flat elementwise fragment excludes nested control. The native observation is also unsupported there.

The decoder now reads exactly this conditional as one floating instruction, `FloatGuardedSoftwareUnary [c; x]`. Its semantics are those of the conditional: the declared exponential of `x` when `c` is true, and the unchanged binding of `x` when `c` is false. With this instruction, the existing proofs of `loop.parallelize` and `loop.vectorize` apply unchanged. The [scalar control guide](../../../../../docs/SCALAR_CONTROL_GUIDE.md#run-a-declared-software-unary-only-when-necessary) describes the rule, its native relation, its observation and its refused shapes.

## Numerical policy

All KDSL stages are exact refinements of this source. The policy relates the source to PyTorch.

1. **Positive inputs:** the source computes one rounded multiplication, `fl(x * scale)`. PyTorch eager computes `x * poscoef` in FP32 with the same constant, so the results are bit-identical. For ELU, the multiplication by one is exact.
2. **Other inputs:** let `t = exp(x) <= 1`. The declared contract gives `|E - t| <= t/10000 + 2^-150`. The subtraction `E - 1` is exact when `E >= 1/2` and otherwise rounds by at most `2^-25`. The final multiplication rounds once. Thus `|y - negcoef * expm1(x)| <= negcoef * (t/10000 + 2^-25 + 2^-150) + 2^-24 |y|`.
3. **Coverage by the declared bound:** this bound meets the evaluator criterion for ELU at `x <= -6e-4` and for SELU at `x <= -0.2433`. Closer to zero, the factor `t/10000` alone can exceed `atol`. There, agreement rests on the actual error of the exponential, which the policy check below measures. For `|x| <= 2^-20`, the declared exponential returns exactly 1 and the source returns `+0`. PyTorch returns about `negcoef * x`, a difference below `2e-6`.
4. **Signed zero:** for `x = -0`, the source returns `+0` and PyTorch returns `-0`. The evaluator criterion accepts this difference. Positive zero gives `+0` in both.
5. **Original inputs:** these are `k * 2^-24` for `0 <= k < 2^24`. Every element is positive or exactly `+0`, and both cases are exact. [test/local/test_elu_selu_reference.py](../../../../../test/local/test_elu_selu_reference.py) checks the constants, the trace and the bounds in steps 2 and 3 on sampled inputs.

`exp(x) - 1` is less accurate than `expm1` near zero, in relative terms. This affects only the negative side, which the original inputs reach only at exact zero, where both functions are 0.

### Measured agreement on every FP32 input

policy_checks.py evaluates the C trace and the pinned eager and compiled models on all 4,294,967,296 FP32 encodings, in device chunks. The compiled model is recompiled for one-dimensional chunks. evidence/policy retains the counts.

| Input class | Count | Bit-different words (eager) | Largest absolute difference, ELU | Largest absolute difference, SELU |
| --- | ---: | ---: | ---: | ---: |
| `x > 0` (finite) | 2,139,095,039 | 0 | 0 | 0 |
| `x = ±0` | 2 | 1 (`-0`) | 0 | 0 |
| `-0.25 < x < 0` | 1,048,575,999 | 1,048,557,787 (ELU) | 1.24e-5 | 2.19e-5 |
| `-20 < x <= -0.25` | 52,428,800 | 34,942,453 (ELU) | 1.07e-5 | 1.88e-5 |
| `x <= -20` (finite) | 1,038,090,240 | 0 | 0 | 0 |
| `±inf` | 2 | 0 | 0 | 0 |
| NaN | 16,777,214 | 0 (by class) | — | — |

- Every one of the 2^32 inputs meets the evaluator criterion against both the eager and the compiled model, for both problems.
- NaN classes always agree.
- The largest relative difference on `-20 < x <= -0.25` is 4.7e-5. This is the actual distance between the declared exponential and CUDA `expm1f`.
- The compiled model differs from eager on some near-zero inputs, but its maxima are the same.

## Independent references

- [workload.py](workload.py) has a Python trace that uses NumPy FP32 operations and the host `fmaf`. Its exponential agrees with the shared software-exp fixture trace word for word.
- oracle.c is a separate C trace for complete outputs. It uses SSE scalar arithmetic, `fmaf` and `-ffp-contract=off`. [oracle.py](oracle.py) builds it and checks it against the Python trace on 450,064 words before each use, including negative and near-zero inputs.

## Registered schedule and results

Start from the source at the original capacity, `fixture(problem, FULL)`:

```python
compiler.apply(compiler.propose('loop.parallelize', [6], integers=[393216, 1024]))
compiler.apply(compiler.propose('loop.vectorize', [13], integers=[4]))
```

- **Passes:** both are existing registered passes. The capability above extends what they accept.
- **Reconstruction:** the experiment reconstructs every candidate in a fresh process. It builds the candidate with the pinned `baseline` recipe.
- **Native code:** the PTX has `v4` global loads and stores. It has no `.approx`, `.ftz` or `ex2` operation. Each of the four lanes branches over its own exponential expansion. The binary uses 32 registers and no stack, local or shared memory.

### Complete original-shape checks

Each run uses one correctness trial of the pinned evaluator. The input is generated on the host with `torch.rand` and copied to the device. No tensor is written to disk.

| Trial | Seed | Input SHA-256 | Exact zeros (exponential branch) |
| --- | ---: | --- | ---: |
| 0 | 734796314 | `277685533332404cf21c215b2ee72fd8dba3b2e4df69dfb921719f1afa619943` | 83 |
| 1 | 576165995 | `b257f4e529c554a3d2fb601f8223d73970456181d54956a2d95a053e042aad7d` | 115 |

For both problems and both trials:

- Every KDSL output word equals the C trace for all 1,610,612,736 outputs. This holds for every candidate, and again for an active count of 1,610,612,735.
- The input bytes, the inactive output bytes and both 4096-byte allocation tails stay unchanged.
- The eager and compiled models produce outputs bit-identical to the source trace. They therefore pass the evaluator `allclose` against the KDSL output. This holds before and after graph capture.
- Captured outputs are poisoned before an independent replay and then checked again.

### Matched measurements

The tables give median CUDA-event times in milliseconds. Each operation has 32 randomized, interleaved samples. A captured row times one replay of a CUDA graph that contains the complete operation. Builds, transfers, checks and compilation are excluded.

Captured:

| Operation | ELU trial 0 | ELU trial 1 | SELU trial 0 | SELU trial 1 |
| --- | ---: | ---: | ---: | ---: |
| **KDSL guarded vector `393216x1024`** | **7.566** | **7.560** | **7.559** | **7.558** |
| KDSL guarded vector `1572864x256` | 7.619 | 7.616 | 7.609 | 7.604 |
| Eager `Model` | 7.686 | 7.685 | 7.684 | 7.682 |
| `torch.compile(Model)` | 7.726 | 7.722 | 7.730 | 7.731 |
| KDSL select vector `786432x128` | 7.966 | 7.967 | 7.978 | 7.984 |
| **Speedup over the faster PyTorch (eager)** | **1.0159×** | **1.0166×** | **1.0165×** | **1.0163×** |

The sample ranges do not overlap. The slowest selected KDSL sample (7.580, 7.572, 7.572 and 7.573 ms) is faster than the fastest eager sample (7.677, 7.675, 7.673 and 7.669 ms).

Uncaptured (CUDA events around one call, which can include host enqueue gaps):

| Operation | ELU trial 0 | ELU trial 1 | SELU trial 0 | SELU trial 1 |
| --- | ---: | ---: | ---: | ---: |
| KDSL guarded vector `393216x1024` | 7.570 | 7.565 | 7.564 | 7.565 |
| Eager `Model` | 7.810 | 7.738 | 7.758 | 7.783 |
| `torch.compile(Model)` | 8.080 | 7.870 | 7.979 | 8.088 |

The select vector schedule evaluates the exponential on every element. It is 3.6–3.9% slower than eager, consistent with the arithmetic-bound limit reported for Swish (#332). The guarded conditional removes that cost for positive inputs. An earlier launch sweep on ELU trial 0 measured these captured medians for the guarded vector schedule: 7.569 ms (`393216x1024`), 7.623 ms (`1572864x256`), 7.626 ms (`786432x512`), 7.635 ms (`3145728x128`) and 7.739 ms (`196608x1024`).

## Unverified diagnostics

These measurements support no accepted result.

- **Literal edit of the select-form emission:** each lane's printed exp scope uses that lane's condition instead of the constant-true helper. On ELU trial 0, at `393216x1024`, it took 7.574 ms captured, the same as the registered guarded schedule. This prototype motivated #347.
- **Output-fold form:** a rectangular form of the same conditional, wrapped in a one-iteration loop, is admitted and mapped by `loop.map_output_folds`. It moves data with scalar transport only. A hand-written transport diagnostic with the same mapping took about 9.7 ms, and a `float4` copy took about 7.7 ms in the same, shared session. The diagnostic uses the approximate `__expf`. It measures transport only.

## Reproduce

Build the compiler from this tree with the pinned toolchain, then run:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 test/compiler/test_guarded_software_source_api.py
python3 -m unittest discover -s test/local -p test_elu_selu_reference.py -q
python3 bench/problems/kernelbench_elu_selu/preflight.py --output outputs/issue-334/intake-small
python3 bench/problems/kernelbench_elu_selu/preflight.py --full --output outputs/issue-334/intake-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_elu_selu/guarded_checks.py --output outputs/issue-334/native-guarded
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --launch-timeout 0 \
  python3 bench/problems/kernelbench_elu_selu/guarded_checks.py --output outputs/issue-334/native-sanitizer
```

The original-shape experiment and the policy check need PyTorch. The experiment also needs about 40 GiB of free device memory. Neither writes an input or output tensor to disk. Use the pinned PyTorch environment with the toolchain environment:

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 <pytorch-python> \
  bench/problems/kernelbench_elu_selu/optimizations/experiment.py --problem elu --trial 0 \
  --output <large-output-directory> --candidate guarded-vector:393216x1024 \
  --candidate guarded-vector:1572864x256 --candidate select-vector:786432x128 --tails
CUDA_VISIBLE_DEVICES=1 <pytorch-python> bench/problems/kernelbench_elu_selu/policy_checks.py \
  --problem elu --output <output-directory>
```

Every native step acquires `/tmp/kcert-gpu.lock`. Before measuring, the experiment waits until no other process holds a context on the device.

## Evidence

evidence/ keeps the small records of this result:

- `intake-small` and `intake-full`: admission, the native observation, the numerical contract, boundary probes, the registered passes, modeled cases and fresh-process replay. Both problems and both source forms are included.
- `elu-trial0`, `elu-trial1`, `selu-trial0` and `selu-trial1`: the complete original-shape validations and the matched timings. Each candidate has its emission, its native inspection, its proposals and its replay record. The selected candidate also has its PTX.
- `sweep-guarded-elu`: the launch sweep of the guarded vector schedule.
- `proto-sweep1`: the explicitly unverified literal-edit prototype that motivated #347, with its baseline and edited MLIR.
- `native-guarded`: 32 small callers for each problem and stage, with complete allocations, external guards, and pointer residues 0, 4, 8 and 12 modulo 16. This is 192 launches.
- `native-sanitizer`: the same checks under Compute Sanitizer memcheck.
- `policy`: the agreement counts over all 2^32 FP32 inputs.

Shared proof semantics, admission policy and numerical profiles change only as described in [#347](https://github.com/ut-infraai/kcert/issues/347). Parser, printer, external backend, ABI, driver and device correspondence remain explicit premises.
