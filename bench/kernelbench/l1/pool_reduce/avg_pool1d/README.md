# KernelBench Level 1 #44: FP32 Average Pooling 1D

[Issue #123](https://github.com/ut-infraai/kcert/issues/123) owns this study.
The user selected **<user>@a100-host** for testing. The branch starts from main
`0a35ffa`. The initial checkpoint changed no production compiler or proof input;
the shared integration below supplies the required observation extension.

**Status (#391 re-measurement):** done.
On main `8884f0e0` the registered schedule regressed to 3.607 ms against `torch.compile` 3.311 ms.
The cause was a later alignment-assumption prologue that suppressed `ld.global.nc`.
With the shared fix in the same PR it again emits the byte-identical measured cubin.
It confirms at **3.111–3.114 ms against `torch.compile` 3.301–3.316 ms** (eager 13.6 ms) with two new seeds.
See the re-measurement record.

The completed optimization report records
two fresh confirmations: **3.116–3.119 ms** for the selected compiler-generated
kernel versus **3.312–3.324 ms** for matched `torch.compile` on the original shape,
with nonnegative and mixed-sign inputs. Shared tiled hints, contract-derived
native facts and receipt-bound backend recipes preserve the original caller and
numerical requirements. The report links exact artifacts, proofs, full checks,
raw timing samples, costs and a checkpoint latency graph.

The pinned upstream source/license has input shape
`64 × 128 × 65536`, window eight, stride one and padding four. Include-padding
is enabled by default, so every denominator is eight. Flattening batch/channel
produces 8192 channels. Output length is 65537, or 536,879,104 FP32 outputs.

The [source](source.mlir) sums eight positions in increasing order with FP32
nearest-even additions, starting at +0, then multiplies by exactly 0.125.
Biased indices and unsigned remainder keep every speculative load in bounds.
Padding selects +0 before arithmetic, even if wrapped input bytes contain NaNs.
No fast-math, reassociation, input-value restriction or changed denominator is used.

The [caller contract](contract.json) retains unrestricted FP32 values, active
channels from zero through capacity, four-byte alignment, initialized read-only
input and a separate writable output. Input, inactive output and tails are
framed. [workload.py](workload.py) generates both the small fixture and original
shape. Its full-size compact witness is explicitly zero-active and observes
bounded windows; it does not claim full serial/full-buffer execution.

The [independent oracle](reference.py) uses integer multiples of 2^-149,
nearest-even significand rounding, explicit IEEE zero/infinity/NaN cases and
power-of-two scaling. Tests crosscheck finite additions/scaling independently
and cover ties, overflow, subnormals and both padded boundaries. Arithmetic NaN
class comparison applies only to active computed outputs in these finite
oracle checks; every other allocation byte remains exact. Modeled source and
candidate observations are compared bit for bit.

Pinned PyTorch v2.11.0 [AvgPool1d delegates to AvgPool2d](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/Pooling.cpp#L114).
The [CUDA implementation](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/cuda/AveragePool2d.cu)
adds valid positions in increasing order and divides by the include-padding
window size. Division by eight and multiplication by 0.125 have the same
nearest-even FP32 result. Extra additions of padding +0 leave the ordered
finite sum unchanged; initialization at +0 also retains zero-sign behavior.
Arithmetic NaN payloads are not an upstream bitwise promise.
This eager-source relation does not assert exceptional-value equivalence with
every Torch compiler: the tested `torch.compile` can differ on all-negative-zero
inputs. The selected binary's exceptional checks use the declared source and
independent oracle; reported finite Torch timings require complete bitwise
agreement with the independent full-size reference first.

## Actual starting evidence

Small intake and
full-domain intake pass admission, ordinary
output-fold mapping and tiled output-fold mapping. All six artifacts replay
in fresh processes. Nine complete small model observations match the oracle,
including input, inactive output and both 32-byte tails. Three full-size
zero-active probes check bounded windows only.

At the initial `72a49bc` checkpoint, every stage returned `unsupported-arithmetic-observation/v1`. The actual finite
native comparator refuses the policy. This required shared gap is tracked in
[issue #124](https://github.com/ut-infraai/kcert/issues/124) and the
request.
A second distinct non-padded **masked** column-sum body also admits/maps/models
successfully and exposes the same gap. An ordinary non-masked scaled-column-sum
control is already supported with `arithmetic-nan-outputs/v2`, so general
ordered arithmetic folds are not the missing capability. The initial checkpoint claimed no compiler-native acceptance.

Standalone eager CUDA checks on a100-host GPU0 pass
eight fixtures and 208 complete output comparisons, with every input bit
preserved. Cases include wrapped padding NaNs, signed zeros, subnormals,
overflow/cancellation and rounding ties. This tests upstream correspondence;
it is separate from the unsupported compiler-native workflow. That checkpoint collected no timings.

The source-identical validated compiler identity is
`54a2770e73a0c2e4d69f294422a40a5365f58069d9d182e81733bd37f03dab50`,
executable SHA-256
`8cfeab3b2c52fe068a708e238eec648dcb9d2dd6c9bdd8a2d2b5072d276c8905`.
The parser is the exact pinned LLVM/MLIR 22.1.8 executable, relocated into the
private a100-host test copy. Test pins record its
path; normalization receipts retain the parser hash and changed pins-file hash.
The system toolchain and live AWQ checkout are untouched.

## Reproduce and continue

In a dedicated build workspace on an A100 host, using the recorded parser pins:

```sh
python3 bench/problems/kernelbench_avg_pool1d/preflight.py \
  --pins outputs/issue-123/toolchain_pins.a100-host.json
python3 bench/problems/kernelbench_avg_pool1d/preflight.py --full \
  --output outputs/issue-123/intake-full \
  --pins outputs/issue-123/toolchain_pins.a100-host.json
CUDA_VISIBLE_DEVICES=0 python3 bench/problems/kernelbench_avg_pool1d/upstream_checks.py \
  --output outputs/issue-123/upstream-eager.json
python3 -m unittest discover -s test/local -p test_avg_pool1d_reference.py
```

Respect a100-host's shared GPU timing lock even for correctness intervals. The
optimization plan resumes complete
compiler-native validation and feedback-driven optimization after #124.

The inherited main integrity manifests lagged committed inputs and included nine
untracked PTX entries. The recorded delta
explains the regenerated metadata; that initial checkpoint edited no production proof/compiler file.


## Shared masked-fold integration

The shared [scope and provenance rule](../../../../../docs/MASKED_ORDERED_FOLD_OBSERVATION.md)
unblocks #124. Integrated small
and original-size
intake derive `arithmetic-nan-outputs/v2`, retain source/contract identities,
and replay all stages in new processes. The output pitch is 13 or 65537.

Guarded native evidence passes
120 caller cases and 300 receipt-bound launches across the padded pool and the
distinct FP-comparison-masked column sum. Five production wrapper calls pass.
Complete allocations, inactive output, 32-byte tails and external guards are
checked at every natural pointer residue modulo 16. Active arithmetic NaNs
compare by class; every other observed byte remains exact.

The public regression summary
records 59 tests across 11 relevant suites. The native compiler source identity
is `a102be9cbcdc0cea3a889e68e4470f2b4ebbe51a5cbbdbd2917a313e18e1bfdb`.
Relocated native pins
retain the documented versions and strict flags. Fresh source sessions bind
those pins throughout parser, backend build and receipt verification.

The full strict audit closes all 8479 declarations with zero axioms. All 410
numerical results retain their exact reviewed dependency sets; see the
saved audit.
