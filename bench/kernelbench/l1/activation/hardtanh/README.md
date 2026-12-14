# KernelBench Level 1 #32: FP32 HardTanh

[Issue #80](https://github.com/ut-infraai/kcert/issues/80) owns this study, starting
from merged main `6b20cdc336f5c7c293d2b22dfa3a6b9e744e8015`.
The pinned source and license retain KernelBench
revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1` and exact hashes.
The original shape is `4096 x 393216`, or 1,610,612,736 FP32 values.

## Source and caller contract

The serial [MLIR](source.mlir) uses exact bound encodings `0xbf800000` and
`0x3f800000`. It compares `x <= -1` with ordered less-or-equal, selects
the lower bound or input, then compares `+1 <= lo` and selects the upper bound
or previous result. At either threshold, the selected bound and input have
identical bits. It retains both branches.
No arithmetic, fast-math flag or approximate policy is required.

Contiguous tensors flatten with `i = row * 393216 + column`. The original
[contract](contract.json) admits every active count from zero to capacity.
Input is initialized and readable; output is separate and writable. Both
views have identity layout, unit stride and four-byte alignment. Input,
inactive output, allocation tails and unrelated allocations must be preserved.
Vector address guards must retain this caller alignment.

Finite inputs outside [-1,1] saturate; threshold values and their immediate
neighbors are tested explicitly. Signed zeros and subnormals pass through
unchanged. Infinities saturate to the corresponding bound. Both ordered
comparisons are false for NaNs, so the MLIR preserves every NaN bit, including
signaling state, sign and payload. The [independent oracle](workload.py) uses
only the FP32 sign/magnitude encoding and a NaN classifier.

In PyTorch v2.11.0, [HardTanh forwards to clamp](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/Activation.cpp#L436).
The [CUDA scalar clamp](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/cuda/TensorCompare.cu#L58)
explicitly returns the input for NaNs and uses min/max for other inputs.
This supports non-NaN correspondence to the two selections. The native eager and compiled edge checks preserve
all tested NaN bits; upstream NaN payloads are not assumed to be a stable API guarantee.
Compiler model and candidate comparisons require the stricter MLIR bits.

## Fixtures and actual intake

The [64-value witness](witness.json) covers both saturated ranges, the interior,
threshold neighbors, signed zeros, subnormals, infinities and quiet/signaling
NaNs. [workload.py](workload.py) generates the original-capacity source and
contract with a compact zero-active witness. That witness establishes a
concrete caller without executing billions of serial iterations. The contract
retains the entire original active range. Native full-size checks are separate.

Use the pinned [compiler tools](../../../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
python3 bench/problems/kernelbench_hardtanh/preflight.py
python3 bench/problems/kernelbench_hardtanh/preflight.py --full \
  --output outputs/issue-80/intake-full
```

The preflight saves admission metadata, registered pass requests, exact
source/mapped/vector emissions, fresh-process replays and complete small modeled
comparisons with the independent oracle. Rejections retain their diagnostic.
It uses existing `loop.parallelize/v1` and `loop.vectorize/v1`; support is
recorded only after actual requests pass.

The first strict-comparison probe
rejected `olt`/`ogt` at conversion: only `ole` is supported. The selected
inclusive comparisons express the same clamp for every FP32 input. At -1 and
+1 they return the same encoding; in each remaining range they select the
same value; for every NaN both comparisons are false and preserve the input.
This uses an existing shared representation and needs no extra predicate rule.

Initial native checks use `native_checks.py`. The broader
guarded runner also checks all four
permitted alignment residues, external guards and exact complete allocations.

## Initial checked results

Small intake and
original-capacity intake pass
total-domain admission, independence, registered mapping and vectorization.
All source/mapped/vector artifacts replay in fresh subprocesses. Twenty-four
complete small model checks match the independent bit oracle. The full-capacity
zero-active model probes observe bounded windows only. The derived native
observation is exact initialized-byte equality.

Initial native checks pass 24 aligned
small callers over complete provided allocations, including exact signaling-NaN
bits, inactive output and tails. Vector PTX/SASS has 128-bit loads and stores.
The decision record explains the first
rejection and supported representation, with compiler and artifact identities.

## Selected result

Fresh full-shape confirmation selects width-four transport at grid 393216 /
block 1024: **7.594 ms / 7.578 ms**, versus matched `torch.compile`
**7.732 ms / 7.729 ms** on nonnegative / mixed inputs. The speedups are
**1.018× / 1.020×**, using 80 event samples and 80 separate synchronized host
samples per implementation/distribution. Every selected event sample is faster
than every compiled sample in both distributions. Eager is also slower.

The complete report and graph describe
allocation/transfer/graph treatment, raw samples, costs, failed launch hypotheses,
proof reuse and external evidence boundaries. Fresh confirmation
passes complete full-array checks at capacity and capacity minus 37.
Selected exceptional checks
pass eight full-capacity callers with exact exceptional bits and every input,
inactive-output element and allocation tail. Small active counts are reported
separately. Latest-main integration
rebuilds byte-identical selected MLIR/PTX/SASS/cubin from the source-identical
validated compiler without relabeling original measurement identities.
