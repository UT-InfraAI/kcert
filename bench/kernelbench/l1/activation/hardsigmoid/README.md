# KernelBench FP32 HardSigmoid

[Issue #120](https://github.com/ut-infraai/kcert/issues/120) tracks this study.

The pinned KernelBench Level 1 problem 28 calls `torch.nn.functional.hardsigmoid` on a contiguous `4096 × 393216` FP32 tensor: 1,610,612,736 input and output elements, or 6,442,450,944 bytes per tensor. The upstream source, license, and provenance are saved.

The installed PyTorch `2.11.0+cu128` CUDA implementation at revision `70d99e998b4955e0049d13a98d77ae1b14db1f45` explicitly computes:

```text
sum = round_binary32_nearest_even(x + 3)
clamped = min(max(sum, +0), 6), retaining sum for unordered comparisons
result = round_binary32_nearest_even(clamped * binary32(1/6))
```

The pinned implementation uses reciprocal bits `0x3e2aaaab`. Source MLIR retains separate addition and multiplication, strict ordered comparison/select, and empty fast-math flags. At `x=0.125` this expression produces `0x3f055556`; dividing by six instead produces `0x3f055555`. The independent [integer oracle](workload.py) rounds each operation without compiler/runtime arithmetic helpers. Copied input, inactive output and allocation tails remain exact. Native arithmetic NaN encodings use only the existing source-derived arithmetic-NaN policy; every non-NaN output, including signed zero, requires exact bits.

The root [source](source.mlir), [contract](contract.json), and [witness](witness.json) form a 64-element correctness fixture. The [full source](full/source.mlir), [full contract](full/contract.json), and [compact full witness](full/witness.json) retain the original capacity and active-count range `0..1610612736`. The zero-active full witness establishes nonempty caller conditions without interpreting billions of elements; performance callers use the full count. No finite-only caller restriction is imposed.

`loop.parallelize` targets `[6]`; width-four `loop.vectorize` targets the resulting `[13]`. Both are existing shared proved passes. Their shared complete-observation refinement theorems are `prepared_parallel_refines` and `prepared_vector_refines`. Both passes accept this source and replay at small and original capacities.

Run from the repository root with the [pinned tools](../../../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
python3 -m unittest discover -s test/local -p test_hardsigmoid_reference.py -q
python3 bench/problems/kernelbench_hardsigmoid/preflight.py --output outputs/issue-120/intake-small
python3 bench/problems/kernelbench_hardsigmoid/preflight.py --full --output outputs/issue-120/intake-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_hardsigmoid/native_checks.py --output outputs/issue-120/native-small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_hardsigmoid/guarded_checks.py --output outputs/issue-120/native-guarded
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_hardsigmoid/torch_semantics.py --output outputs/issue-120/torch-semantics.json
```

The native and guarded checks refuse to run while another process uses the selected GPU.
`torch_semantics.py` needs the pinned PyTorch build; it compares eager and compiled CUDA results with the integer oracle on edge and random words.
Shared proof semantics, admission policy and numerical profiles are unchanged by this package.

An earlier run measured the original shape on an A100: 7.591 ms against 7.765 ms for `torch.compile`, with width-four transport and a large-grid launch. Its candidates, receipts and samples are not retained here.

**Current result (2026-10-26):** the copy-speed re-measurement on current `main` uses the same schedule, `loop.parallelize [393216, 1024]` then `loop.vectorize`. In matched graph-captured scopes it measures 7.576 ms against 7.654 ms for `torch.compile` and 7.669 ms for eager (1.010×). Two evaluator trials agree and three scopes agree. Every original-shape output, input, inactive-output and guard check passes, as do the guarded native checks and memcheck.
Parser/converter, printer, external backend/assembler, ABI, driver and device correspondence remain explicit premises; finite tests supplement the existing universal pass proofs.
