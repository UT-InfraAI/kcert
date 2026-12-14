# Wide-row Softmax intake study

This package tracks [issue #238](https://github.com/ut-infraai/kcert/issues/238) in [campaign #234](https://github.com/ut-infraai/kcert/issues/234).

## Current result

The registered six-stage [online-partials pipeline](online/README.md) meets the #238 target. It reads the input twice and writes it once, the same 18 GiB as warmed `torch.compile`. It uses the declared `fp32-exp-approx/v1` exponential and a uniform source-bound error budget. At the original shape it beats warmed `torch.compile` by about 1.056× in queued device events and in CUDA-graph replay, on both evaluator trial inputs. The records below are the earlier intake, staged, flat and guarded checkpoints, kept unchanged.

## Earlier checkpoints

The later declared staged source now executes and validates
the entire original shape. Its feedback report retains exact
pipeline composition, two complete independent input trials, memory checking
and matched eager/compiled timing. The best selected registered schedule is
3.42× faster than its initial KDSL mapping and still slower than both PyTorch
baselines. The earlier serial proposal and intake diagnosis below remain
historical checkpoints; they are not silently replaced by the staged source.

The current-main confirmation addresses the review's
Model-wrapper, fresh-output and sanitizer-archive findings. It retains new
actual-Model timings and a faster guarded packet experiment, which remains
explicitly unverified until public reconstruction. Historical records retain
their original compiler and validation scope.

The pinned upstream model computes `torch.softmax(x, dim=1)` on FP32 `[4096,393216]`. Each row has 393,216 columns, and each input/output tensor is 6 GiB. Provenance binds the model, license and evaluator to revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The finite FP32 criterion is `torch.allclose(atol=1e-4, rtol=1e-4, equal_nan=False)`.

[source.mlir](source.mlir) is a stable max-shifted **source proposal**, not an admitted or verified Softmax implementation. Its 3-by-4 fixture scales through [workload.py](workload.py) to the original dimensions. It uses a NaN-propagating ordered max, explicit exp, an increasing-column FP32 sum, and division. Recomputing exp for the final output pass avoids presupposing compiler-owned scratch initialization. A zero-active compact witness is only satisfiability data. The contract permits arbitrary initialized FP32 input encodings, separate four-byte-aligned allocations, and any active-row prefix.

The source uses multiply-by-minus-one/add to represent subtraction of the row maximum. Finite results have ordinary FP32 subtraction behavior; arithmetic NaN payload/signaling behavior is a separate observation question. Exp semantics, source admission, native observation/lowering and the source/reference numerical relation must all be established before this proposal can become a verified candidate. In particular, a long serial FP32 sum is not automatically numerically equivalent to PyTorch's reduction. A new accumulation tree or online recurrence requires its own source-bound numerical rule.

[exp-minimal.mlir](exp-minimal.mlir) isolates the exp operation. preflight.py will test it and the whole source against the locally built public compiler, alongside an otherwise identical square-body control. That control proves neither exp support nor Softmax correctness; it isolates source decoding/admission from input/count/memory setup. No unsupported exp call may be accepted as an opaque unchecked intrinsic.

[reference.py](reference.py) supplies an independent 80-digit Decimal small-row diagnostic reference. It uses high-precision exp and summation, and is not a certificate of exact FP32 exp rounding. It does not establish any original-shape native result. Full-output oracle construction, native comparisons and whole-operator matched benchmarks remain future gates after admission/numerical support.

Build proof/extraction from this worktree before recording evidence:

```sh
. <toolchain>/hosts/a100-host/activate
make -j4 proof
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_softmax/preflight.py
```

Actual public intake now confirms the missing-exp boundary: minimal exp and both Softmax proposals are rejected, while the square control admits/maps/executes. Intake evidence retains exact identities and diagnostics. [Capability #248](https://github.com/ut-infraai/kcert/issues/248) is an actual prerequisite; the shared request provides source/contract/witness/control reproducers. Other full-Softmax admission or numerical gaps may remain after exp support. The preflight exit status reports whether this expected diagnostic boundary was reproduced, not whether Softmax is optimized.

Initial performance hypotheses, after checked source support exists: tiled max and sum reductions; shared checked multi-stage scratch ownership; stable hierarchical or online normalization; coalesced vector transport; and complete-operation timing that includes every required device stage. Coordinate shared FP32 reductions with #237. An original-shape speedup requires complete output/input/guard validation and comparison to actual eager and warmed compiled upstream Models. Row sums/nonnegativity are additional diagnostics rather than a substitute for the independent oracle. The broad upstream absolute tolerance does not justify a zero/no-op output.

Only physical GPU 1 is authorized, coordinated with `/tmp/kcert-gpu.lock`. This package currently claims CPU intake preparation only and no native correctness/performance result.
