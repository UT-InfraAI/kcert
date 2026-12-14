# KernelBench Softsign

This package tracks [issue #235](https://github.com/ut-infraai/kcert/issues/235), part of [campaign #234](https://github.com/ut-infraai/kcert/issues/234).

The pinned upstream model computes `x / (1 + abs(x))` on contiguous FP32 `[4096,393216]` input. Both input and output contain 1,610,612,736 elements (6 GiB each). Provenance binds the source, evaluator and license to KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The pinned evaluator's finite FP32 comparison is `torch.allclose(atol=1e-4, rtol=1e-4, equal_nan=False)`.

[source.mlir](source.mlir) is a 64-element fixture of the complete pointwise expression. [workload.py](workload.py) instantiates the same source and caller contract for arbitrary positive static capacity, including the original workload. The runtime active count spans zero through capacity. Input/output allocations are separate and only four-byte alignment is required. The input's complete static capacity is initialized; the source does not read output. Inactive initialized output bytes and allocation tails remain observable. A zero-active compact full-capacity witness establishes satisfiability and enables symbolic admission; it supplies no full-workload correctness or performance evidence.

The current primitive set has no `math.absf`. The ordinary source computes a magnitude by ordered `x <= +0`, multiplication by `-1`, and selection. For finite nonzero values this is exact absolute magnitude. The intermediate selected magnitude for input `+0` is `-0`; adding one produces exactly `1`, so final input-zero signs are preserved by division. NaN arithmetic can change sign, payload or signaling state relative to `torch.abs`; the independent relation observes arithmetic output NaNs by class, not payload/signaling bits. Both infinities give arithmetic NaN. These exceptional cases are additional diagnostics; they are not inputs to the pinned upstream finite benchmark or a relaxation of its `equal_nan=False` criterion. The source caller still permits all FP32 storage encodings.

The independent small oracle uses exact integer ratios for FP32 addition and division, with one nearest-even rounding per operation. Full generated finite workloads use CPU NumPy FP32 abs/add/divide in bounded chunks, cross-checked separately against the rational oracle. Source-to-PyTorch correspondence is finite external evidence; compiler refinement proofs establish transformation correctness relative to the admitted MLIR source.

Build the compiler from this tree with the pinned toolchain; do not reuse an executable whose source identity differs. Then run:

```sh
. <toolchain>/hosts/a100-host/activate
make -j2 proof
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_softsign/preflight.py
PYTHONPATH=. python3 bench/problems/kernelbench_softsign/preflight.py --full --output outputs/kernelbench-softsign/intake-full
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_softsign/native_checks.py
```

The native runner acquires `/tmp/kcert-gpu.lock`. GPU commands require the user's authorization for physical GPU 1. A PyTorch environment is required for the benchmark; toolchain activation alone may not include PyTorch. Explicitly select the recorded environment and preserve the toolchain pin environment.

The optimization plan defines candidate selection and evidence gates. The optimization report records complete original-shape validation and independent confirmation: 7.574 ms, 1.0105x over compiled PyTorch and 3.52x over eager on the recorded A100. Run `python3 bench/problems/kernelbench_softsign/verify_evidence.py` to check the retained provenance and correctness records.
