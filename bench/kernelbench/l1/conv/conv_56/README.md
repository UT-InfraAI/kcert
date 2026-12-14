# KernelBench FP32 standard convolution, L1 #56

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234). The template is the [Conv1d package](../conv1d/README.md) (#359, TF32 path #366).
The pinned upstream model applies `nn.Conv2d(64, 128, (5, 7), stride=(1, 1), padding=(0, 0), dilation=(1, 1), groups=1, bias=False)` to an FP32 input `[8, 64, 512, 256]` (0.25 GiB).
The output is `[8, 128, 508, 250]` (0.48 GiB). Each output has 2240 product terms, and there are 291.3 G FMAs in total.
[problem.json](problem.json) records the source, evaluator and MIT-license hashes at KernelBench `423217d9`, the configuration and the weight state.

**Status: win, 1.12× (#475).** The NHWC TF32 pipeline result is in [kernelbench_conv_standard](../conv_standard/README.md). Refer to [KernelBench results](../../../../../docs/KERNELBENCH_RESULTS.md). The text below records the earlier CPU-prepared state.
`contraction.tf32_mma` refuses this problem. The blocking properties are: window-2d, kernel-width>5.
No GPU was used: there are no native checks, timing, sanitizer or profiler records.

## Value premise R and the guard-free kernel (#462)

> **R:** every input and every weight word is a finite binary32 value with |x| < 2^56.

[contract-premised.json](contract-premised.json) is the `kcert.source-contract/v2` form of [contract.json](contract.json). Its fields are unchanged, and it adds R on the input (argument 0) and the weight (argument 1).

- **Meaning of R.** R is exactly the TF32 operand guard, so under R the guard is discharged at compile time.
- **Guarantee.** Results under R are **correct for inputs in R** (`Tf32ConvPremisedRefinement.source_api_tf32_conv_guard_free_refinement`).
- **Outside R.** NaN, infinity and |x| >= 2^56 are outside R.
  - `validate-caller` refuses such callers when their premised views hold at most 524288 words.
  - The original-shape harness checks R on the device, outside the timed region.
- **The v1 contract** keeps the guarded kernel.

Original shape, one resident device-event scope per seed (seeds 20261026 / 20261027), medians in ms:

| Kernel | Time (ms) | Ratio to the faster baseline (compile 5.80 / 5.79 ms) |
|---|---|---|
| Guard-free (v2, under R) | 6.26 / 6.31 | 0.926 / 0.918 |
| Registered (v1, guarded) | 7.03 / 7.08 | 0.824 / 0.817 |

Both kernels pass the complete checks. The label is **below**, so the result is reported as numbers. Details are in the [shared README](../conv_standard/README.md#value-premises-the-guard-free-kernel-for-55-and-56-462) and evidence.

## Pinned reference settings

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets **no** precision flags.
Recorded on the CPU with torch 2.11.0+cu128 and cuDNN 9.19.0: `cudnn.allow_tf32=True` (`cudnn.conv.fp32_precision='tf32'`), `cuda.matmul.allow_tf32=False`, and `cudnn.benchmark` and `cudnn.deterministic` both False.
**GPU TODO:** confirm that this shape dispatches a TF32 tensor-core kernel (eager and `torch.compile`), and count the strict-FP32 and TF32 criterion violations against the pinned reference.

The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (weight `[128, 64, 5, 7]`, SHA-256 `ec5f948770a55176…`). The source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_standard/workload.py), and `Conv.original(56)` gives the full shape.
Row `r = b*128 + oc` reads weight row `r mod 128`. Each output starts from `+0` and applies 2240 FP32 FMAs `acc = fma(rna(w), rna(x), acc)`, with `ic` outer and the kernel dims row-major inside. Here `rna` is `tf32-rna/v1` spelled as integer operations, as in #366.
The contract permits every row prefix up to capacity. The inputs are readonly and initialized, may alias each other, and are separated from the writable output.

## CPU checks

evidence/checks.json.gz records the results of run.py, using the native compiler at main `765e653d` (`source_core` `c44462440745b2e0…`).

- **Original-shape intake:** admitted under policy `a100-tf32-mma/v1`. Source SHA-256 `c688c3f4bdf2e5ad…`.
- **TF32 request:** `contraction.tf32_mma [108]` is refused at the original shape and at both small capacities, with reason `unproved-premise` and no diagnostic.
- **Modeled callers:** at capacities 4x2x2x6x8 and 6x3x3x6x9 (rows×OC×IC×spatial), 104 complete small callers match the integer-rational [oracle](../conv_standard/reference.py) on the modeled source. Each caller compares every input, weight, output and 4096-byte guard byte, with NaN compared by class.
  - There are 13 value families, including TF32 ties, subnormals, infinities and NaN.
  - Each family runs at 0, 1, capacity−1 and capacity active rows.
- **Strict candidate:** All 104 callers also pass on the candidate mapped with `loop.map_output_folds_tiled`. A fresh compiler session replays the candidate byte for byte from its source and history.

## Where contraction.tf32_mma refuses

Each probe changes one property of the accepted Conv1d template (OC=16, IC=8, L=70, KW=3) to this problem's value (refusals.json):

| Probe | Outcome |
|---|---|
| N-D window | **refused** (`unproved-premise`) |
| innermost KW | **refused** (`unproved-premise`) |
| IC | accepted; emission fails (`malformed-request`, 8 MiB stack) |
| OC | accepted; emission has 24 `mma.sync` |
| IC, OC and innermost KW on the 1D template | **refused** (`unproved-premise`) |
| K depth (KW=1, IC = K rounded up to 8) | accepted; emission fails (`malformed-request`, 8 MiB stack) |

**Output size.** The output is 130,048,000 elements (6.1% of 2^31) and the input is 67,108,864 (3.1%). Both fit the 2^31 printer bound on main, and the 2^62 index bound of draft #416.
Apart from the size bound, #416 changes nothing that blocks this problem: the window, padding, stride, dilation, KW, IC and bias are all source-template and shape-check limits.

## Reproduce (CPU only)

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/run.py --problem 56 --output OUT/checks
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/probe.py --output OUT/probe
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_standard_packages.py
```

## GPU TODOs

- Profile the dispatched kernels under the pinned defaults and with TF32 off. Count criterion violations for the strict and TF32 sources at the original shape.
- Once a generalized TF32 pass exists: native small callers at pointer residues 0 and 4, compute-sanitizer, and original-shape gates and timing against eager and warmed `torch.compile`.
