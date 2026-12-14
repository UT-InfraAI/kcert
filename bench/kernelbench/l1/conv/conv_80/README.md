# KernelBench FP32 standard convolution, L1 #80

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234). The template is the [Conv1d package](../conv1d/README.md) (#359, TF32 path #366).
The pinned upstream model applies `nn.Conv2d(32, 64, (5, 9), stride=1, padding=(2, 4), dilation=(2, 3), groups=1, bias=False)` to an FP32 input `[8, 32, 512, 512]` (0.25 GiB).
The output is `[8, 64, 508, 496]` (0.48 GiB). Each output has 1440 product terms, and there are 185.1 G FMAs in total.
[problem.json](problem.json) records the source, evaluator and MIT-license hashes at KernelBench `423217d9`, the configuration and the weight state.

**Status (#430): win (2.23× / 2.18× of warmed `torch.compile`): 5.14 / 5.18 ms vs eager 12.79 / 12.84 ms and compile 11.48 / 11.27 ms, seeds 20261026 / 20261027.**
The generalized `contraction.tf32_mma` (stride, dilation, padding and bias, [the TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md#stride-dilation-padding-and-bias-430)) maps this problem; every original-shape output passed the complete checks.
Results and checks: [the standard-convolution package](../conv_standard/README.md#stride-dilation-padding-and-bias-430). The CPU-preparation notes below are from #423.

## Pinned reference settings

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets **no** precision flags.
Recorded on the CPU with torch 2.11.0+cu128 and cuDNN 9.19.0: `cudnn.allow_tf32=True` (`cudnn.conv.fp32_precision='tf32'`), `cuda.matmul.allow_tf32=False`, and `cudnn.benchmark` and `cudnn.deterministic` both False.
**GPU TODO:** confirm that this shape dispatches a TF32 tensor-core kernel (eager and `torch.compile`), and count the strict-FP32 and TF32 criterion violations against the pinned reference.

The weight comes from the default initialization after `eval.set_seed(42)` on the CPU (weight `[64, 32, 5, 9]`, SHA-256 `8c8d6019cca42b64…`). The source takes it as a runtime input in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_standard/workload.py), and `Conv.original(80)` gives the full shape.
Row `r = b*64 + oc` reads weight row `r mod 64`. Each output starts from `+0` and applies 1440 FP32 FMAs `acc = fma(rna(w), rna(x), acc)`, with `ic` outer and the kernel dims row-major inside. Here `rna` is `tf32-rna/v1` spelled as integer operations, as in #366.
Input coordinates are `o*stride + k*dilation` with stride [1, 1] and dilation [2, 3].
Padding [2, 4] uses the #86 skip form, `select(inside, fma, acc)`. The load coordinate is wrapped into the plane with `remui`, so the address stays in bounds for skipped taps.
The contract permits every row prefix up to capacity. The inputs are readonly and initialized, may alias each other, and are separated from the writable output.

## CPU checks

evidence/checks.json.gz records the results of run.py, using the native compiler at main `765e653d` (`source_core` `c44462440745b2e0…`).

- **Original-shape intake:** admitted under policy `a100-tf32-mma/v1`. Source SHA-256 `16939519ecfc1760…`.
- **TF32 request:** `contraction.tf32_mma [108]` is refused at the original shape and at both small capacities, with reason `unproved-premise` and no diagnostic.
- **Modeled callers:** at capacities 4x2x2x6x18 and 6x3x3x6x19 (rows×OC×IC×spatial), 104 complete small callers match the integer-rational [oracle](../conv_standard/reference.py) on the modeled source. Each caller compares every input, weight, output and 4096-byte guard byte, with NaN compared by class.
  - There are 13 value families, including TF32 ties, subnormals, infinities and NaN.
  - Each family runs at 0, 1, capacity−1 and capacity active rows.
- **Strict candidate:** All 104 callers also pass on the candidate mapped with `loop.map_output_folds_tiled`. A fresh compiler session replays the candidate byte for byte from its source and history.

## Where contraction.tf32_mma refuses

Each probe changes one property of the accepted Conv1d template (OC=16, IC=8, L=70, KW=3) to this problem's value (refusals.json):

| Probe | Outcome |
|---|---|
| N-D window | **refused** (`unproved-premise`) |
| padding | **refused** (`unproved-premise`) |
| dilation | **refused** (`unproved-premise`) |
| innermost KW | **refused** (`unproved-premise`) |
| IC | accepted; emission has 96 `mma.sync` |
| OC | accepted; emission has 24 `mma.sync` |
| IC, OC and innermost KW on the 1D template | **refused** (`unproved-premise`) |
| K depth (KW=1, IC = K rounded up to 8) | accepted; emission fails (`malformed-request`, 8 MiB stack) |

**Output size.** The output is 129,007,616 elements (6.0% of 2^31) and the input is 67,108,864 (3.1%). Both fit the 2^31 printer bound on main, and the 2^62 index bound of draft #416.
Apart from the size bound, #416 changes nothing that blocks this problem: the window, padding, stride, dilation, KW, IC and bias are all source-template and shape-check limits.

## Reproduce (CPU only)

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/run.py --problem 80 --output OUT/checks
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/probe.py --output OUT/probe
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_standard_packages.py
```

## GPU TODOs

- Profile the dispatched kernels under the pinned defaults and with TF32 off. Count criterion violations for the strict and TF32 sources at the original shape.
- Once a generalized TF32 pass exists: native small callers at pointer residues 0 and 4, compute-sanitizer, and original-shape gates and timing against eager and warmed `torch.compile`.
