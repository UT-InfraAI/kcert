# KernelBench FP32 standard convolution, L1 #50

Part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264), following the conventions of [#234](https://github.com/ut-infraai/kcert/issues/234). The template is the [Conv1d package](../conv1d/README.md) (#359, TF32 path #366).
The pinned upstream model applies `nn.Conv2d(in_channels=3, out_channels=96, kernel_size=11, stride=4, padding=2) (dilation 1, groups 1, bias=True by default)` to an FP32 input `[256, 3, 224, 224]` (0.14 GiB).
The output is `[256, 96, 55, 55]` (0.28 GiB). Each output has 363 product terms, and there are 26.7 G FMAs in total.
[problem.json](problem.json) records the source, evaluator and MIT-license hashes at KernelBench `423217d9`, the configuration and the weight state.

**Status (#430): win (1.35× / 1.34× of warmed `torch.compile`): 2.18 / 2.17 ms vs eager 4.66 / 4.64 ms and compile 2.93 / 2.91 ms, seeds 20261026 / 20261027.**
The generalized `contraction.tf32_mma` (stride, dilation, padding and bias, [the TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md#stride-dilation-padding-and-bias-430)) maps this problem; every original-shape output passed the complete checks.
Results and checks: [the standard-convolution package](../conv_standard/README.md#stride-dilation-padding-and-bias-430). The CPU-preparation notes below are from #423.

## Pinned reference settings

The pinned evaluator compares with `torch.allclose(atol=1e-4, rtol=1e-4)` and sets **no** precision flags.
Recorded on the CPU with torch 2.11.0+cu128 and cuDNN 9.19.0: `cudnn.allow_tf32=True` (`cudnn.conv.fp32_precision='tf32'`), `cuda.matmul.allow_tf32=False`, and `cudnn.benchmark` and `cudnn.deterministic` both False.
**GPU TODO:** confirm that this shape dispatches a TF32 tensor-core kernel (eager and `torch.compile`), and count the strict-FP32 and TF32 criterion violations against the pinned reference.
With IC = 3, cuDNN may choose a non-tensor-core kernel. If it does, the TF32 source would be the wrong relation for this problem.
**GPU TODO (bias):** check that the bias is a separate FP32 `add_` after the convolution, which is what the source models.

The weight and bias come from the default initialization after `eval.set_seed(42)` on the CPU (weight `[96, 3, 11, 11]`, SHA-256 `bbb5925cbed8895d…`; bias `1dc94b2c3959f18b…`). The source takes them as runtime inputs in the original layout.

## Source

The [small source](source-tf32.mlir), [contract](contract.json) and [witness](witness.json) come from the shared [generator](../conv_standard/workload.py), and `Conv.original(50)` gives the full shape.
Row `r = b*96 + oc` reads weight row `r mod 96`. Each output starts from `+0` and applies 363 FP32 FMAs `acc = fma(rna(w), rna(x), acc)`, with `ic` outer and the kernel dims row-major inside. Here `rna` is `tf32-rna/v1` spelled as integer operations, as in #366.
Input coordinates are `o*stride + k*dilation` with stride [4, 4] and dilation [1, 1].
Padding [2, 2] uses the #86 skip form, `select(inside, fma, acc)`. The load coordinate is wrapped into the plane with `remui`, so the address stays in bounds for skipped taps.
The output is one FP32 add, `sum + bias[oc]`. The bias is not rounded to TF32.
The contract permits every row prefix up to capacity. The inputs are readonly and initialized, may alias each other, and are separated from the writable output.

## CPU checks

evidence/checks.json.gz records the results of run.py, using the native compiler at main `765e653d` (`source_core` `c44462440745b2e0…`).

- **Original-shape intake:** admitted under policy `a100-tf32-mma/v1`. Source SHA-256 `fad44397d10ad7d5…`.
- **TF32 request:** `contraction.tf32_mma [108]` is refused at the original shape and at both small capacities, with reason `unproved-premise` and no diagnostic.
- **Modeled callers:** at capacities 4x2x2x14x14 and 6x3x3x14x18 (rows×OC×IC×spatial), 104 complete small callers match the integer-rational [oracle](../conv_standard/reference.py) on the modeled source. Each caller compares every input, weight, bias, output and 4096-byte guard byte, with NaN compared by class.
  - There are 13 value families, including TF32 ties, subnormals, infinities and NaN.
  - Each family runs at 0, 1, capacity−1 and capacity active rows.
- **Strict candidate:** 91 of these callers also pass on the candidate mapped with `loop.map_output_folds_tiled`. A fresh compiler session replays the candidate byte for byte from its source and history. The other 13 exceed the bounded modeled execution of the launched stage (reference fuel at most 10^6) and answer `caller-rejected`, although `validate_caller` accepts them. They are recorded, not compared.

## Where contraction.tf32_mma refuses

Each probe changes one property of the accepted Conv1d template (OC=16, IC=8, L=70, KW=3) to this problem's value (refusals.json):

| Probe | Outcome |
|---|---|
| N-D window | **refused** (`unproved-premise`) |
| padding | **refused** (`unproved-premise`) |
| stride | **refused** (`unproved-premise`) |
| innermost KW | **refused** (`unproved-premise`) |
| IC | **refused** (`unproved-premise`) |
| OC | accepted; emission has 24 `mma.sync` |
| bias | **refused** (`unproved-premise`) |
| IC, OC and innermost KW on the 1D template | **refused** (`unproved-premise`) |
| K depth (KW=1, IC = K rounded up to 8) | accepted; emission fails (`malformed-request`, 8 MiB stack) |

**Output size.** The output is 74,342,400 elements (3.5% of 2^31) and the input is 38,535,168 (1.8%). Both fit the 2^31 printer bound on main, and the 2^62 index bound of draft #416.
Apart from the size bound, #416 changes nothing that blocks this problem: the window, padding, stride, dilation, KW, IC and bias are all source-template and shape-check limits.

## Reproduce (CPU only)

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/run.py --problem 50 --output OUT/checks
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_standard/probe.py --output OUT/probe
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_standard_packages.py
```

## GPU TODOs

- Profile the dispatched kernels under the pinned defaults and with TF32 off. Count criterion violations for the strict and TF32 sources at the original shape.
- Once a generalized TF32 pass exists: native small callers at pointer residues 0 and 4, compute-sanitizer, and original-shape gates and timing against eager and warmed `torch.compile`.
