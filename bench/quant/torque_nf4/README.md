# Torque NF4 GEMV

Tracking: [NF4 #200](https://github.com/ut-infraai/kcert/issues/200), part of
[quantized GEMV #196](https://github.com/ut-infraai/kcert/issues/196).

This package defines the exact scalar source and composes registered FP32 carry
distribution, scheduling and source-derived lookup staging. Full performance
records are retained under `study/torque-nf4-lookup`.

`Shape.source()` generates ordinary source MLIR. The codebook consists of 16
exact FP32 constants selected by the decoded nibble. Each output has 32 independent
FP32 lane carries. A lane visits `1024*group + 32*lane + 8*sub + offset`, where
`sub` increases from zero through three and `offset` is `0,4,1,5,2,6,3,7`.
Dequantization rounds `codebook[code] * scale` to FP32 before the activation
product enters an explicit FP32 FMA. The final 31 additions preserve the
descending 16, 8, 4, 2, 1 tree. Statically bounded tails omit inactive lanes
before any load. Scale groups use the global lane base divided by 64, preserving
the original unpadded scale-allocation bounds for static tails.

The source matches the storage and arithmetic of
[Torque revision ddb650c9](https://github.com/yogasrivarshan/Torque/blob/ddb650c91af2b004a1c0741410c60bd2136e51fd/workloads/nf4_kernels/benchmark_vs_sota.cu).
The independent oracle decodes bytes directly and uses libc `fmaf`; it does
not interpret the generated MLIR or extract its indices.

| Argument | Storage | Caller conditions |
| --- | --- | --- |
| weights | `[N,K/2]` uint8 bytes viewed as little-endian i32 words | Initialized, readonly, 16-byte base alignment; high nibble is even K |
| scales | FP32 `[N,K/64]` | Initialized, readonly, four-byte alignment; no double quantization |
| activation | FP32 `[K]` | Initialized, readonly, 16-byte base alignment |
| output | FP32 `[N]` | Writable, four-byte alignment, separated from every input |
| vectors | index | Zero or one; zero preserves the output allocation |

K must be positive and divisible by 64; N must be positive. Input buffers may
alias when their individual requirements hold. The modeled source accepts all
FP32 input bits. Native production comparisons use finite activations and
ordinary scales; arithmetic NaN behavior has the compiler's separately stated
native correspondence premises.

Run from the repository root after activating the pinned toolchain and building
`make -j8 proof`, `python3 extract/build_public.py`, and
`python3 extract/build_public.py --backend native`:

`make torque-nf4-source-regression` builds the shared compiler, runs its reused
AWQ support regressions, and then runs the NF4 source tests. For focused checks
with an already built compiler:

```sh
export TMPDIR=/tmp
ulimit -s 65536
PYTHONPATH=. python3 -m unittest discover -s test/compiler -p 'test_torque_nf4_source_api.py' -v
PYTHONPATH=. python3 -m bench.problems.torque_nf4.check --output outputs/nf4/model --columns 1 --model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 -m bench.problems.torque_nf4.check --output outputs/nf4/native --native --exact-inputs
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 -m bench.problems.torque_nf4.check --output outputs/nf4/tail --k 1088 --native --exact-inputs
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 -m bench.problems.torque_nf4.check --output outputs/nf4/distributed-tail --k 1088 --distribute --native --exact-inputs
```

Select a local pins file with `KCERT_TOOLCHAIN_PINS` before importing the runtime.
Large explicit sources need the increased host stack. Pass sites come from the
initial normalized source; the verbose emitted text can exceed the convenience
parser's token budget. Neither adjustment changes the compiler's checks.
`--compile-only` saves admitted, mapped source and replay evidence without a
native build. Native checks compare all outputs, initialized inputs, inactive
outputs, and output guards for seeds 19 and 731 and vector counts zero and one.
One-launch conformance intervals in these records are not benchmark results.
The modeled tests also include explicit cancellation witnesses: interleaving
`2^24, 1, -2^24` returns zero, and a fused-rounding case returns `2^-46` where
separate multiplication and addition would return zero.

`prepare_reference.py` verifies every external source hash before copying the
reference build inputs. `upstreams.json` pins Torque and the five bitsandbytes
files, including their download URLs. With those local sources available:

```sh
python3 -m bench.problems.torque_nf4.prepare_reference --torque /path/to/Torque --bnb /path/to/bitsandbytes/csrc --output outputs/nf4/reference
/path/to/cuda-12.3/bin/nvcc -O3 -arch=sm_80 -std=c++17 --fmad=true --ftz=false outputs/nf4/reference/reference_check.cu -o outputs/nf4/reference/check
CUDA_VISIBLE_DEVICES=1 outputs/nf4/reference/check
CUDA_VISIBLE_DEVICES=1 outputs/nf4/reference/check --inject
```

The last command must exit with status 2: it flips one bit in the final V5 output
on the small case. The normal run validates every output against an independent
CPU FMA oracle for Torque's reproduction, V5, and the actual bitsandbytes kernel,
then records randomized-order CUDA graph timings for each shape. These reference
timings measure CUDA kernels, separately from the registered KDSL baseline.

The source-derived lookup is tracked in [#206](https://github.com/ut-infraai/kcert/issues/206).
The selected schedule obtains 128-bit loads through existing LLVM lowering;
[#207](https://github.com/ut-infraai/kcert/issues/207) records why an additional
explicit load-run form is unnecessary for the report shapes. Source capture
support and FP32 output landed through #205 and #215. The `--lookup` option
in the conformance driver appends the registered lookup pass.

The registered carry source requires at least one full 1024-element tile.
Coalescing requires a column count divisible by the selected factor. The
baseline mapping also supports smaller K. The report shapes satisfy both
conditions.

For matched resident timing against both pinned reference kernels, first build
the reference cubin with the pinned CUDA 12.3 toolchain:

```sh
/path/to/cuda-12.3/bin/nvcc -O3 --cubin -arch=sm_80 -std=c++17 --fmad=true --ftz=false outputs/nf4/reference/reference_check.cu -o outputs/nf4/reference/reference.cubin
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 -m bench.problems.torque_nf4.benchmark --k 4096 --n 4096 --reference-cubin outputs/nf4/reference/reference.cubin --output outputs/nf4/optimized
```

The default schedule distributes carries, requests unrolling of the inner
four-step loops, coalesces eight workgroups, coarsens by two, fuses readonly
members and stages the source codebook. Native LLVM lowering emits 128-bit
weight and activation loads for these sources. The benchmark verifies and
replays the candidate, checks all output bits and caller bytes against an
independent byte/FMA oracle, then measures candidate, V5 and actual bitsandbytes
on the same resident allocations. Transfers and comparisons are outside timing.
The host oracle has independent Python-oracle tests for full and tail shapes,
cancellation and fused rounding. `--no-lookup` retains the scalar selection
checkpoint for comparisons.
