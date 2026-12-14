# BitNet ternary GEMV

[Issue #199](https://github.com/ut-infraai/kcert/issues/199) targets the faster of
Torque v2 and the adapted Microsoft BitNet kernel on eight A100 shapes.
The scalar source and serial output mapping are admitted and replayable.
The faster packed-dot candidate is an **unverified ManualExperiment**.
It is not a registered KDSL schedule.

## Contract and reference

Torque is pinned to `ddb650c91af2b004a1c0741410c60bd2136e51fd`.
The reference is `microsoft_kernel` in
`workloads/bitnet_kernels/benchmark_vs_microsoft.cu`, with FP32 output and
`float(acc) * act_scale_inv * weight_scale`.
The original `ladder_int8xint2_kernel` divides by a BF16 scale and writes BF16;
it has a separate arithmetic and output contract.

`suite.py` generates rank-one MLIR, a caller contract, and compact witnesses.
The source takes int8 activations, interleaved row-major i32 weight words,
two readonly FP32 scales, an FP32 output, and a bounded output-group count.
Each group contains sixteen outputs. Empty and partial group counts retain
inactive output bytes.

For logical element `4*i+j`, the code occupies bits `2*i+8*j` in its word.
Codes {1,2,3} represent weights {-1,0,1}. The admitted source also defines code
zero as -2, matching the native decoder. Integer products and accumulation
use modular i32 operations. All eight shapes have signed-int32 headroom even
on the larger four-code domain with activations -128 through 127.
Conversion and the two FP32 multiplications remain in their original order.
Scales use buffers because the public source ABI has no FP scalar parameters.

The contract requires readable initialized inputs, writable output, and
input/output separation. Activations require 16-byte alignment; other views
require four-byte alignment. Allocation guards remain outside each view.

## Checked baseline and experimental candidate

The registered `loop.map_output_folds` pass gives each output a serial dot.
All eight production shapes and the 16x32 fixture pass admission and fresh
replay. The first native serial-dot mapping takes about 37 us on 2560x2560,
compared with about 5.6 us for the reference kernels.

`prototype.py` generates a literal MLIR edit with four outputs per block and
32 lanes per output. It uses an aligned 16-byte activation load, four native
packed integer dots per word, and a descending XOR integer shuffle reduction.
Setting each decoded byte's high bit before subtracting two prevents borrow
between bytes; XOR then recovers four signed code-minus-two bytes.
The edit is saved with its verified anchor, manifest, and explicit
`experimental-unverified` assurance through `ManualExperiment`.

Confirmation uses independent random rows, 50 warmups, 200 resident launches
per sample, and five rounds with randomized kernel order. Each entry below is
the median of five CUDA-event batch means in microseconds. Transfers, input
generation, weight permutation, compilation, and correctness checks are
outside timing. The weights remain resident and repeated runs are cache warm.

| N x K | Microsoft FP32 | v2 | Prototype | Speedup over better reference |
| --- | ---: | ---: | ---: | ---: |
| 2560 x 2560 | 5.489 | 5.606 | 4.439 | 1.24x |
| 3840 x 2560 | 6.784 | 6.692 | 4.905 | 1.36x |
| 13824 x 2560 | 12.954 | 14.776 | 9.764 | 1.33x |
| 2560 x 6912 | 10.010 | 10.015 | 6.477 | 1.55x |
| 3200 x 3200 | 6.211 | 7.414 | 5.591 | 1.11x |
| 4800 x 3200 | 7.813 | 9.027 | 6.584 | 1.19x |
| 20480 x 3200 | 21.263 | 26.220 | 16.635 | 1.28x |
| 3200 x 10240 | 13.184 | 14.500 | 8.602 | 1.53x |

The geometric mean speedup is 1.31x. These are finite kernel measurements,
not an end-to-end inference result or proof of the edited kernel.
The [saved evidence](evidence.json) includes raw timing samples and identities.
The harness checks every output bit against independent CPU integer dots and
separately rounded scaling, for the candidate and both references, before and
after timing. Sixteen output guard bytes are checked per kernel. Microsoft
receives its separately permuted weights; v2 and KDSL use row-major words.
The pinned Microsoft kernel uses eight-lane subgroups without shared memory
or barriers. v2 uses 32 lanes.

## Reproduction

Activate the pinned toolchain following [installation](../../../docs/INSTALLATION.md).
If paths differ, supply a private `KCERT_TOOLCHAIN_PINS` file with the actual
installation paths and unchanged pinned versions and library hashes.
Build from this checkout:

```sh
make -j4 proof
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_bitnet_reference.py
PYTHONPATH=. python3 test/compiler/test_bitnet_source_api.py
PYTHONPATH=. python3 bench/problems/bitnet_ternary/preflight.py --full-shapes
```

Native runs require a checkout of the pinned Torque revision. The runner
extracts unchanged benchmark kernel definitions from Git, records their
hashes, and compiles the same-process harness with pinned CUDA. Source
emission is compiled through KDSL's pinned NVVM backend.
Use the cooperative lock and check that the shared GPU is idle:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. flock -n /tmp/kcert-gpu.lock \
  python3 bench/problems/bitnet_ternary/native.py --torque /path/to/Torque \
  --prototype --iterations 200 --seed 731 --resume \
  --output outputs/bitnet-confirmation
```

Omit `--prototype` to build the registered serial-dot mapping. Add
`--packed-dot` to apply the registered `integer.ternary_dot16` pass before
mapping; it retains the serial K fold and does not use subgroup shuffles.
Use `--shape 2560x2560` to limit a run. The runner stops if a competing compute
process appears before timing; `--resume` skips completed shapes for the same
configuration. It records process state and device conditions locally and
does not reset the GPU or change clocks. `--all-codes` additionally exercises
code zero. The harness checks zero work and a single active group as well as
the full output count. `--validate-only` permits short correctness checks on a
shared device without warmups or timing samples.

## Registered compiler passes

The [registered packed-dot pass](../../../src/forms/integer_ternary_dot/README.md)
implements the #208 fragment, with complete scalar reference retention,
actual-run arithmetic proofs, guarded wide transport, and scalar fallback.
Its dedicated API regression covers replay, mapping composition, i32 wrap,
intermediate consumers, and refusal cases. `packed_checks.py` exercises three
native source variants at aligned and unaligned pointer residues, with exact
allocation and guard bytes, plus a mapping-first native variant. Use `preflight.py --packed-dot --full-shapes` for
admission and replay across all production shapes.
The [packed-pass evidence](../../../docs/validation/ternary_dot/README.md)
records 64 native fixture cases, all-eight-shape exact checks, and a matched
2560x2560 timing: 23.69 us for scalar mapping versus 11.76 us for packed mapping
(2.02x). The registered packed mapping still trails the better reference.

[PackedTernaryDecode.v](../../../src/analyses/integer/PackedTernaryDecode.v) proves the
byte-isolated decode for all 256 four-code combinations, a per-product bound,
headroom at the largest K, and exact modular fold invariance under permutation.
The #208 pass checks the packed source/native fragment. The
[#209](https://github.com/ut-infraai/kcert/issues/209) pass connects actual source
execution to complete subgroup participation, shuffle legality, output
ownership, completion, and exact allocation observations.

The registered `loop.reduce_i32_subgroup/v1` schedule combines the checked
packed dot with a full-warp modular reduction. It uses 128 threads and four
outputs per block, retaining the original FP32 epilogue and immutable caller
contract. See [native subgroup verification](../../../docs/I32_SUBGROUP_NATIVE.md).
Use `native.py --subgroup --all-codes` for the pinned production comparison;
`subgroup_checks.py` covers the second source body, K remainders, empty work,
nonzero initial values, partial blocks, unaligned activations, and guards.
The final registered-chain evidence
records exact results and raw timing samples: 1.318× geometric mean over the
better Microsoft/v2 FP32 reference, with a win on each of the eight shapes.
