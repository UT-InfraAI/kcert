# KernelBench Sigmoid

This package tracks [issue #331](https://github.com/ut-infraai/kcert/issues/331)
(wave tracker #264). The pinned upstream model
(KernelBench `423217d9`, SHA-256 `8f3ae782…`) computes `torch.sigmoid(x)` on
contiguous FP32 `[4096,393216]` from `torch.rand`: 1,610,612,736 elements,
6 GiB in and 6 GiB out. Provenance binds the
source, evaluator (`atol=rtol=1e-4`, `equal_nan=False`) and license.

**Status: the target is met with the declared hardware profiles of
[#370](https://github.com/ut-infraai/kcert/issues/370).** The registered schedule
`loop.parallelize 393216x1024` + `loop.vectorize 4` of the hardware source
[source_hw.mlir](source_hw.mlir) measured **7.566 ms** and **7.567 ms**
against 7.646 ms and 7.647 ms for warmed, graph-captured `torch.compile`
(1.0% faster) and 7.686 ms and 7.687 ms for eager PyTorch, in two evaluator
trials. Every output word met the derived policy and the evaluator criterion.
The result rests on the hardware model `hw` of the profile
`a100-fp32-approx-instructions/v1`, written `hw_ex2` and `hw_rcp` below, and on
the device premise that the A100 instructions compute a documented model
(`a100_fp32_approx_instructions_conformance`; no axioms) ([section](#hardware-profiles-370)).

With the strict `fp32-exp-software/v2` source (draft #351, the sections below
up to "Hardware profiles") the target is not met: the best registered
schedule takes 8.137 ms against 7.639 ms for `torch.compile` (0.939x). That
kernel is compute-bound on the declared software exponential; no registered
schedule or pinned recipe removes that work.

## Source and numerical policy

[source.mlir](source.mlir) is PyTorch's CUDA form `1 / (1 + exp(-x))`:
`mulf x, -1.0`; `math.exp {kcert.arithmetic = "fp32-exp-software/v2"}`;
`addf 1.0, e`; `divf 1.0, d`. Unannotated `math.exp` is refused at intake.
[workload.py](workload.py) instantiates any static capacity with a
four-byte-aligned caller contract. The 64-element [witness](witness.json)
holds edge encodings (signed zeros, subnormals, infinities, NaNs, exp guard
thresholds) and seeded words. NUMERICAL_POLICY.md
proves `|y - sigmoid(x)| <= 2.52e-5` for every finite input from the declared
exp bound alone; only the PyTorch reference's own error rests on measured
agreement.

## Selected registered schedule

```python
c.apply(c.propose('loop.parallelize', [4], integers=[24576, 1024]))
c.apply(c.propose('loop.vectorize', [11], integers=[4]))
# runtime.build.source_artifact.build(c, ..., argument_metadata='contract-facts')
```

32 registers, no stack/local/shared memory, v4 global transport, strict
`div.rn` (lowered to `rcp.rn`), no approximate or FTZ arithmetic.
Emission, replay, proposals and SASS.

## Correctness evidence

* Small intake: source, mapped and
  vector stages admit, replay in a fresh process and equal the independent
  strict trace on 24 complete modeled callers.
* Original-capacity intake: every
  stage admits and freshly replays at full capacity. The modeled interpreter
  refuses complete original-capacity launched execution (`caller-rejected`);
  native checks cover that scope.
* Guarded native callers: four
  receipt-built candidates, 8 active counts, pointer residues 0/4/8/12,
  complete caller bytes and external guards: 128 cases pass. Compute Sanitizer
  memcheck on 12 representative cases (freshly reconstructed scalar and vector
  receipts, active 0/5/64, residues 0/4) reports zero errors
  (record, log).
  Nsight Compute metrics are in evidence/ncu.
* Complete original-shape validation in every timed run: all output words
  equal the independent C++ trace (oracle.cpp) bit for bit;
  all input words, inactive output and allocation tails are unchanged; the
  actual eager and compiled Models pass the evaluator criterion against
  KDSL (maximum absolute difference 3.52e-6). Destinations are poisoned
  before each check, and checks repeat before and after captured timing.
  Trial 1 adds the odd active
  count 1,610,612,699.
* Inputs follow the evaluator protocol (seed 42, CPU `torch.rand`) in
  anonymous memory, never on disk. Trial 0 (seed 734796314) and trial 1
  (seed 576165995) hashes `27768553…`, `b257f4e5…` equal the Softmax study's.

## Measurements (captured median ms, physical GPU 1, A100 80GB PCIe)

| Schedule | KDSL | eager | compile |
| --- | ---: | ---: | ---: |
| **vector 24576x1024, contract-facts** (run) | **8.137** | 7.678 | 7.639 |
| same, trial 1 with odd tail (run) | 8.182 | 7.718 | 7.675 |
| vector 24576 / 12288 / 6144 x1024 (run) | 8.179 / 8.211 / 8.263 | 7.684 | 7.643 |
| one packet per thread, block 1024 / 512 / 256 / 128 (runs, 4) | 9.449 / 8.700 / 8.718 / 8.666 | 7.686 | 7.649 |
| vector + owned `loop.unroll_hint` 2 or 4 (run) | 9.015–9.232 | 7.678 | 7.639 |

Exploratory uncaptured sweeps cover 25 more launches,
scalar mapping (10.7–13.3 ms), `range`/`range32` recipes (9.1–9.2 ms),
`contract-noalias`/`contract-bounds` metadata and a 16-byte-alignment
contract variant. None beats 8.16 ms.

## Why it loses

Nsight Compute, 13824x1024 vector kernel: 3.146 G warp instructions (62.5
per element), issue slots 81% busy, FMA pipe 74%, DRAM 78% of peak; the top
stalls are math-pipe throttle and not-selected. Per element the declared exp
issues 10 FMAs, 8 multiplications, a correctly rounded reciprocal (about 10
instructions with its range check and convergence branch) and 9 guard
compares/selects; the sigmoid reciprocal adds about 10 more. Both PyTorch
kernels run at copy speed.

An **explicitly unverified** ManualExperiment (prototype.py,
`experiment.py --prototype`) replaces each v2 expansion with a strict
range-reduced exp (Cody-Waite, degree-6 polynomial, exact exponent-bit
scale; about 20 instructions). It stays within 1.2e-7 of both Models and is
faster, but still loses: best 7.815 ms against 7.649 ms
(run). A cheaper declared exp alone does
not close the gap; the strict reciprocal and transport overhead remain.
Swish (#332) measured hardware `__expf` and other strict exps and also lost.

**Blocker.** A win needs arithmetic the current source contract cannot
express: an approximate exp/reciprocal under its own source-bound numerical
profile (as `torch.compile` uses), or a much cheaper declared exp together
with lower transport overhead. Both are shared numerical-capability work
(#248, #243). No capability issue is opened: the measured prototype does not
win, and #332 records the same limit.

## Hardware profiles (#370)

[source_hw.mlir](source_hw.mlir) is the same PyTorch CUDA form with the
declared hardware profiles ([guide](../../../../../docs/FP32_HW_APPROX_GUIDE.md)):

```mlir
%negated = arith.mulf %x, %minus_one : f32
%e = math.exp %negated {kcert.arithmetic = "fp32-exp-hw/v1"} : f32
%denominator = arith.addf %one, %e : f32
%y = arith.divf %one, %denominator {kcert.arithmetic = "fp32-div-hw/v1"} : f32
```

`workload.fixture(capacity, profile='hw')` gives it at any capacity, with the
64-element [witness_hw.json](witness_hw.json) (the strict edge words plus the
hardware thresholds below and seeded words). The exponential prints as
`mul.rn.f32` by `0x3fb8aa3b` and `ex2.approx.f32`; the division prints as
`rcp.approx.f32` and `mul.rn.f32` by 1. The source meaning is deterministic:
`Y = mul.rn(1, hw_rcp(D))`, `D = RN(1 + E)`, `E = hw_ex2(mul.rn(-x, 0x3fb8aa3b))`.
The native observation is `hardware-arithmetic-outputs/v1`: inputs, inactive
outputs, allocation tails and guards are compared bitwise and every output
word within the policy below. Intake refuses an unannotated exp, unknown
profile versions, a division fast-math flag and `arith.negf`
(record).

### Numerical policy

The bound holds for every permitted `E` and `r = hw_rcp(D)`, so for the device
under the device premise and for the CPU model alike. It follows the Swish
derivation (#332) without the final product. With `t = exp(-x)`,
`s = 1/(1+t)`, `u = 2^-24` and `rho(x) = 2^-20 + 2^-23 |x|`:

1. `fp32_exp_hw_permitted_declared`: `E >= 0` with `|E - t| <= rho(x) t + 2^-125`,
   or `E = +inf`. Then `1 + E = (1 + t)(1 + g)` with `|g| <= rho(x)(1 - s) + 2^-125`.
2. `D = (1 + E)(1 + d2)` with `|d2| <= u`, and `D >= 1`.
3. For `D < 2^126`, `fp32_div_hw_permitted_core` (numerator 1, so the final
   `mul.rn` is exact) gives `Y = (1/D)(1 + d3) + e3`, `|d3| <= 2^-21`, `|e3| <= 2^-149`.
4. Together `|Y - s| <= (2^-21 + u + rho(x)(1 - s) + 2^-40) s + 2^-149`.
5. For `D >= 2^126` (`x < -87.33`) the permitted reciprocal is within
   `2^-148` of `1/D`, and `s < 2^-125.9`. For `E = +inf` or `D = +inf`
   (`x <= -88.72`) `Y = +0` and `s < 2^-127.9`.

Every finite input therefore meets the declared policy

```text
|Y - s| <= (2^-19 + 2^-23 |x| (1 - s)) s + 2^-126,
```

with `Y` finite. `|x| (1 - s) <= 89` where the relative term matters, so
`|Y - s| <= 1.25e-5 s + 2^-126`, inside the evaluator's `1e-4 + 1e-4 s` by a
factor of 8 on the relative term and with every absolute term below `1e-37`.
NaN inputs give a NaN, `+inf` gives a finite word within `2^-19` of 1 and
`-inf` gives `+0`. [test_sigmoid_hw_policy.py](../../../../../test/local/test_sigmoid_hw_policy.py)
checks the policy (`workload.hardware_policy_holds`, exact 80-digit
arithmetic) for every permitted reciprocal of the extreme permitted
exponentials, and for the model word, on 654 inputs including zeros,
subnormals, `±3e38`, infinities and the underflow and overflow thresholds.
The remaining term against the evaluator is the error of PyTorch itself; the
complete comparisons below measure it.

### Registered schedule

```python
c.apply(c.propose('loop.parallelize', [4], integers=[393216, 1024]))
c.apply(c.propose('loop.vectorize', [11], integers=[4]))
# runtime.build.source_artifact.build(c, ..., optimization_recipe='baseline', argument_metadata='none')
```

- Both are existing registered passes; the compiler admits them on the
  hardware source. With `393216 x 1024` threads and width 4, each thread runs
  one packet.
- The PTX has `v4` global loads and stores, 5 `ex2.approx.f32` and 5
  `rcp.approx.f32` (four lanes and the scalar tail), no `.ftz`, no `div` and
  no FMA. The SASS has 152 instructions and 25 registers, with no stack, local
  or shared memory (candidate).
- optimizations/hardware/experiment.py
  admits each candidate at the original capacity, replays it in a fresh
  process and builds it with the pinned `baseline` recipe. The
  original-capacity intake admits
  and freshly replays the source, mapped and vector stages.

### Correctness

- Guarded native callers: source,
  scalar `2x8`, vector `2x8` and vector `3x32` receipts, 8 active counts,
  pointer residues 0/4/8/12 and 4096-byte external guards: 128 cases pass.
  The model equals the independent consistency-witness trace
  (`workload.hardware_reference_word`) bitwise and each stage model equals the
  source model; 63,680 bytes were compared bitwise and 2,512 output words
  within the policy (2,352 of them equal to the model word).
- Compute Sanitizer memcheck on 12 freshly reconstructed scalar and vector
  cases (active 0/5/64, residues 0/4) reports zero errors
  (record, log).
- Complete original-shape checks in every timed run, for every candidate,
  for active counts 1,610,612,736 and 1,610,612,699, before graph capture and
  before and after captured timing: every output word meets the policy in
  binary64 (worst `0.092` of the bound; maximum absolute error `1.07e-7`,
  maximum relative error `1.77e-7` against `s`), `allclose(eager, KDSL, 1e-4,
  1e-4)` holds, and the input bytes, inactive output bytes and both 32-byte
  allocation tails stay unchanged. The eager and compiled Models meet
  `allclose(model, s, 1e-4, 1e-4)`. The inputs follow the evaluator protocol
  (trial 0 seed 734796314 `27768553…`, trial 1 seed 576165995 `b257f4e5…`).

### Matched measurements

Median CUDA-event times in milliseconds on A100 GPU 1, 32 randomized,
interleaved samples per operation and run. A captured row times one replay of
a CUDA graph containing the complete operation.

| Operation | hw-run0 trial 0 | hw-run1 trial 1 | hw-run2 trial 0 |
| --- | ---: | ---: | ---: |
| **KDSL hardware vector `393216x1024`** | | **7.566** | **7.567** |
| KDSL hardware vector `786432x512` | | 7.592 | |
| KDSL hardware vector `1572864x256` | 7.581 | 7.583 | 7.586 |
| KDSL hardware vector `3145728x128` | 7.594 | 7.594 | 7.597 |
| KDSL hardware vector `3145728x128`, `contract-facts` | 7.606 | | |
| KDSL hardware vector `6291456x64` | 7.609 | | |
| `torch.compile(Model)` | 7.649 | 7.646 | 7.647 |
| Eager `Model` | 7.687 | 7.686 | 7.687 |

- `393216x1024` was selected from hw-run1 and confirmed in hw-run2 with a new
  timing seed. Its captured maximum (7.576 and 7.574 ms) is below the
  captured `torch.compile` minimum (7.634 and 7.635 ms) in both trials.
- Uncaptured, the same schedule took 7.568 and 7.571 ms; `torch.compile`
  took 7.766 and 7.738 ms, which include host dispatch inside the interval.
- Every listed launch runs one packet per thread. KDSL and `torch.compile`
  outputs have the same maximum errors against `s` in every run.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/preflight.py
PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/preflight.py --full --output <scratch>/intake-full
g++ -O2 -std=c++17 -ffp-contract=off -fno-fast-math -fopenmp -shared -fPIC \
  -o <scratch>/libsigmoid_oracle.so bench/problems/kernelbench_sigmoid/oracle.cpp
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/native_checks.py --output <scratch>/native-small
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 PYTHONPATH=. <torch-python> bench/problems/kernelbench_sigmoid/experiment.py \
  --output <scratch>/confirm --trial 1 --tails --candidate vector:24576x1024:m=contract-facts \
  --oracle <scratch>/libsigmoid_oracle.so --repetitions 12 --rounds 2
```

For the hardware profiles:

```sh
python3 -m unittest discover -s test/local -p test_sigmoid_hw_policy.py -q
PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/preflight.py --profile hw --output <scratch>/hw-intake-small
PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/preflight.py --profile hw --full --output <scratch>/hw-intake-full
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_sigmoid/native_checks.py --profile hw \
  --guard-bytes 4096 --output <scratch>/hw-native-small
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 PYTHONPATH=. <torch-python> \
  bench/problems/kernelbench_sigmoid/optimizations/hardware/experiment.py --output <scratch>/hw-run1 \
  --trial 1 --tails --candidate vector:393216x1024 --candidate vector:1572864x256
```

Runners take `/tmp/kcert-gpu.lock` for every GPU phase. Keep
scratch output on NFS; the full-shape runner holds its 12 GiB of host data in
anonymous memory only. Compiler: this tree at `d9d03fc9`, no compiler change;
each run summary records the native `source_core` SHA-256. PyTorch
2.11.0+cu128. sweep.py is exploratory timing only.
