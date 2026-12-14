# Online softmax: the rescaled-sum library and `loop.online_softmax`

This directory holds the numerical library behind `loop.online_softmax`, the pass that rewrites the plain three-pass
row softmax (max, sum of exp, normalize) into the online-partials pipeline `online-partials-approx/v1` of
bench/problems/kernelbench_softmax/online. It is not
trusted text: every statement is proved from `spec/numerics` (Policy*.v and the exponential accuracy theorems), and
nothing in `spec/**` depends on it.

## Modules

| Module | Contents |
| --- | --- |
| [ExpContract.v](ExpContract.v) | `softmax_exp_contract E eps`: a declared exponential on words. Instances `approx_exp_contract` (`fp32-exp-approx/v1`, `eps = 2^-20`) and `software_exp_contract` (`fp32-exp-software/v2`, `eps = 10^-4`, from `fp32_exp_guarded_finite_accuracy`); `contract_subtract_exp` for `E (fl (x - y))` |
| [RescaledSum.v](RescaledSum.v) | The reusable step of an online sum, `s' = s * f + t_0 + ... + t_(L-1)` with `f = exp(m - m')`: `rescaled_step` on brackets relative to masses at the running maximum, `rescaled_mass_shift` to move them to the new maximum, `rescaled_exp_contract` and `rescaled_one_word` for the factor and the terms |
| [RowTail.v](RowTail.v) | The normalize stage shared by both forms: `row_tail` (from any bracket of the row sum) and its closed form `row_tail_budget` |
| [OnlineSoftmax.v](OnlineSoftmax.v) | The six-stage online model for every tree (the #418 model renamed `online_*`; the stage-1 invariant now uses `rescaled_step`) and `online_softmax_bound` |
| [ThreePass.v](ThreePass.v) | The three-pass reference model `three_output`, its declared-exponential source operations and `three_softmax_bound` |
| [LogTail.v](LogTail.v) | Bounds for the declared log of the computed sum and for the logsumexp and log-softmax epilogues, including subtraction overflow |
| [SpecialRows.v](SpecialRows.v) | Rows of `-inf` (no finite maximum): NaN everywhere in both forms |
| [../registry/OnlineSoftmaxRegisteredPass.v](../registry/OnlineSoftmaxRegisteredPass.v) | The pass: request, typed refusals, `online_softmax_validate`, `online_softmax_validate_sound`, `online_softmax_pass_refines` |
| [../registry/PipelinePassCatalog.v](../registry/PipelinePassCatalog.v) | The registry of pipeline numerical source passes: `kdsl_pipeline_numerical_passes` (name, version, policy, source and candidate algorithms) |

A fused attention can reuse RescaledSum.v directly: its denominator is the same online sum (the numerator's terms are
signed, so it needs the signed counterpart of `rescaled_step`, which this library does not provide yet).

## Theorems

Let `u = 2^-24`, `y_i = exp x_i / sum_j exp x_j` the exact softmax of a row of `W` finite FP32 words, and
`row_relative eps c = (1+u)^2 (1+eps) / (1-c) - 1`,
`row_absolute eps c = (1+u)^2 (1+eps) / (1-c) * u / ((1-u) 2.7182) + 2^-120`.

- **#418, every tree** (`online_softmax_bound`). For the tree `(T, L, R, W2)`, `W = T R W2 L`, with `L T <= 2^20`,
  `R W2 <= 2^20`, `W <= e^kappa` and load `c = (T+1) 2^-20 + A u + u kappa + 2^-50 <= 1/4`, where
  `A = (W2-1) + (R-1) + 1 + (T-1) + L T`, every output of the online source is finite and
  `|Y_i - y_i| <= row_relative 2^-20 c * y_i + row_absolute 2^-20 c`. At the original tree `(16, 16, 24, 64)`
  (`kappa = 13`, 17 exponentials and 358 roundings per path) this is `3.9401e-5 y_i + 2.1929e-8`, which improves the
  written `3.96e-5 y_i + 2.2e-8` and #418's `softmax_online_bound` (`3.95e-5`). The #418 theorem itself is unchanged;
  PassBridge.v proves its model is `online_output`.
- **The reference** (`three_softmax_bound`). For a declared exponential `E` with relative error `eps`, `W <= e^kappa`
  and load `eps + (W-1) u + u kappa + 2^-50 <= 1/4`, every output of the three-pass source is finite and within
  `row_relative eps c * y_i + row_absolute eps c`. The serial sum has `W - 1` roundings on every path, so at the
  original width this is `2.4003e-2 y_i + 2.2454e-8` (approx) or `2.4208e-2 y_i + 2.2459e-8` (software).
- **Ordinary softmax** (`online_softmax_pass_refines`). If `request_kind q = SoftmaxRows` and
  `online_softmax_validate q = OnlineAccepted t`, then the candidate
  width equals the request width, the candidate envelope `(rc, ac)` lies inside the reference envelope `(rr, ar)`, and
  for every finite row and every element both forms are finite, `|Y_online - y| <= rc y + ac`,
  `|Y_three - y| <= rr y + ar` and `|Y_online - Y_three| <= (rc + rr) y + ac + ar`.
- **The log forms** (`online_log_pass_refines`). Write `c` for either tree's load and `δ = 2^-21` for
  the declared logarithm's relative error. For a finite row, the computed log of the shifted sum has
  absolute error at most `e = (1+δ) c/(1-c) + δ κ`. Adding back the maximum gives logsumexp with
  error at most `u |y| + (1+u) e`, where `y` is the exact logsumexp. For log-softmax, both pipelines
  return negative infinity if the rounded initial difference overflows. Otherwise each output
  is finite and its error is at most `(2+u) u |y| + (1+u) e` against the exact log-softmax.
  On the finite-output branch the candidate lies within the reference envelope and the distance
  between their outputs is bounded by the sum of their budgets.
- **Rows with no finite maximum** (`online_negative_infinity_row`, `three_negative_infinity_row`): an all `-inf` row
  gives the canonical NaN at every output in both forms.

The registered numerical results depend only on the four reviewed real-number foundations of
[ci/floating_foundation_policy.json](../../../ci/floating_foundation_policy.json) (`Classical_Prop.classic`,
`ClassicalDedekindReals.sig_forall_dec`, `ClassicalDedekindReals.sig_not_dec`,
`FunctionalExtensionality.functional_extensionality_dep`); there are no library axioms, no `Admitted` and no
`Parameter`. Each is listed in [test/check_floating_assumptions.v](../../../test/check_floating_assumptions.v).

## The pass

`loop.online_softmax` is a numerical source pass on a pipeline, not a stage pass: its input is the three-stage
reference pipeline and its candidate is a six-stage pipeline, so it sits before the per-stage catalog
([PassCatalog.v](../registry/PassCatalog.v), [docs/VERIFIED_PASSES.md](../../../docs/VERIFIED_PASSES.md)) rather than in it.
Each candidate stage is then an ordinary exact stage: the existing schedules, `loop.warp_row_softmax` and the exact
pipeline checker apply unchanged.

1. **Recognition** (online_pass.py
   `recognize`). The stage sources, contracts and bindings must equal the canonical rendering
   (three_pass.py) of a decoded
   `(kind, exp, rows, width)` byte for byte. Accepted forms: the three-pass softmax (`rowmax`, `rowsum` with
   `1 / S`, `normalize`, the last equal to the online package's normalize stage), logsumexp (`rowsum` ending in
   `log S + M`) and log-softmax (`log S`, then the L1 #24 normalize stage), each with `fp32-exp-approx/v1` or
   `fp32-exp-software/v2`. Refusals: `stage-count`, `stage-source`, `exp-undeclared`, `exp-mismatch`, `contract`,
   `bindings`, and `shift-not-attained` for #542's constant-shift form (no maximum pass, a shift the row need not
   attain).
2. **Validation** (`online_softmax_validate`, mirrored in `online_pass.validate`; the generated
   OnlineSoftmaxPassCases.v checks the
   mirror against the Rocq function on 23 requests covering every reachable verdict). Request: `[steps, lanes, rows2]`.
   Refusals include
   `row-length` (`rows, width >= 1`, `rows * width < 2^31`), `steps`, `lanes`, `rows2` (the split must divide the
   row), `packet-count` (`lanes * steps <= 2^20`), `combine-count` (`rows2 * width2 <= 2^20`), `width-bound` (no
   `kappa <= 40`; unreachable below `2^31`), `online-load`, `reference-load` (loads above `1/4`) and `envelope` (the
   candidate's proved envelope is not inside the reference's: small rows, where the serial sum has fewer roundings
   than the online path).
3. **Rewrite** (`online_pass.apply`). Softmax uses the six stages of workload.py. Log-softmax uses
   the six stages of the L1 #24 package. Logsumexp uses its first four stages, then folds the final sum,
   computes the logarithm, adds the row maximum and writes one word per active row to allocation 6.
   Each record includes the stage contracts and bindings, proved budgets and theorem names.

The numerical bounds assume a finite row. For ordinary softmax, SpecialRows.v covers all `-inf` rows. Rows with NaN, `+inf` or
isolated `-inf` entries keep the reference's classes (NaN everywhere, or `+0` at the `-inf` entries), which the local
tests and `run.py --three-pass` check on every special family.

## Sealed schedule validation

The public `online-softmax-validate` operation takes `kind`, `exp`, `rows`,
`width`, `steps`, `lanes` and `rows2`. A successful validation returns the tree
`[steps, lanes, rows2, width2, kappa]`, the proved policy and refinement theorem,
and the compiler build identity. A refusal returns the Rocq validator's reason.
The native `--three-pass` experiment and modeled runner use this operation after
recognizing the canonical source, contracts and bindings. The pass record
retains the validator's build identity.

The operation checks the numerical schedule. Source recognition and candidate
construction still use the front end described above. Ordinary stage advice and
execution use the existing checked source pipeline.

## Boundaries

- The models are operation-by-operation Rocq functions of the sources (as in #418): each operation is proved equal to
  the source evaluation of the decoded operation (`softmax_binary_source`, `softmax_exp_source`,
  `softmax_compare_source`, `softmax_select_source`, `three_exp_source`, `three_software_exp_source`), and the
  generated cases check the models against the NumPy traces. The loop and memory correspondence of the models to the
  source runs is documented, not proved, as for #418.
- Recognition of the source text is the Python front end (byte equality with the canonical rendering).

## Retained bias, online softmax, and scale

The opt-in retained route recognizes exactly the shared-caller sequence of
column bias, canonical three-pass row softmax, and column scale. It verifies
the wrapper sources, contracts, and bindings, then asks the sealed validator
for the online tree. The new source uses the existing checked
`loop.output-group` pass. Each lane owns full rows, keeps biased input and
packet statistics in SSA, and publishes the scaled words without caller
scratch. Hardware block and grid sizes are checked by the mapping pass.

The route covers contiguous rows up to 128 columns with complete packets
and a validator-approved budget. The scope is one-dimensional row ownership
with parallel rows inside a block. The existing six-stage online route
continues to cover wider rows and log forms. Source binder

The retained probability model equals the registered online probability.
For finite transformed rows the registered comparison bounds the distance
to three-pass softmax on the same rounded biased input. The final scale
propagates this distance through one rounded multiplication on each side,
assuming both products are within the FP32 overflow bound. The source model
checks zero, partial, full, and all-negative-infinity rows and refuses
mutation of a wrapper or intermediate binding. [Proof](Persistent.v)

The GH200 canary covers shapes 37×64 and 9×96 under two checked launch
geometries. It compares finite words bitwise and checks NaN classes at full,
partial, and zero activity with aligned and displaced pointers. All input,
inactive and guard bytes remain intact. Native receipt

```sh
python3 -B test/native/check_persistent_softmax.py --output "$OUT/persistent-softmax"
```

## Archived #49 channel softmax

The #49 specialization retains one 64-channel row for each batch and spatial
position of the original NCDHW phase-convolution output. It reads and stores
`(batch * channels + channel) * plane + position` directly. The existing
`loop.map_output_folds_tiled` schedule checks the nested ownership, and the
publication theorem gives a unique in-range coordinate for every output word.
The source binder checks the original bias, ordered softmax, stable sigmoid,
contracts and views before selecting the online tree. The retained route adds
the same FP32 bias and uses the original stable sigmoid sequence.

The numerical comparison combines the registered online probability budget
with the direct-division ordered softmax budget and the stable sigmoid's
one-quarter Lipschitz bound. It applies to finite biased rows with an attained
maximum and span at most 64, subject to sigmoid operand headroom. The compact
model check also compares special-value classes for an all-negative-infinity
row, positive infinity and NaN, and compares all remaining words to the
independent binary32 traces. Source binding
· Proof

The GH200 compact tail check matched 11,648 non-NaN words bitwise and 640
NaN classes per variant. It exercised full, partial and zero activity at
pointer residues 0 and 4 and preserved inputs, inactive words and guards.
Native tail receipt

The ordinary benchmark compares the retained tail against the existing fused
ordered tail with the same materialized convolution producer and pinned Torch
precision modes. The original #38 spatial and #99 row widths require a wider
retained schedule.

At the full #49 capacity on gh200-node, both variants passed the pinned eager
and compiled references, producer envelope, activity and guard checks, graph
replay and post-timing checks. The retained output differed from the ordered
source by at most `5.9605e-8` across all 134,217,728 output words, inside the
`9.3292e-6` source-relative allowance. The original and retained graph
medians were 1.620976 and 1.705792 ms. Their tail medians were 0.484592 and
0.567088 ms, and the compiled Torch graph in the retained run took 1.017744 ms.
Full matched receipt

The retained original-shape experiment defaults to one step, 32 channel terms
per packet, two packets and 256 threads per block. The follow-up used seed 20261026
on gh200-node with the same convolution cubin and pinned Torch modes. All three
runs passed full, partial and zero activity checks, graph replay, post-timing
checks, the producer envelope and the pinned eager comparison. The one-step
tail differed from the ordered source by at most `5.9605e-8`, within its
`9.2994e-6` allowance. The compact one-step model independently matched
5,824 words bitwise and 320 NaN classes per variant, with inputs, inactive
words and guards preserved.

| Tail schedule | Threads per block | Tail (ms) | KCert graph (ms) | Compiled Torch graph (ms) |
| --- | ---: | ---: | ---: | ---: |
| Ordered, repeated control | 128 | 0.485632 | 1.623232 | 1.017760 |
| Online, one step | 128 | 0.532304 | 1.666320 | 1.015920 |
| Online, one step | 256 | 0.460272 | 1.599776 | 1.017392 |

The 256-thread schedule reduced the tail median by 5.22% and the full graph
median by 1.45% against the immediately repeated ordered control. Both
one-step kernels used 80 registers per thread and had zero stack, local
memory and shared memory allocation for the tail. Tuning receipt

```sh
python3 -B test/native/check_persistent_channel_softmax.py --output "$OUT/channel-softmax-tail"
python3 -B test/native/check_persistent_channel_softmax.py --model --tree 1 32 2 \
  --output "$OUT/channel-softmax-one-step-model"
python3 -B -m bench.problems.kernelbench_l2_49.experiment_online --full-checks --graph-timing \
  --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/channel-softmax-original"
python3 -B -m bench.problems.kernelbench_l2_49.experiment_online --retained-online --full-checks --graph-timing \
  --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/channel-softmax-retained"
```
