# KernelBench Level 2 #36 and #93

Both workloads use ordinary scalar loop passes and four checked TF32 NHWC row-run contractions. The selected schedules gather padded NHWC views directly from the NCHW input. The measured operator includes the input layout, zero padding, weight packing, contractions and activation or reduction tail.

| Problem | Pinned input | Pinned Model |
|---|---|---|
| #36 | `[16,64,128,128]` | ConvTranspose2d 64→128, K3, stride 2, padding 1, output padding 1, convolution bias, channel minimum, height sum, erf GELU, learned `[1,1,1]` bias. Output `[16,1,1,256]`. |
| #93 | `[128,64,64,64]` | ConvTranspose2d 64→128, K4, stride 2, padding 0, convolution bias, add 0.5, elementwise minimum with +0, erf GELU, multiply by 2. Output `[128,128,130,130]`. |

The originals are pinned at KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The runner checks the source digests in the survey manifest and binds the actual convolution and learned bias parameters.

## Layout and source obligations

For a logical output coordinate `2q+r`, #36 gathers original input `q+k` and weight tap `1+r-2k`, with `0 <= k <= r`. Its four direct windows have shapes 1×1, 1×2, 2×1 and 2×2. Each window reads its own bottom/right +0 padded NHWC view, because the checked mixed-pipeline producer rule tracks the last earlier stage binding each argument. A flat stage stores only at its loop index, so one stage can write only views of one shape. Phases 0 and 2 therefore read a 129×128 view and phases 1 and 3 a 129×129 view. One gather writes each pair. Phases 0 and 1 publish one extra output row, which the minimum never reads; every phase keeps output width 128. Phases 1 and 2 share one weight pack. The fused channel-minimum source reads each phase at its own plane and row width, selects the appropriate phase word, adds the channel bias and preserves the first minimum in channel order. The height fold adds those minima in increasing height order starting at +0. GELU uses the declared `fp32-erf-approx/v1`, followed by the learned scalar add.

In the original aligned #93 schedule, the physical input starts with a top and left +0 border. The direct window gathers padded input `q+k` and tap `2+r-2k`, with `0 <= k < 2`. Each phase has a physical 68×68 output and 65×65 live outputs. The last stage gathers the four phases, adds the channel bias and 0.5, selects the pointwise minimum with +0, evaluates GELU, and multiplies by 2. The output count refers to the original NCHW shape. Padding writes four distinct input views because the checked mixed-pipeline producer rule tracks the last earlier stage binding each argument.

The layout proof establishes the phase-axis correspondence and equality of real sums after the channel and tap reordering. The transposed scatter products use the same equality for absolute-product mass. The composition theorems carry the published contraction budgets through all biases, minima, ordered sum, GELU and final scale or add. [AlignedPolicy.v](../../../../src/policies/kernelbench_l2_phase_gelu/AlignedPolicy.v), [ChainPolicy.v](../../../../src/policies/kernelbench_l2_phase_gelu/ChainPolicy.v)

The aligned contractions have the registered finite, magnitude and A100 conformance premises. Independent layout and integer word checks connect the source operands and outputs to these premises. Compact #93 native fixtures use the existing generic exact transpose mapping for their sub-tile shapes. All compact fixtures retain the four checked row-run contractions.

The #36 certificate also evaluates the conditional saturated-tail theorem. If the declared GELU word is zero and the exact reduced sum is at most −6, the real-Model output error is at most the absolute exact sum divided by 67,108,864. The schedule evaluates the full chain for every caller.

## Original A100 results before the follow-ups

| Problem | Seed | Event ms, aligned / eager / compile | Graph ms, aligned / eager / compile | Events | Graph |
|---|---:|---:|---:|---:|---:|
| #36 | 20261026 | 1.467 / 2.744 / 1.444 | 1.445 / 2.686 / 1.328 | 0.984× | 0.919× |
| #36 | 20261154 | 1.470 / 2.800 / 1.598 | 1.447 / 2.696 / 1.334 | 1.087× | 0.922× |
| #93 | 20261026 | 5.226 / 10.644 / 3.894 | 5.195 / unavailable / 3.634 | 0.745× | 0.700× |
| #93 | 20261154 | 5.200 / 10.592 / 3.848 | 5.180 / unavailable / 3.627 | 0.740× | 0.700× |

| Problem | Performance | Numerical | Largest bound / tolerance | Largest measured real error / tolerance |
|---|---|---|---:|---:|
| #36 | below baseline (events parity, graph below) | certified to evaluator tolerance | 0.00668568× | 0× |
| #93 | below baseline | certified to proved bound | 51.292× | 0.932453× |

The selected grid is 215 with block size 128 and vector width 4 for the flat layout and tail stages.
The sealed proof audit passed for 3,197 numerical declarations. All 24 modeled cases and 24 native cases per mode passed. Admission accepted 8 valid callers and refused 24 invalid callers.

## #36 shared-input follow-up

The selected #36 follow-up uses `--aligned --shared-inputs --grid 215 --block 128`.
Phases 0 and 2 share `x0`, and phases 1 and 3 share `x1`. Each gather writes one
view instead of two. The four convolution sources, their weight packing,
published budgets, and the complete reduction/GELU chain are unchanged.

The mixed-pipeline checker now records only the published output of an admitted
budget recipe in its producer history. Read-only input and weight uses preserve
an earlier exact producer. Budget writes still invalidate it, and a budget stage
cannot be named as an exact producer. Exact stages retain their existing
conservative binding history. The new bookkeeping lemmas are in
`core/MixedSourcePipeline.v`; stage relations and output frame theorems are
unchanged. Public tests cover shared caller input, shared exact weight producers,
overwritten inputs, incorrect declarations and output/input aliasing.

| Seed | Event ms, shared / eager / compile | Graph ms, shared / eager / compile | Events | Graph |
|---:|---:|---:|---:|---:|
| 20261026 | 1.371136 / 2.747904 / 1.444864 | 1.350656 / 2.675712 / 1.324032 | 1.053772× | 0.980288× |
| 20261154 | 1.369088 / 2.728960 / 1.430016 | 1.348608 / 2.666496 / 1.312256 | 1.044503× | 0.973045× |

Both seeds and scopes reach parity. Every one of the 4,096 original outputs is
bitwise equal to pinned eager. The largest proved real-Model bound is
0.006686× the evaluator tolerance. The existing numerical theorems retain their
explicit A100 instruction hypothesis and its known subnormal limitation (#588).
No arithmetic profile, device hypothesis, reference or tolerance changed.

Full confirmations include all workspace/source-budget words, 96 exact integer
samples per phase, full/partial/zero activities, inactive bytes, input preservation,
guards, poisoned graph replay and post-timing checks. Twelve compact modeled
cases and twelve compact native cases pass; caller admission accepts four valid
cases and refuses fourteen invalid cases. Memcheck, racecheck and synccheck pass
all three activities. The fresh audit verifies 17,413 strict declarations with no
axioms, 3,526 numerical declarations with their reviewed dependencies, and the
unchanged 65 hardware dependency sets. The historical corpus retains 761 identical
stage emissions and 23 identical refusals across 166 configurations.

The exact compiler, two original confirmations, native/replay artifacts, source
snapshots and validation logs are retained in approximately 4.2 MB of lossless
compressed evidence. Manifest.

```sh
python -I -B bench/problems/kernelbench_l2_phase_gelu/experiment.py \
  --problem 36 --aligned --shared-inputs --grid 215 --block 128 \
  --seed "$seed" --upstream "$pinned_level2" --output "$results" --graph-timing
```

Add `--shared-inputs` to the compact modeled/native/caller commands below to
exercise this selection. The ordinary `--aligned` option preserves the preceding
four-input-view source.

## #93 direct packed follow-up

The direct gather writes one shared 66×67 padded NHWC input. The four packed row
runs publish 65×66 phase planes, with 65×65 live positions and a spare column for
aligned two-word stores. The tiled tail owns one full NCHW plane per row and
loads the single phase selected by the two output coordinate parities. Its
arithmetic follows the original bias, add, minimum, erf GELU and scale order.

| Seed | Event ms, direct / eager / compile | Graph ms, direct / compile | Events | Graph |
|---:|---:|---:|---:|---:|
| 20261026 | 3.803648 / 10.618880 / 3.891200 | 3.781120 / 3.628544 | 1.023018× | 0.959648× |
| 20261154 | 3.800064 / 10.621440 / 3.896320 | 3.779072 / 3.622912 | 1.025330× | 0.958678× |

Both original seeds reach parity on the A100 80GB PCIe. Each confirmation checks
all 276,889,600 outputs against pinned eager and the existing conditional
real-Model bound. The largest observed real error is 0.02368× its proved bound.
The full runs check all layout and contraction words, 96 integer samples per
phase, full/partial/zero activity, guards, graph replay and post-timing output.
The exact input and weight hashes were replayed to verify that TF32 rounding
produces zero subnormal operands. The A100 instruction-conformance premise of
the existing proof still applies (#588).

Twelve compact modeled cases and twelve native cases passed. The sanitizer
runs cover the same compact families and activities. The evidence includes
exact-source and emitted-code equality on the integrated compiler and references
the measured compiler already archived with #36. Manifest

```sh
python -I -B bench/problems/kernelbench_l2_phase_gelu/experiment.py \
  --problem 93 --aligned --direct --trimmed --phase-align 2 --grid 216 --block 128 \
  --tail tiled --tail-unroll 4 --conditional-load --graph-timing \
  --seed "$seed" --upstream "$pinned_level2" --output "$results"
```

## #36 stage merge (#530)

The #36 rows above were rebuilt with two input gathers and three weight packs. Before #530, #36 ran a transpose, three pad stages and four packs, and measured 1.520 / 1.518 ms graph (0.869× / 0.865×). The #93 sources, contracts and schedules are byte-identical, so its confirmations are unchanged. Its compact modeled and caller checks were rerun.

| #36 stage, seed 20261026 | Event ms |
|---|---:|
| gather 0+2, gather 1+3 | 0.165, 0.165 |
| packs 0, 1+2, 3 | 0.026, 0.025, 0.025 |
| row runs 0, 1, 2, 3 | 0.163, 0.178, 0.174, 0.242 |
| channel minimum | 0.375 |
| height sum, GELU and bias | 0.039, 0.026 |

The gathers replace 0.098 ms of transpose and 0.349 ms of pads, and move about 406 MB at 1.23 TB/s. A single gather of four 129×129 views gave phases 0 and 2 an output width of 129. That doubled their time and made the screen 1.675 ms graph. One stage writing the three earlier pad views was refused, because the pad stage bound the NHWC view after phase 0's producer.

Graph parity needs about 1.40 ms (1.33 ms / 0.95). Timed one launch at a time, the three large kinds of stage already take 1.45 ms, about the whole 1.445 ms graph replay: the contractions 0.76 ms, the channel minimum 0.375 ms at 1.43 TB/s, and the gathers 0.33 ms. The small stages cost almost nothing under graph replay: a fused height-sum, GELU and bias fold measured 1.443 ms graph against 1.437 ms split, so it was not kept. Block 256 slowed the gathers to 0.179 ms each. Parity therefore needs the large stages to get faster. Two routes would do it: the channel minimum fused into the contraction epilogue, which needs new proof work, or a layout pass that gathers near peak bandwidth. The development screens are under the `pad530-` labels in the schedule screens.

The event comparator uses the faster measured pinned eager or compiled baseline. #36 uses both pinned graph baselines. The unchanged #93 eager Model makes an unpinned CPU-to-CUDA scalar copy inside its forward, which CUDA graph capture rejects. Its graph comparator uses the pinned compiled baseline. The two capture failures are preserved with the raw schedule screens.

Legacy and staged TF32 phase schedules were screened at matched grids. Both were slower than the selected full aligned schedules. The contraction-only row-run probes timed prepared operands and are kept separate from the complete operator results. The alternative aligned grid/reduction configurations were screened with the same original output, activity and replay checks.

## Reproduction

Use a source-bound compiler from the checked revision, the pinned original source directory, and the A100 device. Every GPU runner takes the common timing lock. Run the complete original command for each problem and seed.

```sh
python -I -B bench/problems/kernelbench_l2_phase_gelu/experiment.py \
  --problem "$problem" --aligned --grid 215 --block 128 \
  --seed "$seed" --upstream "$pinned_level2" --output "$results" --graph-timing
```

The recorded seeds are 20261026 and 20261154. Original runs check all active layout and output words, every source-budget word, exact integer samples, all inactive and guard bytes, and pinned eager outputs. Checks cover full, partial, zero, poisoned graph replay and post-timing output. The proof certificate evaluates the real-Model bound over every original output.

`small.py --aligned --problem "$problem" --output "$results"` runs the compact modeled candidate and ordered sources and compares complete caller bytes plus the independent trace. Add `--native` for compact native checks or `--callers` for original-capacity caller admission. Native sanitizer runs use `--native --reuse-native "$native_results"` with memcheck, racecheck and synccheck. The compact inputs cover uniform, zero, TF32 rounding boundaries and finite exceptional FP32 words.

The evidence records the exact compiler and source hashes, fixtures, build and replay receipts, and checks. Manifest, original confirmations, schedule screens

The integration proof and audit ran on main `829e34c68ef7`. The audit verified 3,275 numerical declarations. The manifest preserves the measured compiler and sealed source hashes separately from the integrated source hashes.
