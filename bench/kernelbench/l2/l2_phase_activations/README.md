# KernelBench Level 2 #2, #5 and #16

**#2 is a win. #5 and #16 reach parity.** All three are certified to proved bounds.
The last two columns compare against the exact real Model using `1e-4 + 1e-4 |exact|`.

| L2 | Seed | Events ms, KDSL / faster | Events speedup | Graph ms, KDSL / faster | Graph speedup | Bound / tol | Real error / tol |
|---|---:|---:|---:|---:|---:|---:|---:|
| 2 | 20261026 | 7.289 / 8.039 | 1.103× | 7.287 / 7.736 | 1.062× | 37.4703 | 2.95427 |
| 2 | 20261154 | 7.273 / 7.891 | 1.085× | 7.282 / 7.729 | 1.061× | 36.7134 | 3.08028 |
| 5 | 20261026 | 9.992 / 9.855 | 0.986× | 9.969 / 9.644 | 0.967× | 27.3968 | 2.10109 |
| 5 | 20261154 | 10.000 / 9.904 | 0.990× | 9.966 / 9.625 | 0.966× | 27.1081 | 2.26393 |
| 16 | 20261026 | 8.620 / 8.444 | 0.980× | 8.631 / 8.325 | 0.965× | 76.5629 | 2.49372 |
| 16 | 20261154 | 8.650 / 8.518 | 0.985× | 8.629 / 8.360 | 0.969× | 77.4222 | 2.46817 |

The ratios use the faster pinned eager or warmed `torch.compile(fullgraph=True)`
baseline in each scope. Both seeds run at the original shapes in separate processes on
physical A100 GPU 1. The matched timing uses two rounds of 20 interleaved samples
with five warmups per round. Parity requires at least 0.95× on both seeds in both
scopes. Every original output passes pinned eager allclose.

## #2 on the aligned #16 pipeline (#531)

#2 has the same ConvTranspose2d geometry as #16: `[128,64,128,128]` to
`[128,64,256,256]`, 3×3, stride 2, padding 1, output padding 1. Its tail is
`+ b0[c]`, `+ bias[c]`, `torch.clamp(0, 1)`, `× 2`, `torch.clamp(0, 1)`, `÷ 2`.
`aligned.spec(problem=2)` reuses #16's stages unchanged: the transpose, the
dual-view pad, the two weight packs, and the two checked row runs at grid 215.
Only the final gather changes. It reads the two phase workspaces and applies
the #2 word chain of the [transposed-convolution package](../l2_tconv/stages.py).
The clamps use torch.clamp's selections, `cmpf ogt low, v -> low` and then
`cmpf ogt v, high -> high`. No pass, printer or compiler request changed, and
the #5 and #16 stage sources are unchanged.

| Stage, seed 20261026 (events, ms) | transpose | pad | packs | row run 0 | row run 1 | gather tail | complete |
|---|---:|---:|---:|---:|---:|---:|---:|
| #2 aligned | 0.687 | 1.104 | 0.060 | 1.262 | 1.658 | 2.656 | 7.289 |
| #2 previous staged phase ([#506](../../../../src/forms/tf32_phase_staged/followup/README.md)) | | | | | | | 10.505 |

The faster baseline is warmed `torch.compile` in both scopes; eager takes
about 23.2 ms. Compared with the staged phase mapping, the complete event time
falls by 31%. The gather tail costs 2.66 ms, against 3.88 ms for #16's Mish
tail. It reads 2 GiB of phase words and writes 2 GiB of output, so it is close
to the A100's bandwidth limit. The old #2 mapping in `kernelbench_l2_tconv`
(`experiment.py --phase-staged --conv-grid 323`) remains available for comparison.

**Label: win, certified to a proved bound (37.5× the tolerance).** The measured
real-Model error is at most 3.08× the tolerance. Every output passes pinned
eager allclose; the maximum absolute difference is 6.6e-7.
[`l2ph2_aligned_original`](../../../../src/policies/kernelbench_l2_phase_activations/ChainPolicy.v) composes the direct TF32 envelope
`tg_published_exact` with `l2ph2_tail`. That lemma carries any convolution
envelope through the two adds, the clamps (`l2t_low_transport`,
`l2t_high_transport`), the scale and the divide. Its bound is the existing
`l2t_bound2` with the direct envelope. The phase/tap reindexing is
`l2ph16_aligned_terms`. The certificate evaluates this bound at all
536,870,912 outputs.

Both original runs check every layout and row-run word, the declared source
budgets, and 96 sampled exact integer checks per contraction. They also check
full, partial and zero activity, inputs, guards, inactive words, poisoned
graph replay and validation after timing. The compact checks for #2 cover
12 modeled callers with fresh replay and 12 native callers. The native callers
pass under plain, memcheck, racecheck and synccheck. Admission accepts 4
original-capacity callers and refuses 8 invalid ones. The timing hosts had
load averages of 6.8 and 8.4. The #2 manifest
and #2 run summaries bind the sources,
compiler build, raw records, construction receipts and logs. The development
screen at seed 20261026 is stored separately as `evidence/screen-2-*`.

## Selected schedules

### #5 paired packed row runs

The selected `experiment.py --problem 5 --paired` schedule replaces the legacy
phase kernel with two checked 128-channel NHWC row runs. It takes the original
`[32,64,256,256]` input to `[32,64,513,513]`. Each row run pairs the two width
residues into its output channels; the two stages cover the height residues.
For output `(2q+h,2p+w)`, the height window reads input `q+k-(1-h)` and tap
`3-h-2k`, for `k=0,1`. The common width window reads input `p+j-1` and tap
`3+w-2j`, for `j=0,1,2`, with `w<=j<=w+1`. The unused endpoint has a +0 weight.
Physical phase outputs are 260×260, and the final gather selects the 513×513
logical output while adding the convolution bias, subtracting the learned
channel parameter and evaluating the existing stable tanh words.

The complete seven-stage operator includes the tiled NCHW-to-NHWC transpose,
two-view padding, two weight packs, two `contraction.tf32_row_packed [215]`
requests and the final gather/activation. Prepared operands have the existing
finite-magnitude value premises, discharged by the finite original inputs and
the checked layouts. There is no new compiler pass. The rectangle row-run
screen took 12.00 ms on graphs; packed tiles reduced it to 9.88 ms in development.
The fresh full confirmations in the table above determine the parity label.
The earlier phase path took 19.05–19.21 ms on graphs.
[Source](paired5.py) · Independent layout traces

[`Paired5Policy.v`](../../../../src/policies/kernelbench_l2_phase_activations/Paired5Policy.v) proves both axis identities and the real
sum reindexing, including the zero endpoints. The same identity applies to
absolute product mass. `l2ph5_aligned_original` composes the existing direct
contraction envelope with the existing bias/subtract/tanh theorem. Both row
runs have 384 terms. The proved bound improves from 31.75× to at most 27.40×
tolerance; measured real-Model error is at most 2.264× tolerance. Every original
output passes pinned eager `allclose(1e-4,1e-4)`. The real-Model bound and the
pinned eager comparison are separate checks.

Each fresh seed checks all 553,779,200 physical phase words against the declared
source budgets, 96 exact integer samples per contraction, every layout and
activation word, all 538,970,112 eager outputs, partial/zero activity, inactive
words, input preservation, guards, poisoned graph replay and post-timing output.
Twelve modeled and twelve native callers pass; the native matrix also passes
memcheck, racecheck and synccheck. Three original-capacity callers are accepted
and six invalid scalar callers are refused. The fresh assumption audit compiles
every reviewed unit without a prior-cache hit, including the nine new numerical
declarations with their exact existing dependencies.
Sealed evidence

```sh
python bench/problems/kernelbench_l2_phase_activations/experiment.py \
  --problem 5 --paired --seed "$seed" --graph-timing \
  --upstream "$pinned_level2" --output "$results"
python bench/problems/kernelbench_l2_phase_activations/small_paired5.py --output "$modeled"
python bench/problems/kernelbench_l2_phase_activations/small_paired5.py --native --output "$native"
```

### Earlier schedules

**Legacy #5** takes `[32,64,256,256]` to `[32,64,513,513]` with a 4×4 transposed
convolution, stride 2, padding 1 and output padding 1. The registered
`contraction.tf32_phase_staged [323]` computes the bias-free convolution in the
original layouts. The exact flat epilogue adds the convolution bias, subtracts
the learned `model.bias` channel tensor, then applies the stable tanh word.
It uses `loop.parallelize` and `loop.vectorize`. [Workload](workload.py)

**#16** takes `[128,64,128,128]` to `[128,64,256,256]` with a 3×3 transposed
convolution, stride 2, padding 1 and output padding 1. The selected aligned
pipeline transposes the original input to NHWC, then pads the bottom and right
with +0 in both input views. It prepares two KRSC weight views. Each view pairs
the two width residues into 128 output channels. One checked row-run TF32
convolution computes the even-height phase using a 1×2 window, and the other
computes the odd-height phase using a 2×2 window. Both row runs use grid 215.
The final exact gather reads
the two phase workspaces, adds the convolution bias, applies Mish, adds 0.5,
clamps to `[-1,1]`, and multiplies by 2. The epilogues use the declared
`fp32-exp-approx/v1` and, for Mish, `fp32-log1p-approx/v1` words.
[Aligned workload](aligned.py)

The transpose uses the existing two-integer `contraction.ordered_fp32_conv`
request. The shared padding, weight packs and final gather use the existing
flat mappings with 128-thread blocks and a four-word vector epilogue. The pad
writes both declared row-run input views in one stage.
The row-run value premises hold on the finite original input and weights, and
the layout stages preserve those magnitudes. Both schedules use existing registered passes.

## Schedule comparisons

| Screen schedule | Events ms, KDSL / faster | Graph ms, KDSL / faster |
|---|---:|---:|
| #5 legacy phase, grid 323 | 18.884 / 9.626 | 19.096 / 9.335 |
| #5 staged phase, grid 323 | 18.545 / 9.577 | 18.669 / 9.335 |
| #16 legacy phase, grid 323 | 13.127 / 8.359 | 13.260 / 7.900 |
| #16 staged phase, grid 323 | 11.494 / 8.369 | 11.466 / 8.066 |
| #16 aligned, grid 323 / block 256 | 8.679 / 8.303 | 8.618 / 8.117 |
| #16 aligned, grid 215 / block 128 | 8.536 / 8.352 | 8.399 / 8.168 |

The aligned #16 selection reduces complete event time by 25.7% compared with
the staged phase screen. The earlier two-row-run probes take 8.604 / 7.662 ms
for #5 with odd / aligned output widths and 8.064 / 3.079 ms for #16. Those
separate phase probes left insufficient room for #5's tanh epilogue. The
selected paired packed #5 mapping above replaces that earlier staged selection.


The legacy and staged screens use the same original shape, inputs and grid 323.
Their full/partial/zero callers, poisoned replay, output checks against pinned
eager, and post-timing checks pass. The independent numerical checks below
apply to the final selected schedules. The separate row-run probes measure two
resident convolutions with the layout and tail outside the timing scope.
Every reconstructed original output passes pinned eager in these probes.
Probe

## Numerical proof and validation

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_phase_activations/ChainPolicy.v) proves the scatter/gather coordinate and
channel address identities. `l2ph5_original` carries the phase convolution
envelope through both biases and tanh. `l2ph16_aligned_terms` gives the exact
phase and tap reindexing with the zero width slot. The existing NHWC/KRSC
term exchange handles the channel-innermost order. `l2ph16_aligned_original`
composes the direct TF32 envelope through the convolution bias, Mish,
addition, Hardtanh and scaling. Numerical certification uses the checked
finite operand and operation premises and compares against the exact real
Models. The comparison with pinned eager uses its observed cuDNN TF32 path.

The original runner checks every active convolution word
against the declared ordered TF32 source budget. It samples 96 additional
exact integer checks for #5 and 96 per aligned #16 contraction. It checks
every layout word and the independent activation trace on the published
convolution words, then evaluates the real bound at every original output.
It compares the original cuDNN convolution with TF32 on and off on the same
resident input. Both seeds include full, partial and zero activity, all input
and parameter words, both guards, inactive words, poisoned graph replay and
full validation after timing. Original validation

The compact checks compare complete modeled caller bytes with the
ordered original sources and independently check every active word. The two
modeled pipelines replay in fresh processes. The 24 modeled callers exercise
uniform, zero, rounding and special values at full, partial and zero activity.
Native callers check the exact integer budgets, independent layout and
activation words, inactive words, inputs, and both guards. The staged #5
fixtures include ordered fallback. The aligned #16 native fixtures exercise
finite edge cases within the row-run premises. Both compact native matrices
run in plain, memcheck, racecheck and synccheck modes.

The original-capacity checks accept 8 callers and refuse 15 scalar, alignment,
or alias violations. The final audit covers all 3,149 numerical declarations
with their exact reviewed dependency sets, including 24 new declarations.
The strict and division audits confirm 16,855 and 10 closed results, and the
hardware audit checks 62 exact dependency sets. The extraction allow-list,
layer check, admitted-statement check, and 50 local Level 2 tests pass.

The evidence manifest binds upstream, proof,
compiler, source and contract hashes to the emitted stages, fresh replays,
native receipts and the raw validation and timing records.
Original run summaries

The source hashes in the manifest refer to the validated benchmark snapshot
at `21c9299f476a9a42886cfb5157fc01db1403e81c`. Integration with current
main adds the #27 entries to the two assumption registries and reruns the
combined audit. The benchmark sources and recorded run receipts retain
their original hashes.

## Reproduce

Fetch the original Models at revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1` into `UPSTREAM`.
The runner verifies the pinned SHA-256 table.
Use the pinned toolchain and CUDA/PyTorch environment.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE="$PWD/OUT/compiler/public-native/source_core"
export CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=8
for problem in 2 5 16; do
  for seed in 20261026 20261154; do
    python -I -B bench/problems/kernelbench_l2_phase_activations/experiment.py --problem "$problem" \
      --upstream UPSTREAM --output OUT/original --label "original-$problem-$seed" --seed "$seed" --graph-timing
  done
  python -I -B bench/problems/kernelbench_l2_phase_activations/small.py --problem "$problem" --output "OUT/modeled-$problem"
  python -I -B bench/problems/kernelbench_l2_phase_activations/small.py --problem "$problem" --output "OUT/callers-$problem" --callers
  python -I -B bench/problems/kernelbench_l2_phase_activations/small.py --problem "$problem" --output "OUT/native-$problem" --native
  for tool in memcheck racecheck synccheck; do
    compute-sanitizer --tool "$tool" --launch-timeout 120 --target-processes application-only --error-exitcode 86 \
      python -I -B bench/problems/kernelbench_l2_phase_activations/small.py --problem "$problem" --native \
      --reuse-native "OUT/native-$problem" --output "OUT/$tool-$problem"
  done
done
```

The #2 sanitizer runs used `--launch-timeout 1800`, because fixture
construction under host load can exceed 120 seconds before CUDA starts.
The pinned #2 file is also in kernelbench_l2_tconv/upstream.


### Predicated paired #5 (GH200)

The opt-in `experiment_interleave.py --problem 5 --predicated` route feeds the
NHWC transpose directly to both paired contractions. Symmetric convolution
padding supplies the boundary predicates. The weight packs insert one leading
zero width tap and one leading zero height tap for the odd-height phase. The
resulting 257 × 257 and 256 × 257 phase planes cover the compact 513 × 513
output at the original shape. Bias, subtraction and the signed hardware tanh
run in the paired stores.

The printer places the two accumulator width residues in adjacent shared words.
Adjacent lanes publish consecutive NCHW columns. The last even column has one
live residue. The existing interleave relation supplies the per-output TF32
budget and hardware-word premise. In [Paired5Policy.v](../../../../src/policies/kernelbench_l2_phase_activations/Paired5Policy.v),
`l2p5_predicated_terms_equal` proves the exact contraction identity for products
and absolute product masses, `l2p5_predicated_coordinates` relates the live taps
to the transposed-convolution coordinates, and `l2p5_scratch_mma_to_store` proves
the shared address correspondence.

Run the GH200 manifest with the standard L2 window
runner after building the public compiler. It compares this route at grid 264
with the w80 paired control and each run's same-process `torch.compile` at
seeds 20261026 and 20261154.

```sh
KCERT_L2_MANIFEST="$PWD/bench/problems/kernelbench_l2_phase_activations/gh200_predicated_runs.txt" \
  bash study/compiler_requests/h100-pcie-l2/run_l2.sh vista-gh200 "$OUT" w0-p5-predicated
```

#### Splitting the predicated route

On GH200 the predicated route saved the 2.22 ms of `pad` and `out`, but its
paired convolutions took 3.19 ms more (6.52 ms against 5.50 ms). Compile-only
`sm_90a` builds at the original shape show three costs:

| per thread, aligned path | control | paired pair0 / pair1 | shifted | padded fused |
|---|---|---|---|---|
| 16-term chunks per tile | 24 | 32 / 48 | 24 | 24 |
| SASS per chunk (64 HMMA per warp) | 245 | 292 / 290 | 292 | 242 |
| store-loop SASS per tile (128 words) | vector stores | 46–50 per word | vector stores | 46–50 per word |

- **Zero taps.** The symmetric windows add a zero width tap, and a zero row
  for the odd phase, so the row runs do 1.33× and 2× the control's MMA work.
- **Predicated copies.** Each chunk adds 16 `ISETP`, 8 `SEL` and the address
  arithmetic of four bounds-checked copies: 19% more instructions per chunk.
  Packed tiles have no interior shortcut, so every chunk pays this.
- **Fused tanh store.** Each word costs 46–50 instructions: one shared load,
  two parameter loads, the tanh and a 4-byte store. That is about 6,100
  instructions per tile, more than the control's whole MMA loop. A warp's 32
  stores cover 128 consecutive bytes (four full sectors, plus one at a row
  break). The cost is instruction count, not sector use.

The manifest step `wNN-p5b` times each change separately at both pinned seeds,
with per-stage medians:

- `experiment.py --paired --predicated-reads`: the paired windows and the
  unfused `out` pass. Their odd plane width (257) also gives one-word `y`
  stores.
- `experiment.py --paired --predicated-reads --shifted-windows`: the
  control's 2×3 windows and packs over the unpadded input, with padding
  (1, 3). The `out` pass reads each plane two columns, and for the odd phase
  one row, further on. There are no zero taps, and the 257×260 planes keep
  four-word stores. `l2p5_shifted_coordinates` proves the tap coordinates,
  so `l2p5_paired_terms` applies unchanged.
- `experiment_interleave.py --padded-fused`: the padded views at 257×257
  planes. This selects the coalesced fused store with no predicates.
