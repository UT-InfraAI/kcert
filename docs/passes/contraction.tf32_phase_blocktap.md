# `contraction.tf32_phase_blocktap`: the block-tap TF32 phase convolution

`contraction.tf32_phase_blocktap` maps the `packed_conv` stage of [`expand.pack_phase_weights`](expand.pack_phase_weights.md) onto A100 TF32 tensor cores.
The emitted kernel keeps an input ring in shared memory and reads one 8-byte packed weight fragment per lane, so each weight word is loaded once per tile.
It has no operand guard and no source fallback: the session's value premises on the input and on the packed weights are hypotheses of its theorem.

| Item | Value |
| --- | --- |
| Request | `s.lower(packed, "contraction.tf32_phase_blocktap", grid=G)` (integers `[grid]`, `0 < grid <= 65535`; empty sites and strings), in an `a100-tf32-mma/v1` session whose caller contract has value premises covering the input and the weights |
| Source | The packed phase template (`tb_check_recipe`, analyses/tf32phase/Tf32PhaseBlockTapRecipe.v): the phase template whose weight address is `tb_pack s ic oc flipped`. Only `expand.pack_phase_weights` produces it. |
| Shape | `tb_printableb` (emit/Tf32PhaseBlockTapPrinter.v): step 2 and dilation 1 on every axis, output twice the input on every axis, `IC % 8 == 0`, `OC % 64 == 0`, input width 16 or 32, cubic kernel, equal padding, at most 3 input offsets per axis, ring within 227 KiB |
| Step | Exact: the existing output-fold mapping with 256-thread blocks (`tf32_phase_blocktap_complete_memory`, forms/tf32_phase_blocktap/Extension.v). The pass refuses a stage that the printer cannot print. |
| Machine | spec/machine/Tf32PhaseBlockTapContraction.v |
| Arithmetic | Per output, `(IC/8) * |taps of its phase|` chained `mma.sync.m16n8k8` from `+0`, with every operand rounded by `tf32-rna/v1`, in block-tap order: channel blocks of 8 outer, the phase's taps in increasing tap index inner |
| Theorem | `source_api_tf32_phase_blocktap_premised_refinement(_at)` (numerics/output/Tf32PhaseBlockTapPremisedRefinement.v): for every caller accepted by the contract and satisfying its premises, the source run writes `tq_source_chain s (tb_weight_view s w) x` at every output, and the machine has a finished run whose every word lies within `tq_output_budget(_at)` of that chain |
| Device premise | `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` (hypotheses, never axioms) |

## The kernel

Per block of 256 threads (8 warps, one n-tile of 8 output channels each):
- A tile is a batch, a block of 64 output channels, an input plane `qd`, and a band of phase-domain rows by every column, in all 8 output phases.
- The band is set by the shape (`tb_band_of`): 4 rows for width 16 or at most two offsets per axis, 2 rows for three offsets per axis.
- An input ring in dynamic shared memory holds the input rows of the band's planes, with zero halo columns. Rows and planes outside the input are zero filled by `cp.async`.
- Each iteration covers `32/W` phase rows (two m-tiles of 16 slots). The rows for two iterations ahead are copied by 16-byte `cp.async`, with two groups in flight.
- For every channel block (a loop) and every input offset (unrolled):
  - each thread reads and rounds the A fragments of both m-tiles from the ring;
  - every phase with a tap at that offset reads its B fragment with one 8-byte load of the packed weights, rounds it, and issues one `mma` per m-tile.
- Phases `(rd, rh, 0)` and `(rd, rh, 1)` are adjacent output columns, so each pair is stored as one 8-byte store. Rows at or above `rows` are not written.
- A block-uniform branch on the native pointers selects 16-byte and 8-byte accesses (aligned input, packed weights and output) or the same loop with word accesses.
- `nvvm.minctasm = 2`: 128 registers, no spills, two blocks per SM.

## Results (A100, conv stage only)

| Task | Shape | Band | Shared memory | Conv | cuDNN reference |
| --- | --- | --- | --- | --- | --- |
| L2_3 | 32 x 32 x 16x32x32, K 3 | 4 | 40960 B | 1.046 ms | 1.63 ms |
| L2_26 | 128 x 32 x 16^3, K 3 | 4 | 43008 B | 0.983 ms | |
| L2_34 | 32 x 32 x 16x32x32, K 4 | 2 | 76800 B | 2.084 ms | |

The printed kernel text is bitwise equal to a block-tap reference on every output (268M per task), and within 7e-4 of FP64.
The pack stage takes 6–8 µs.

## Not covered

- **L2_38.** The convolution reads an internal buffer, the pool output, so the caller premises do not reach it. It keeps its current selection.
- **No loop marker.** The decoder admits only its listed loop attributes (spec/ir/NormalizedStructured.v), so the band is not a pass parameter.
