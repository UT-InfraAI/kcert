# Ordered FP32 implicit-GEMM convolution

`contraction.ordered_fp32_conv/v1` maps a strict FP32 2D or 3D convolution source exactly. Native emission for the handle it produces selects a shared/register-tiled CUDA-core implicit-GEMM kernel. That kernel is proved to publish the source's own word at every active output.

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='exact')
c.apply(c.propose('contraction.ordered_fp32_conv', [], integers=[BM, BN, BK, WM, WN, LM, blocks]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

## Source form

The source is what the standard-convolution generator prints with `rounded=False` (`bench/problems/kernelbench_conv_standard/workload.py`). It has unit stride and dilation, no padding and no bias. `rows` is a caller scalar; every other bound is a constant:

```text
for r < rows { batch = r / OC; channel = r % OC; base = batch*IC*PLANE; wbase = channel*TERMS; obase = r*OP;
  for p < OP {
    sum = for t < TERMS iter_args(acc = +0.0) {
      ic = t / TAPS; tap = t % TAPS; row = ic*PLANE;
      (window: kernel and output coordinates of tap and p, row-major; column = input offset)
      x = input[base + row + column]; w = weight[wbase + t];
      next = fma(w, x, acc) }
    output[obase + p] = sum } }
```

`analyses/ordered_conv/ConvSourceTemplate.v` checks every instruction:
- the 2D window has 11 instructions and the 3D window 18, matching the TF32 convolution template;
- the body then ends with the two loads and `math.fma %w, %x, %acc`.

The TF32-faithful source (operand rounding graph), padded, strided, dilated, biased and 1D sources are refused.

## Machine

`spec/machine/OrderedTileConv.v` defines the machine as the [ordered tiled GEMM machine](ORDERED_TILE_GEMM.md), for `rows x OP` outputs and `K = TERMS`, over two operands:
- **A is the weight**, read as a batched A with zero batch stride: row `r` reads `w[(r mod OC)*TERMS + k]`.
- **B is the implicit im2col operand `oc_im2col`**: the B word of row `r`, term `k` and column `p` is the input word `x[input(r/OC, p, k)]`.

A tile's rows lie in one batch, because `BM` divides `OC` and the row capacity. So every staged B word is an input word of that batch. `analyses/ordered_conv/ConvMachine.v` proves `oc_gemm_chain`: the machine's chain is the convolution chain `oc_chain` at every output. The GEMM geometry and run theorems then apply unchanged.

## Kernel

`emit/OrderedTileConvPrinter.v` prints the GEMM kernel's text for the instance. That covers the double-buffered staging, the register pipeline, the fragments, the steps, the tail and the guarded stores. Only three things change:

- **B fetch.** The B word of K position `k` and tile column `c` is fetched at `x[(rowb/OC)*IC*PLANE + koff(k) + poff(c)]`.
  - `poff` is computed once per staged column strip.
  - `koff(k) = ic*PLANE + kd*H*W + kh*W + kw` is read from a workgroup table of `TERMS` I32 words. Every block fills the table once, and a barrier publishes it.
- **K count.** The K count is the constant `TERMS`. The partial last window is fetched with the GEMM kernel's per-word guards `k < TERMS`.
- **Selection.** Selection requires the checked recipe of the immutable original.
  - It also requires a no-alias output, the stage's own launch and a valid GEMM tile.
  - The views must fit: the weight is `OC*TERMS` words, the input `ceil(Rc/OC)` batches of `IC*PLANE` words, and the output `Rc*OP` words.
  - Every term offset must be below `2^31`, and every source index below `2^62`.

GEMM handles and their emissions are unchanged. The public API routes only handles of this pass to the conv selection, which falls back to the tiled GEMM selection and then to the existing native emission.

## Proof

`core/OrderedTileConvRefinement.v` proves `source_api_ordered_tile_conv_refinement` from the public session admission. For every caller the contract accepts:
- the source bytes are the chain `oc_chain` at every active output, and nothing else changes;
- the conv machine has a finished run;
- every maximal run is finished and publishes each active output's source word exactly once, and nothing else.

The source side is in `analyses/ordered_conv/ConvSource{Template,Facts,Iteration,Event,Kernel}.v`, mirroring the TF32 window lemmas without the rounding graph.

There is no device or numerical premise, because each step is the source's own FP32 FMA. The strict audit closes all 121 new declarations with zero axioms. As for the GEMM kernel, the correspondence between the printed MLIR and the machine is part of the native printer and backend boundary ([trust boundaries](SOURCE_REFINEMENT_MODEL.md)).

## Checks

```bash
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_ordered_tile_conv_source_api.py
CUDA_VISIBLE_DEVICES= python3 bench/problems/kernelbench_conv_fp32/run.py --output OUT/checks
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_fp32/native_small.py --output OUT/native
```

The original-shape results for KernelBench L1-054 and L1-059 are in [the package](../bench/problems/kernelbench_conv_fp32/README.md).

## Grouped, strided, padded transposed sources by output phases

With the 5-integer request `[MB, C, TR, NT, grid]`, the same pass maps the strict FP32 gather form of a transposed convolution (`bench/problems/kernelbench_conv_transpose_common/workload.py` with `rounded=False`). The source may have groups, a stride on every axis it has, padding, output padding and dilation, in 1D, 2D or 3D:

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='exact')
c.apply(c.propose('contraction.ordered_fp32_conv', [], integers=[MB, C, TR, NT, grid]))
```

The 7-integer GEMM tile and the 5-integer phase launch are disjoint, so the existing path is unchanged.

### Source form

Output `(b, oc, o)` starts from `+0` and applies `acc = select(inside, fma(w, x, acc), acc)` over the `ICg*TAPS` terms of its group, `ic` outer and the flipped taps inside. `inside` holds when `o + k'*d - P` is a non-negative multiple of the step below `step*L` on every axis. `analyses/ordered_phase/OrderedPhaseTemplate.v` checks every instruction:
- the grouped row prefix (11 instructions: batch, channel, group, group-local channel, the input base `batch*IC*PLANE + group*ICg*PLANE`, the weight base `group*ICg*OCg*TAPS + local*TAPS`, the output base);
- the prefix, window decomposition, phased axes, flag conjunction and offsets of the TF32 phase template (`Tf32PhaseTemplate.v`), over the group shape;
- the strict loads, the flipped weight address, `fma(w, x, acc)` and the `select`.

The ungrouped row prefix (one group) and the TF32-faithful source are refused.

### Machine

`spec/machine/OrderedPhaseConv.v` defines the persistent machine:
- A tile is `MB` output channels inside one group, one batch, one phase class `(rd, rh, rw)`, one phase-domain plane and a `TR x C` rectangle of phase-domain positions.
- Block `bid` of `grid` runs tiles `bid, bid+grid, ...`.
- Every value a tile publishes is the chain of its output over the terms of the output's phase class (the phase term map `tq_phase_terms`), with the same select-guarded step.

`xq_phase_chain_source` proves that this chain is the declared chain over every term, for every value: a term outside the class is absent at the output, and the source skips it.

### Kernel

`emit/OrderedPhaseConvPrinter.v` prints a CUDA-core kernel of `NT` threads per block. Per tile:
- **Table.** The threads fill a workgroup table. For index `e` of the class's terms in source order, it holds the in-batch input offset and the per-axis offsets `c_a = (r_a + k_a*d_a - P_a)/s_a`, and the `MB` weights of the block's channels.
- **Slots.** Thread `tid` owns column `tid mod C` and rows `tid/C + (NT/C)*u` for every channel of the block. It runs the source step over the class's terms in order: the inside test is `q_a + c_a < L_a` (unsigned, in I32) on every axis, and `x` is loaded only at a present term's address (an I32 offset).
- **Stores.** Every active slot of every active row stores its accumulator.

Selection requires:
- the checked recipe of the immutable original, a no-alias output and the stage's own launch (`NT` threads, `grid` blocks);
- `MB` dividing `OC/G`, `C` dividing `NT`, `NT` dividing `C*TR`, and at most 64 accumulators per thread;
- workgroup words within the target's static workgroup limit (48 KiB on the A100), I32 table words, an input view below `2^31` words, view extents that cover the caller bound, and source indices below `2^62`.

With `grid` equal to the tile count, every block runs one tile and the hardware balances the phase classes, whose term counts differ.

### Proof

`core/OrderedPhaseConvRefinement.v` proves `source_api_ordered_phase_conv_refinement` from the public session admission. For every caller the contract accepts:
- the source bytes are `xq_chain` at every active output, and nothing else changes;
- the phase machine has a finished run;
- every maximal run is finished and publishes each active output's source word exactly once, and nothing else.

The source side, in `analyses/ordered_phase/`, reuses the TF32 phase window lemmas (`tq_axis_exec`, `tq_and_exec`, `tq_axis_link`, `tq_ready_of`) and restates the window index and the iteration for the strict body. There is no device or numerical premise, and the strict audit closes every new declaration with zero axioms.

### Checks

```bash
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_ordered_phase_conv_source_api.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/phase_exact_small.py --native --output OUT/small
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_transpose_common/experiment_phase_exact.py --problem 72 --output OUT/72
```

The original-shape results for KernelBench L1-072 are in [its package](../bench/problems/kernelbench_conv_transpose_72/README.md).
