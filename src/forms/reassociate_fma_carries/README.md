# Reassociated FP32 FMA carries

`floating.reassociate_fma_carries/v1` takes a simple serial FP32 FMA fold and
rewrites it into `P` interleaved lane carries joined by a fixed balanced tree.
The fold has one accumulator per output row, and its blocks and sub-blocks run
in natural order. This is a numerical pass: the candidate is not bit-exact
against the serial source. Instead, every output is proved within the
per-output budget of policy `fp32-reassociated-fma/v1`.

```python
compiler = Compiler(source, contract, witness, numerical_policy="fp32-reassociated-fma/v1", ...)
compiler.apply(compiler.propose("floating.reassociate_fma_carries", [root, outer, row], integers=[32]))
```

## Request

- **Sites:** `[root; outer; row]` select the fold. They are the operation
  indexes in the kernel body, the outer loop body and the row loop body.
- **Integer:** `lanes`, a power of two from 2 to 1024.

The candidate is generated from the immutable original
([Rewrite.v](Rewrite.v)) and re-admitted under the original caller contract.
It is accepted only when [Refinement.v](Refinement.v) certifies it: the
decoded body must have the candidate shape over the original
([CandidateSyntax.v](CandidateSyntax.v)), and the kernel certificate must
check every static fact ([KernelCertificate.v](KernelCertificate.v),
[TileCertificate.v](TileCertificate.v)).

The step needs an exact current history, like every initial numerical step.
The exact passes `loop.distribute_carries`, `gpu.coalesce_workgroups`,
`loop.unroll_hint` and `floating.ordered_shared_tree` compose after it.
For an example, see `compile_reassociated` in
reassociated.py.

## Accepted source

The source is `render_fma_source` in [Syntax.v](Syntax.v):

- a root prefix, then an outer void loop and a row void loop;
- a row setup, then the fold;
- the fold is a block loop with an FP32 carry starting at `+0`. Each block
  runs a block prefix, then a sub-block loop whose body is a term prefix
  followed by `next = math.fma(a, b, acc)`;
- a row post, then an FP32 store of the fold result.

[Provenance.v](Provenance.v) checks the operands:

- `a` is an FP32 `mulf` of two `extf` FP16 values;
- `b` is the `sitofp` of an i32.

All loop bounds of the fold are root constants. The term count of an output
must be at most 2304, and the caller contract must separate every input view
from the output view.

## Candidate

The candidate keeps every instruction of the original except the fold.

- **Root constants**, inserted before the outer loop: the tile count, the width
  `32P`, `32`, and the lane offsets.
- **Tile loop**, replacing the fold, with one carry per lane. Lane `j` of tile
  `t` reads block `t*P+j` when that block exists and runs a renamed copy of the
  block body; otherwise it keeps its carry.
- **Join:** a balanced XOR tree of FP32 additions over the lane carries. Its
  root binds the original fold result.

## Budget

For the output's terms `(a_i, b_i)`, let `n` be the term count and `T` the sum
of `|a_i*b_i|` in units of `2^-298`. When every operand is finite, the limit,
in output units of `2^-149`, is:

```
reassociated_fma_output_budget n T =
  ceil((accumulation_error_budget n 2^24 2^148 T +
        accumulation_error_budget (2n-1) 2^24 2^148 T) / 2^149)
```

It is defined in [NumericalProfiles.v](../../spec/problem/NumericalProfiles.v).
The serial chain has `n` roundings and the candidate at most `2n-1` (lane FMAs
plus tree additions). The `2^148` noise covers subnormal results.

When some operand is not finite, the budget is 0. The proof then shows that
both outputs have the same class:

- finite results are compared bit-exactly;
- an infinity keeps its sign;
- a NaN is compared only by class, not by payload or sign
  (`reassociated_fma_nan_class_only` and `reassociated_fma_nonfinite_equiv` in
  [ReassociatedFmaChains.v](../../analyses/numerics/ReassociatedFmaChains.v)).

The Python mirror is `reassociated_fma_budget` in
[dot_contract.py](../../../runtime/numerics/dot_contract.py).

## Proof

| Step | Theorem | File |
| --- | --- | --- |
| Word-level budget | `reassociated_fma_chains_budget` | [ReassociatedFmaChains.v](../../analyses/numerics/ReassociatedFmaChains.v) |
| Lane decomposition | `reassociated_bindings_budget` | [BindingBudget.v](BindingBudget.v) |
| Lane loop | `tile_loop_run` | [LaneRun.v](LaneRun.v) |
| Join tree | `join_tree_execution` | [TreeSemantics.v](TreeSemantics.v) |
| One row | `row_step` | [RowSimulation.v](RowSimulation.v) |
| Whole kernel | `kernel_step` | [KernelSimulation.v](KernelSimulation.v) |
| Certificate to kernel | `certified_kernel_relation` | [KernelRelation.v](KernelRelation.v) |
| Stage refinement | `reassociated_fma_refines` | [FmaRefinement.v](FmaRefinement.v) |

The per-slot budget comes from the immutable original through an executable
observer ([Observer.v](Observer.v), [Context.v](Context.v)). The observer
records each output's FMA operands in source order. The simulation shows that
the observer sees the operands that both programs actually read.

## Measured on Bonsai GEMV

Both shapes use P=32 and the full exact chain: `loop.distribute_carries`,
`gpu.coalesce_workgroups`, `loop.unroll_hint`, `floating.ordered_shared_tree`.
They were compiled with the registered pass and run natively on an A100 80GB
PCIe. The native outputs match the 32-lane oracle bit for bit. The error is
that oracle against the serial `fmaf` oracle, on the fixture inputs
(`study/bonsai-decode-audit/fixture.py`).

| Shape | Terms per output | Outputs within budget | Max abs error | Budget range | Max error / budget |
| --- | --- | --- | --- | --- | --- |
| Q1 2560×2560 | 80 | 2560 / 2560 | 2.15e-6 | 1.18e-4 to 2.76e-4 | 0.0100 |
| Q2 3200×4800 | 100 | 4800 / 4800 | 3.81e-6 | 2.46e-4 to 5.06e-4 | 0.0106 |
