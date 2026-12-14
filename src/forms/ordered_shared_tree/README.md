# Exact ordered FP32 shared-tree join

`floating.ordered_shared_tree/v1` replaces a checked post-publication leader join
with a cooperative join in the first physical warp. Apply it after carry
distribution, interleaving, arithmetic macros, lookup and loop hints:

```python
compiler.apply(compiler.propose('floating.ordered_shared_tree', []))
```

The pass takes no caller-supplied tree, addresses, mask or arithmetic facts. It
requires an owned complete launch on `sm_80` with Index64 and checks the actual
block dimensions. Legacy stages refuse it.

The matcher derives the workspace, row, group size, predicates and addition DAG
from the current normalized source. It requires a root publication barrier,
five scalar guard operations, the leader conditional, `W` canonical shared FP32
reads, `W - 1` exact FP32 additions, and the original global output store, with
`W = 32` or `W = 64`. The reads use `lane * stride + row` in an identity-layout
workspace of `W * stride` words; the stride is one literal on every lane. The
supported canonical layouts have 1, 2, 4, 8, 16 or 32 outputs per collective.
A 32-word tree evaluates `log2 groups` levels from shared memory and the rest
with XOR exchanges 16, 8, 4, 2, 1. A 64-word tree evaluates one more shared
level, whose first source stage pairs words 32 apart. Ordinary uncoalesced carry
lowering has a different read recipe; interleave its workgroups before applying
this pass.

Between the barrier and the guards, only scalar arithmetic, constants and GPU
identity queries may run; memory operations refuse. Coarsened participants
(`gpu.coarsen_participants`) run one wrapped copy of the post-barrier phase per
participant, each inside a conditional whose condition is the literal true on
every thread. Each copy must yield the same plan: with coarsening factor `k`
and `G` interleaved outputs, copy `c` joins `G / k` outputs, and physical
thread `p` of warp zero evaluates the tree of row `(p * k + c) mod G`. The
block may be any whole number of warps up to 1024 threads.

The producer executes outside the original leader conditional, after the
publication barrier. All 32 lanes of physical warp zero enter the collective.
For four outputs, each lane loads four published words and evaluates the first
two source tree levels. Full-mask XOR exchanges 16, 8 and 4 finish the tree.
Eight outputs use eight reads per lane and exchanges 16 and 8. The shuffle uses
the NVVM operation with mask `0xffffffff` and clamp 31, retaining LLVM's
convergence semantics. No memory-ordering property is assigned to a shuffle.
The original barrier provides publication ordering.

Only scalar parameters enter the symbolic environment. Actual scalar and GPU
query execution realizes its expressions; checked one-dimensional launch
geometry supplies the thread queries, and block queries agree across lanes.
Symbolic evaluation checks that exactly the first `groups` threads of the
complete block lead, and that the row index and each payload guard are uniform
within every tree group of the 32 consumer lanes. A tree group therefore reads
exactly the words its leader's source reads. Each XOR peer has the same tree
group. Inactive rows skip shared reads
and supply zero registers while all lanes execute the collective. Their
register values cannot affect an active output.

The consumer keeps the original final addition as a fallback and selects the
cooperative value using the original leader condition. This retains every
source binding. Inside the original conditional the fallback is dead and the
backend can remove the original loads and additions. There are no new output
stores. The emitter reconstructs both annotations from the enclosing source;
stale metadata, changed trees or missing/misplaced pairs refuse emission.

The proof modules in [analyses/reduction](../../analyses/reduction) establish:

- Equality of the complete ordered expression trees for arbitrary binary
  operations, preserving every operand order.
- Local progress, complete arrivals, register exchange, single publication and
  bounded completion, reusing the integer subgroup's control and work metric.
- Instantiation with actual rounded FP32 evaluation and correspondence with
  actual decoded source-node runs and their retained bindings.
- Transfer of successful canonical FP32 shared loads between workgroup lanes,
  framing of shared memory across global output stores, and read bounds.
- Symbolic normalization and actual scalar evaluation of root expressions,
  row-uniform guards, and isolation of arbitrary inactive-row partials.

No associativity, commutativity or numerical budget is used. The FP32 add
primitive and NVVM shuffle retain the existing pinned hardware correspondence
boundary.

[Formal source regressions](../../../test/ir/OrderedSharedTreeRegression.v) include
all six layouts, divergent guards, incorrect rows, reversed operands, wrong
block layouts and stale annotations.
Public API checks
use independent FP32 AWQ and Bonsai consumers.
Native conformance
checks complete caller bytes, guard regions and zero work on physical GPU1.
Bonsai's runners accept `--ordered-tree` for both formats.

Implementation and validation are tracked in
[issue #245](https://github.com/ut-infraai/kcert/issues/245).

The optional NF4 fixture currently reproduces the separate existing intake
refusal tracked in [#255](https://github.com/ut-infraai/kcert/issues/255).
