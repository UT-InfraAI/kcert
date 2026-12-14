`loop.register_product` builds an exact finite private output product from an
admitted two-dimensional mapped output loop. It retains each original FP32
reduction trace and the complete caller memory contract. The pass is registered
as a strict exact source pass; #252 and #240 track the original-shape performance
work that follows this capability.

The parameters are one outer-loop site and four integers: member row count,
member column count, maximum rows and maximum columns. Counts are positive and
their product is at most 64. Source/caller checks derive coverage, signed index
capacity, fresh identities, typed K controls and seeds, direct readonly input
views and output separation. The original complete physical participant plan
and parameter signature are retained.

`Rewrite.v` copies the source prefix, row setup, K controls and seed, dot body
and Store body into ordinary MLIR constructs. One common increasing-K loop
carries the private outputs. Ordinary zero-or-one row/column guards isolate the
original local SSA names. Active zero-K outputs publish the original seed;
inactive slots execute no source dot or Store. FMA and separate mul/add are
distinct consumer sources with their original operands and rounding modes.

`Preparation.v` independently checks the actual decoded original and generated
candidate, caller schema, full launch, local admission and emitted source.
`Admission.v` constructs the actual `phase_source_certificate` from reachable
controllers, readonly A/B origins and injective guarded C publication. It retains
all actual boundary actions and derives candidate completion and termination.

`Refinement.v` constructs complete original and candidate collective traces over
the same participant list and the same successive initialized-memory extensions.
The checked thread proof derives active source reads from actual private carry
executions, preserves the source order of Stores, and retains captured-parent
restoration between publications. Its equality covers whole caller memory,
including inputs, inactive outputs, allowed pointer bases, descriptor constraints,
guards and unrelated memory.
The source-stage theorem uses candidate confluence to cover every complete
candidate schedule. No caller supplies a numerical or finished-memory oracle.

`make register-product-exact-regression` runs the previous source/phase checks
and the full original [8205,5921,2949] value/exact-source gates. These include
FMA at its actual fresh bound 41, the distinct mul/add consumer at bound 901,
missing separation, insufficient capacity, captured identities and malformed
lane dataflow/property refusals. `test_register_product_source_api.py` exercises
registered reconstruction, fresh replay and complete-memory callers through the
public boundary. The own proof/extraction,
strict/numerical audit, native/bytecode API checks and 12 native plus 12 memcheck
callers pass. Full original-shape output/input/guard checks pass for three
registered controls. Product64 takes 111.609 ms versus 16.104/16.247 ms for
matched eager/compiled PyTorch; early K unroll controls are slower. Retained
records and reproduction are in
`exact-register-product`.

Cooperative shared K windows and a registered original-shape PyTorch win remain
separate performance obligations. Historical lane mapping measured about
179 ms against about 16 ms PyTorch; manual tiling timings remain unverified
prototypes until reconstructed through registered passes.
