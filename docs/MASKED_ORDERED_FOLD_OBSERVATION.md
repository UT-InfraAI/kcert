# Native observation scope for masked ordered folds

A readonly FP32 fold can load a word, compare/select it, and then add the
selected value to a +0 accumulator. The arithmetic yield remains required.
The selection itself does not make a copied NaN an arithmetic output.
The shared request
contains two distinct consumers: padded average pooling with integer bounds
masks and a column sum with FP32 comparison masks.

`fold_arithmetic_primitiveb` permits the readonly comparison and selection
instructions inside the fold. `ordered_arithmetic_fold_checked` proves the
checked +0 seed, readonly body, and an FP32 binary/FMA yield. Outer stores still
require an earlier classified arithmetic definition, the expected floating
format, the checked row-major index and unique output view.

The shared [provenance proof](../src/analyses/ordered/OrderedFoldProvenance.v) tracks the
actual source prefix. `ordered_fold_store_views_provenance` locates each
accepted store and its earlier arithmetic definition or checked fold.
`ordered_fold_store_views_complete` accounts for every outer store.
The composed `ordered_fold_source_provenance` theorem establishes unique
source views and their typed parameter positions.

The [caller scope theorem](../src/analyses/ordered/OrderedFoldScope.v),
`ordered_fold_caller_scope`, applies to every successfully decoded caller.
It identifies the actual index count binding, typed canonical output layouts,
and exactly the cells `0 <= index < count * elements_per_count`. Zero count
therefore admits no relaxed output cell. Invalid counts, formats, ranks,
strides, offsets or capacities refuse the slot decoder.

These are source-derived observation certificates. Source admission supplies
complete execution and SSA freshness. Mapping retains exact modeled source
observations. Native lowering, floating implementation, target execution and
numerical correspondence retain their existing external-premise status.
Only NaNs produced in active arithmetic output cells compare by class;
non-NaN cells, input bytes, inactive output, tails and guards remain exact.
The native wrapper reconstructs the policy from immutable source and receipts.
No caller-supplied output policy or kernel allowlist is used.

## Relocated pinned tools

`Compiler(..., pins=Path(...))` retains the pins used by source intake.
`runtime.build.source_artifact.build` and `verify` use those same pins, check
their intake-bound hash, and retain all existing version, strict flag, tool
hash, binary, launch and resource checks. A relocated path changes the pins
identity and therefore requires a fresh session and build receipt. Editing the
pins after intake refuses before building or accepting a binary.

Run the [public regressions](../test/compiler/test_masked_fold_observation_api.py)
and [guarded native checks](../bench/problems/kernelbench_avg_pool1d/native_checks.py)
with the new sealed compiler. The latter launches source, mapped and tiled
pooling plus source and mapped masked-column sum binaries, saves exact
receipts, uses independent integer IEEE reference words, and checks each
permitted natural pointer residue modulo 16.

The ordinary backend also has a bounded named optimization-recipe registry.
The backend recipe request
records the existing external correspondence boundary and strict receipt checks.
