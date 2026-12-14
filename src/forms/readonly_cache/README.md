`memory.readonly_cache/v1` stages one statically sized I32 or FP32 global input view on
a complete compiler-owned stage. Propose it with no sites or strings and one
integer: the source argument position. The pass preserves the argument ABI,
caller schema, every source load's scalar expansion, and the launch.

The first recipe accepts a dense identity layout and a one-dimensional owned
workgroup of 1–1024 threads on sm_80 with 64-bit indices. The unchanged caller
schema must guarantee a readable, fully initialized view and alignment divisible
by four. Every global source store must name an original argument explicitly
separated from the cached input. Derived pointers are refused. These conditions
also make the added prologue reads safe on zero-work calls.

Each thread copies indices `thread + block_size * round` into fresh workgroup
scratch. All threads finish the finite copy loop and reach one publication
barrier before the original body. An eligible source load reads the cached word
at the identical index; a bounds guard retains the original global load as its
fallback. The native function checker rechecks the actual argument and load
metadata. Contract-aware emission rechecks initialization, alignment and source
store separation. Static scratch, hidden lookup tables and caches must fit the
48 KiB recipe limit; the inspected binary resource gate still applies.

[Publication proofs](../../analyses/cache/ReadonlyCachePublication.v) establish
unique bounded owners, initialization from actual copy events, caller frames,
barrier preservation and equality with the corresponding actual source read.
[Caller proofs](../../analyses/cache/ReadonlyCacheContract.v) derive the extra
copy reads from the immutable initialized region. The modeled rewrite decodes
to the original loads and uses the shared exact owned-step certificate.
Native lowering and hardware correspondence retain the existing external
premise boundary.

Bonsai keeps its activation-scale view independent. Caching argument 2 never
substitutes its Q8_1 header for the separate scale argument. This pass is
optional; the study compares it with the registered uncached source and keeps
the faster measured schedule for each shape.

An ordinary admitted complete launch can enter this owned-stage consumer through
[`source.own_complete_launch`](../own_complete_launch/README.md). The FP32 case
requires matching view and result types and copies raw storage bits without
arithmetic or dtype conversion.
