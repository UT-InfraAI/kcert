The staging modules hold arithmetic-independent foundations for exact dense
output tiling. They are not a registered tiled GEMM pass.

`DenseTileCoordinates` and `DenseStagingGeometry` establish bounded unique
cooperative-copy owners, padded scratch indices and actual K-tail lengths.
`RegisterTileOwnership` proves complete, unique two-axis output ownership.
`DenseSourceIndices` derives A/B/C index facts from the actual SSA prefix, while
`DenseDotSourceBody` checks the exact source load and FMA or separate mul/add
body, preserving rounding modes and operand order. `ReadonlyRegisterProduct`
transports a finite nonempty product of independent ordered carry callbacks.
`DenseTilePublication` retains precise actual write effects and caller frames;
source-copy integration must reuse the stronger actual source-read sequence in
`analyses/cache/ReadonlyCachePublication.v`.

The shared `mapping/RectangularLaneGroups.v` provides a checked inverse between
physical blocks/threads and logical row/column residues, complete unique groups
and initial control readiness. Logical group order is a permutation of the
actual complete physical pool. `collective/PoolPermutation.v` simulates actual
advance/release actions under that permutation, preserving complete caller
memory and termination; publication/event list equality is not claimed.
`mapping/LaneGroupPrefix.v` binds the owners and both strides to the actual GPU
queries and scalar prefix execution and preserves every original source SSA
binding.

The lane mapper is registered as `loop.map_output_folds_lanes/v1`; its complete
source-step and independent physical phase admission live in
`forms/loop_output_fold_lanes`. Private carry fusion remains under construction.
`DenseOutputSource` and `DenseOutputIndices` recover its actual source structure
and matrix pitches. `FiniteMemberExpansion` and `GuardedMember*` relate finite
member selection to actual source controllers and SSA For execution.
`DenseMemberSourceBinding`/`DenseMemberSourceStep` compare actual source and
member dot executions after the unchanged row setup. `ScopedMemberProduct`,
`ScopedRegisterProduct` and `ScopedRegisterLoop` reuse existing scoped SSA
applications to execute the exact independent carry product in a common K
loop, retaining arbitrary complete memory. `DeferredMemberStores` preserves
store order when independent readonly dots are computed before publication.

The [carry work snapshot](CARRY_PRODUCT_WIP.md) records remaining integration:
the normalized proposal/checker, source output-loop coupling, actual tail
stores and physical phase admission, followed by K-window copies,
initialization and barrier epochs. Measured prototypes remain unverified until a registry
sequence reconstructs them and passes complete native checks. #252 and #240
remain open through an original-shape registered PyTorch win.
