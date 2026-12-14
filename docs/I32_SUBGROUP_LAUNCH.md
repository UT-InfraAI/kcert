# Integer subgroup source and launch composition

This builds on the [subgroup-machine foundation](I32_SUBGROUP_MODEL.md), adding proofs and
executing regressions for integer subgroup launch composition.

[The launch model](../src/spec/machine/I32SubgroupLaunch.v) assigns four complete
32-lane warps to each 128-thread block. Output `4*block + thread/32` is uniform
within a warp. The designated writer is lane zero. A guard on the output index
therefore admits either all 32 lanes or none, including a partially active
last block. Each active output has exactly one physical writer.

[Ownership](../src/analyses/integer/I32SubgroupOwnership.v) proves those coordinates,
bounds, uniform guards, unique writers, and physical implementation of every
enabled logical action. [Launch execution](../src/analyses/integer/I32SubgroupLaunch.v)
proves that arbitrary interleavings preserve independent subgroup states and
unique publication. Every complete write log is a permutation of all active
outputs. Disjoint four-byte publications commute, so complete runs produce
identical bytes at every address. Guards and inactive outputs retain their
initial bytes. Each physical transition decreases finite work; complete runs
exist and every finite maximal physical execution finishes.

[SourceI32Fold.v](../src/analyses/integer/SourceI32Fold.v) connects actual scalar
`run_runtime_for` results to the subgroup publication, using the actual loop's
fuel and bounds. It preserves the original memory and adds a nonzero initial
accumulator once. Its readonly iteration summary is an obligation, rather
than a trusted request parameter.

[SourceI32Form.v](../src/analyses/integer/SourceI32Form.v) supplies a decoded source
recognizer for a carry-independent readonly prefix followed by one unflagged
i32 addition. It checks the exact instruction and yield structure. Its term
observer executes the original prefix with a zero carry. Prefix transport
proves that the running carry cannot affect the observed contribution.
[SourceI32Load.v](../src/analyses/integer/SourceI32Load.v) discharges term definedness
for a prefix ending in an actual i32 memory load. The descriptor must be a
32-bit integer view present in the parent environment. A successful source
load yields canonical bits; the observed term function is computed from that
source execution, without a caller-supplied term callback or correctness flag.

[SourceTernaryFold.v](../src/analyses/integer/SourceTernaryFold.v) derives the
original sixteen byte reads from actual execution of the checked 160-instruction
packed-dot reference expansion. It proves that the returned sum is the initial
accumulator plus the observed source contribution modulo 2^32.
[SourceTernaryIteration.v](../src/analyses/integer/SourceTernaryIteration.v) derives
the iteration summary for the source word-index addition, i32 weight load,
activation-index multiplication, and packed-dot expansion. Its term observer
executes the original prefix with a zero carry and reads the same input bytes.
The proof uses typed source capture bindings, exact mask/bias constants,
carry independence, and a checked signed-index bound. These are obligations for
the surrounding normalized source checker and caller-contract bridge.

[SourceI32Launch.v](../src/analyses/integer/SourceI32Launch.v) composes successful
source reduction loops with complete launch byte observations. It preserves
the supplied byte epilogue exactly. It does not yet prove execution of the
whole surrounding source function or its floating epilogue.

The remaining production obligations are explicit: recognize the complete
normalized output-loop shape and derive the source capture premises above,
prove that output stores preserve every input read using caller separation,
connect the actual FP32 conversion and two separately rounded multiplies to
the byte epilogue, and certify the complete emitted control flow against the
physical launch machine. Decoded-reference equality alone cannot discharge
these obligations. No native speedup or registered-pass acceptance is claimed
by this layer.

Run `make i32-subgroup-launch-regression` with the pinned Rocq toolchain.
The dedicated audit covers 103 new model and analysis definitions and results.
The executing regressions cover two decoded source bodies; counts 0, 1, 31,
32, 33, and 65; signed cancellation and wraparound; nonzero initial values;
active output counts 0, 1, 3, 4, and 5; reverse output publication order; byte
guards; bad physical coordinates; and rejected carry-dependent addresses,
overflow flags, incompatible arithmetic, and stores. These checks use no GPU.
The packed-dot examples execute the actual decoder and scalar reference for
all four weight codes, mixed words, signed i8 inputs, arbitrary initial i32
bits, source-prefix observation, empty work, and byte bounds.

The next layer, [actual source output observations](I32_SUBGROUP_SOURCE.md),
extracts complete source executions and their original FP32 epilogue stores.
