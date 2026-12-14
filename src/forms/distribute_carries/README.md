# Distribute independent loop carries

`loop.distribute_carries/v1` takes an admitted serial source whose output loop keeps independent FP32 carries and a fixed reduction tree.
It distributes the carries over workers and builds the publication, barrier, leader reduction, literal store, completion and scratch retirement.
The pass is an exact step: the owned stage it produces refines the complete caller memory of the original source.
Exact floating sessions offer it through the exact tracked catalog; nested half-dot sessions do not.

The lane count W is the source's carry count. The pass tries W = 32, 64, 128,
256, 512 and 1024 in that order and accepts the first one whose decoded output
fold has exactly W FP32 carries. Each carry still covers 32 source elements, so
the source width literal is `32*W`. The distributed block has W threads,
workgroup partial and flag arrays of W words, a worker stride of W, a tail of
`groups mod W` carries, and a leader that loads W partials before the source's
reduction tree. With W = 32 the stride constant `base+5` also serves as the
element count, and the emitted kernel is unchanged. Any other W adds the
element constant `base+33`. The leader's partial-load indices use
`base+64+index` and stay below `base+1088`, clear of every setup identity.

The parameters are three sites `[outer; row; fold]` and four integers `[rows; columns; group; shift]`.
That form retains the original AWQ capture setup.

An optional ten-integer form adds six coefficients:
`[rows; columns; group; shift; group_scale; group_divisor; group_offset; shift_scale; shift_divisor; shift_offset]`.
Each capture is `scale * (lane / divisor) + offset`. Scales and offsets must
be nonnegative and divisors positive. Two-lane scale groups use `[1; 2; 0]`.
NF4 computes its scale group from the global K position divided by 64 and
captures the actual index divisor 8 with `[0; 1; 8]`; its fixed nibble-decode
shift uses `[0; 1; 4]`.
The two identities still select operands that occur in the actual source.

The compiler infers a proposed formula from the generated scalar prefix,
checks its execution for every physical lane, and checks the corresponding
literal and representable value in every actual source carry component.
Capture values must be nonnegative and below `2^31` on all lanes.
The shared source/worker capture proofs transport these checks to arbitrary
caller executions. No tensor values or floating-point answers participate in
the lane check. An incorrect source identity, source lane literal, divisor,
shift, or wrapped value refuses the transformation.

`test/compiler/test_carry_capture_profiles_source_api.py` covers the original
AWQ schedule and a distinct source with two-lane scale groups and a fixed
shift, including complete modeled observations, refusals, and fresh replay.
`test/local/check_carry_capture_profiles_native.py --output DIR` checks both
profiles on an A100 with complete caller bytes and exact-sized input allocations.
The output path still requires FP16 storage; the FP32 extension needed by NF4
is tracked separately in [#215](https://github.com/ut-infraai/kcert/issues/215).

[IndependentCarryRegisteredPass.v](IndependentCarryRegisteredPass.v) decodes the parameters and prepares the exact step.
[PassCatalog.v](../../numerics/registry/PassCatalog.v) registers it with `exact_step_context_pass`.
[RegisteredExactGateway.v](../../numerics/registry/RegisteredExactGateway.v) generates the exact tracked catalog that offers it.
The [AWQ benchmark package](../../../bench/quant/torque_awq/README.md) applies it to the AWQ GEMV chain.

The output parameter may contain FP16 or FP32 cells. The compiler checks its
format, element width, extent and literal store against the original source.
The shared event, slot and complete-memory proofs use the same checked output
profile. Existing FP16 sources keep the first checked route; FP32 sources use
an explicit second instantiation. Neither route changes the caller contract.
The full-loop constructor retains the actual checked facts after that loop,
including exact initial values when the full-tile count is zero.

NF4 FP32 integration, complete modeled memory and invalid capture proposals
are covered by `test/compiler/test_torque_nf4_distributed_source_api.py`.
