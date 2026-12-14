# Declared FP32 software exponential

The explicit source spelling is:

```mlir
%y = math.exp %x {kcert.arithmetic = "fp32-exp-software/v2"} : f32
```

The annotation selects version two of the strict software algorithm. Its source
semantics are the executable `fp32_exp_guarded` engine. Ordinary unannotated
`math.exp`, unknown versions, extra policy attributes, rounding overrides,
nonempty fastmath flags, other floating widths and operation regions refuse.
An explicit empty fastmath attribute is accepted. This contract does not assert
correct rounding of the standard exponential or give arbitrary surrounding
programs a whole-output error budget.

For every valid finite FP32 input word `x`, the declared result `y` satisfies
one of these outcomes:

- `y` is finite and `|y - exp(x)| <= exp(x)/10000 + 2^-150`.
- `y` is exactly positive infinity and `exp(x) >= 2^128 * G`, where
  `G = (16777215/16777216)^1537 * (49999999/50000000)^128`.

The infinity condition is one-sided. It does not specify the correctly rounded
overflow classification. All raw NaN representations return canonical
`0x7fc00000`; positive infinity returns positive infinity; negative infinity
returns positive zero; either signed zero returns one. The tiny magnitude guard
is inclusive at `0x35800000`. The outer clipping thresholds are -104 and +89.

The printer expands this operation to the same fixed 55-operation normalized
program used by the typed execution proofs: exact raw bitcasts and unsigned
guards, strict nearest-even FP32 multiplication, FMA and division, followed by
value selection. A modeled true-if wrapper gives each expansion its private
scope. One private true constant precedes the emitted function body and any
lookup/cache initialization. Ordinary source SSA names are canonicalized to
`%v…`; the helper and branch names occupy separate namespaces.

`FP32ExpExpansion` proves the actual decoded graph's reference execution and
memory frame. `SoftwareChoiceRealization` constructs per-site arithmetic
choices for every permitted finite straight trace. `SoftwareExpNativeCoupling`
proves the output for every such trace, including arbitrary alpha-renaming and
both index widths. Mathematical range lemmas make reached core intermediates
non-NaN; exact raw guards mask unused NaN alternatives elsewhere.
`SoftwareExpWrapperNative` proves captured execution and preservation of caller
memory and every surrounding SSA binding except the declared result.

`SoftwareUnaryNative.expanded_software_native_instruction_refinement` derives
the macro's native outcome from these primitive graph executions. Its ordinary
native premise is explicitly false on the software-unary constructor. It
therefore assumes no exp hardware instruction or new software-unary device
contract. As with other emitted primitives, connecting the text to target
execution uses the existing checked-template and pinned parser/backend
boundary. Nested and sibling expansion tests exercise that boundary.

The ordinary native relation still includes the new `FloatBitcast` case.
Its explicit backend correspondence obligation is that the pinned
`arith.bitcast` to LLVM bitcast/NVVM register-move lowering retains every raw
bit between matching 16-bit or 32-bit floating and integer representations,
including signaling/quiet NaN payloads and sign. The IR facts are
`floating_bitcast_to_integer_checked`, `floating_bitcast_from_integer_checked`
and `eval_floating_to_word_bits` / `eval_floating_from_word_bits`; those type and
value lemmas alone do not prove the device lowering. The graph consumes the
exact transport outcomes supplied by that pinned correspondence. Direct native
transport checks cover both widths and two-byte-only FP16 pointer alignment.
No arithmetic NaN-class equivalence is used at this boundary.

The immutable decoded original source determines every
`numerical_contract.arithmetic_profiles` entry: source path, result/operand IDs,
profile/version, integer/rational scalar bound and source identity. The Rocq
getter derives these fields, including the profile and bound data; OCaml does
not reconstruct them from user-provided budgets. They remain bound into
source replay and native artifact receipts through the full numerical contract.
Exact stages continue to refer to this declared source engine. Native checking
uses the existing exact finite-bit/arithmetic-NaN relation and preserves complete
input, inactive, guard and non-arithmetic bytes.

Public `arith.bitcast` is exact 16-bit or 32-bit value transport with matching
widths and no numerical attributes. It exposes NaN sign/payload bits and has no
arithmetic NaN congruence rule. A source containing a public bitcast is refused
by the generic arithmetic observers, including arithmetic-to-integer stores
and integer-to-float roundtrips. Transport-only programs retain exact byte
checking. The dedicated software expansion's local guarded bitcasts are covered
by its separate arbitrary-input graph theorem.

A readonly `scf.if` can evaluate the declared exponential only when necessary.
Its then-branch holds only `math.exp %x` with this annotation, and its else-branch yields `%x`.
The decoder reads it as one guarded software operation with the same scalar contract when it runs.
Flat mapping and vectorization then accept it.
The [scalar control guide](SCALAR_CONTROL_GUIDE.md#run-a-declared-software-unary-only-when-necessary) gives the exact shape.

The scalar contract alone does not finish KernelBench Softmax or LayerNorm.
Those workloads still need their explicit reduction/source policy, complete
caller validation and matched whole-operator performance measurements. Small
Softmax native checks outside the current whole-source observer use explicitly
labeled exact-byte diagnostics and do not install a broader observation rule.
