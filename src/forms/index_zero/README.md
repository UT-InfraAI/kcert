# Replace a zero-offset memory index

Use `index.zero.replace/v1` before mapping a serial source to GPU threads.
The pass changes one rank-one load or store index from an existing `base + zero` result to `base`.
It retains the scalar definitions, memory view, loaded result, stored value, and instruction count.

```mlir
%zero = arith.constant 0 : index
%offset = arith.addi %base, %zero : index
%value = memref.load %input[%offset] : memref<32xf16>
```

The accepted candidate uses `%input[%base]` for the load.
The `%zero` and `%offset` definitions stay in the candidate.

```python
# Read the decoded site and SSA identity from the current source.
compiler.apply(compiler.propose(
    "index.zero.replace", [2], integers=[base_id]))
```

`sites` selects the memory operation by decoded instruction position.
A path such as `[2, 1]` selects operation one in the loop at operation two.
`integers` contains one nonnegative existing SSA identity.
`strings` must be empty.
Use the IDs from normalized source; text SSA names can differ after normalization.
Existing packet and vector prefixes count as their scalar expansion lengths.
Sites inside those transport nodes are rejected.

The consumer derives facts from successful source constants and index additions in the prefix.
It accepts addition with zero as the second operand and with absent overflow flags or both flags false.
An existing integer operand-swap pass can prepare the reverse order.
The source must define the zero; a zero witness value or proposed fact table cannot supply this premise.

The shared theorem preserves completion, returned values, and complete final byte memory at the same budget.
Index aliases retain poison values exactly.
Inherited facts remain valid through nested typed loops.
Local loop facts stay in their scope.
The initial prefix checker supports scalar integer and floating operations, loads, and stores.
It descends through a selected `scf.for`; it rejects an unrelated loop in the prefix, branch descent, and launched stages.

The public consumer checks the candidate signature, decoded correspondence, universal admission under the original contract, and cumulative source refinement.
A failed request leaves the candidate unchanged.
Fresh replay checks the request again.

Run the tests with the pinned toolchain:

```sh
make zero-index-regression
python3 test/compiler/test_zero_index_source_api.py
```

Use the shared [lane-rematerialization pass](../index_lanes/README.md) for the remaining seven lane indices.
Mapped packet integration remains a separate compiler step.
See [index normalization](../../../docs/INDEX_NORMALIZATION.md) and [issue #22](https://github.com/ut-infraai/kcert/issues/22).
