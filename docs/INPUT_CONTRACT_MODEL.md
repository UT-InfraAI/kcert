# Source input contracts

A source contract defines the callers that the compiler must accept and preserve.
The source MLIR defines their computation.
Admission combines source-derived facts with caller conditions to establish complete modeled execution.

This chapter uses the [increment package](../bench/problems/compiler_m2/increment/).
Read the [tutorial](GETTING_STARTED.md) for the complete compiler session.

## Contract boundary

The source decoder supplies parameter order, types, layouts, constants, operations, and control flow.
The contract supplies bounds and initial memory requirements that the caller must satisfy.
The target supplies machine rules and resource limits.

| Information | Where it comes from |
| --- | --- |
| Four-element `i32` input view | Source parameter type |
| Four-byte element width and identity stride | Decoded type and selected semantics |
| Runtime count between zero and four | Contract scalar clause |
| Input bytes initialized before entry | Contract buffer clause |
| Input and output in distinct allocations | Contract separation clause |
| Loop induction below the runtime count | Source control and shared loop rules |
| Accesses within the view | Derived bounds and address checks |
| Complete source execution | Admission certificate |
| Correct candidate execution | Shared transformation certificate |

The schema contains data-only conditions.
Successful execution, iteration independence, and output formulas are checker conclusions or refinement properties.
Kernel names and arbitrary executable callbacks have no contract fields.

## Complete increment schema

```json
{
  "schema": "kcert.source-contract/v1",
  "scalars": [{"argument": 2, "lower": 0, "upper": 4}],
  "buffers": [
    {
      "argument": 0,
      "alignment": 4,
      "readable": true,
      "writable": false,
      "initialized": [
        {"start": ["view_offset", 0], "length": ["constant", 16]}
      ]
    },
    {
      "argument": 1,
      "alignment": 4,
      "readable": false,
      "writable": true,
      "initialized": []
    }
  ],
  "separations": [[0, 1]]
}
```

Argument positions start at zero and follow the source signature.
The scalar bounds are inclusive.
The source loop's upper bound is exclusive.
Together, they imply `0 <= i < n <= 4` during each iteration.

`readable` and `writable` state required permissions.
A false value leaves that permission unnecessary for the clause.
It permits a caller allocation with the additional permission.
For example, the increment witness gives its output both permissions although the contract requires writing alone.

## Scalar expressions and initialized regions

Initialization uses allocation-relative byte intervals `[start, start + length)`.
`["view_offset", 0]` identifies the first element's byte offset for argument zero.
The constant sixteen covers four `i32` elements.
Each declared byte must exist and have a defined value.

Contract expressions support constants, scalar arguments, view byte offsets, addition, and multiplication by a constant.
Their interpretation uses mathematical integers.
Admission separately establishes representability of machine index arithmetic.
The exact expression constructors and parser cases appear in [InputContract.v](../src/spec/problem/InputContract.v) and [public_source.ml](../src/extract/public/public_source.ml).

The current source checker requires readable views to have initialization across their complete static capacity.
A prefix initialized only through the active count can satisfy a contract yet lack sufficient current admission facts.
Initialization derived from preceding stores is a planned extension.

Writable output bytes can start uninitialized when the source has no read requirement for them.
The witness can also supply initialized output bytes.
Those bytes support explicit checks of unchanged inactive regions.

## Allocation tables and argument descriptors

A caller has `arguments` and `allocations` arrays.
The following Python data creates a permitted increment caller with count two:

```python
caller = {
    "arguments": [{"allocation": 0}, {"allocation": 1}, {"integer": 2}],
    "allocations": [
        {"identity": 0, "base": 4096, "virtual_base": 4096,
         "size": 16, "live": True, "readable": True, "writable": False,
         "bytes": [1, 0, 0, 0, 2, 0, 0, 0, 3, 0, 0, 0, 4, 0, 0, 0]},
        {"identity": 1, "base": 8192, "virtual_base": 8192,
         "size": 16, "live": True, "readable": True, "writable": True,
         "bytes": [90] * 16},
    ],
}
```

An argument descriptor refers to an allocation identity.
The selected source type supplies the view capacity.
Default offset zero and stride one produce the identity view.
The bytes list contains byte values; `null` can represent an uninitialized cell in dense caller data.

`base` records the modeled byte base.
`virtual_base` records its canonical virtual mapping.
Allocation validation checks liveness, sizes, identity uniqueness, byte validity, and nonoverlapping canonical ranges.
The minimum model uses one canonical virtual mapping per allocation.

Native wrappers allocate device memory and replace these sample bases with actual addresses.
They validate the resulting caller again before launching.
The current bare-pointer native ABI requires zero-offset identity descriptors.
The modeled caller interface can describe broader descriptors within its checked limits.

## Aliasing and separation

`"separations": [[0, 1]]` requires the two selected arguments to refer to distinct allocations.
Allocation validation establishes separated physical byte ranges for those identities.
Shared access-event laws then establish nonconflict for accesses contained in those allocations.

Different parameter positions can refer to one allocation when the contract permits that alias.
For two-input addition, the left and right inputs can alias while each remains separated from the output.
For serial accumulation, the output must be readable, writable, and initialized before its first load.

The current separation clause proves distinct allocations.
Disjoint subviews within one allocation require a stronger separation analysis.
Parallelization derives iteration independence using source footprints and the available contract facts.

## Alignment

An alignment clause applies to the descriptor's first element in modeled and canonical virtual addresses.
For an identity `i32` view, four-byte element stride preserves natural alignment for every element.
Other strides require corresponding access proofs.

Vectorization checks actual sixteen-byte alignment before each view's grouped transport.
Its scalar fallback preserves callers that meet only the original four-byte requirement.
The pass therefore retains the original contract's input domain.

## Satisfiability and universal admission

The witness is one complete caller that satisfies the schema.
It establishes that the contract is nonempty.
The compiler retains witness identity in its problem and replay metadata.

The shared admission certificate quantifies over every caller satisfying the same contract.
Changing witness values changes the recorded problem identity.
Other concrete callers can still execute through the session if `validate_caller` accepts them.

Inspect these implementation layers:

| Module | Responsibility |
| --- | --- |
| [InputContract.v](../src/spec/problem/InputContract.v) | Logical schema and checked caller conditions |
| [SourceInputContract.v](../src/framework/SourceInputContract.v) | Decoded source signature and satisfiability binding |
| [InputFacts.v](../src/analyses/base/InputFacts.v) | Reusable logical consequences of caller clauses |
| [SourceAdmission.v](../src/analyses/admission/SourceAdmission.v) | Initial source facts and universal execution certificate |

The [admission guide](SOURCE_ADMISSION_MODEL.md) shows how these facts compose across instructions and nested loops.
