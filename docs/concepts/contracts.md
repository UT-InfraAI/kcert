# Caller contracts

A caller contract defines the callers that KCert must accept and preserve.
The source MLIR defines what those callers compute.
This page explains the contract schema, the witness that goes with it, and how the compiler uses both.

The examples use the increment package from the [quickstart](../get-started/quickstart.md):
[`bench/micro/compiler_m2/increment/`](https://github.com/ut-infraai/kcert/tree/main/bench/micro/compiler_m2/increment).

## What comes from where

A kernel package has three inputs.
Each one supplies different information:

| Information | Source |
| --- | --- |
| Four-element `i32` input view | Source parameter type (`source.mlir`) |
| Four-byte element width and identity stride | Decoded source type |
| Runtime count between 0 and 4 | Contract scalar clause (`contract.json`) |
| Input bytes initialized before entry | Contract buffer clause |
| Input and output in different allocations | Contract separation clause |
| Loop index below the runtime count | Source control flow |
| Every access inside its view | Derived by the compiler |
| Complete source execution | Admission certificate (proved) |
| Correct candidate execution | Pass certificates (proved) |

The contract contains data only.
It cannot state that the kernel succeeds, that iterations are independent, or what the output is.
The compiler proves those properties.
A contract also has no kernel names and no executable callbacks.

## The contract schema

This is the complete contract for the increment kernel.
The kernel signature is `(%input: memref<4xi32>, %output: memref<4xi32>, %n: index)`.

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

### Scalars

Each scalar clause gives inclusive bounds for one integer or index argument.
Argument positions start at zero and follow the source signature.

Here `0 <= n <= 4`.
Because the `scf.for` upper bound is exclusive, each iteration has `0 <= i < n <= 4`.

### Buffers

Each buffer clause describes one memref argument:

| Field | Meaning |
| --- | --- |
| `alignment` | Byte alignment of the view's first element |
| `readable` | The caller must give read permission |
| `writable` | The caller must give write permission |
| `initialized` | Byte intervals that must contain defined values on entry |

A `false` permission means that the contract does not require that permission.
A caller can still give it.
For example, the increment witness gives its output both read and write permission.

### Initialized regions

An initialized region is an allocation-relative byte interval `[start, start + length)`.
`["view_offset", 0]` is the byte offset of the first element of argument 0.
The constant 16 covers four `i32` elements.

Contract expressions support:

- constants;
- scalar arguments;
- view byte offsets;
- addition;
- multiplication by a constant.

They use mathematical integers.
Admission proves separately that the machine index arithmetic does not overflow.

!!! warning "Initialize the full view"
    The current checker requires readable views to be initialized across their complete static capacity.
    A contract that initializes only the active prefix, `[0, 4*n)`, is a valid contract, but the current admission facts are not sufficient for it.

Writable output bytes can start uninitialized if the source never reads them.

### Separations

`"separations": [[0, 1]]` requires arguments 0 and 1 to refer to different allocations.
Allocation validation then proves that their byte ranges do not overlap.
Parallel passes use this fact to prove that iterations are independent.

If you omit a pair, those arguments can alias.
For example, in two-input addition, the two inputs can alias each other, but each input must be separate from the output.

The separation clause proves distinct allocations only.
Two disjoint subviews of one allocation need a stronger analysis that is not yet available.

### Alignment

The alignment applies to the first element of the view.
For an identity `i32` view, the four-byte stride keeps every element naturally aligned.

Some passes need more alignment than the contract gives.
The vectorization pass checks 16-byte alignment at run time, for each view, before it uses grouped transfers.
A scalar fallback handles callers that satisfy only the four-byte requirement.
Thus the pass keeps the original caller domain.

## Witnesses

A witness is one complete caller that satisfies the contract.
It proves that the contract is not empty.
This is the increment witness, shown compactly:

```json
{
  "arguments": [{"allocation": 0}, {"allocation": 1}, {"integer": 4}],
  "allocations": [
    {"identity": 0, "base": 4096, "virtual_base": 4096, "size": 24,
     "live": true, "readable": true, "writable": false,
     "bytes": [0,0,0,0, 255,255,255,127, 0,0,0,128, 255,255,255,255,
               165,165,165,165, 165,165,165,165]},
    {"identity": 1, "base": 8192, "virtual_base": 8192, "size": 24,
     "live": true, "readable": true, "writable": true,
     "bytes": [0,0,0,0, 255,255,255,127, 0,0,0,128, 255,255,255,255,
               165,165,165,165, 165,165,165,165]}
  ]
}
```

- `arguments` follows the source signature. A memref argument refers to an allocation identity; a scalar argument gives its value.
- `base` is the modeled byte address, and `virtual_base` is its canonical virtual mapping.
- `bytes` gives each byte value. In dense caller data, `null` represents an uninitialized byte.
- The allocations are 24 bytes, but the views address only 16. The 8 tail bytes (`165` is `0xa5`) let a comparison check that the kernel does not write past the view.

The input values include `0x7fffffff` and `0xffffffff`, so the witness also exercises 32-bit wraparound: `0xffffffff + 1` is `0`.

The source type supplies the view capacity.
By default, a view has offset zero and stride one.

Allocation validation checks liveness, sizes, unique identities, byte values and nonoverlapping address ranges.
Native wrappers replace the sample bases with real device addresses and validate the caller again before launch.

!!! note "Native ABI"
    The current native ABI passes bare pointers, so native callers must use zero-offset identity views.
    The modeled interface accepts a broader set of views.

## The witness does not limit the proof

Admission is universal: its certificate covers *every* caller that satisfies the contract, not only the witness.
The witness only shows that at least one such caller exists.

You can run other callers through a compiler session.
Check them first with `validate_caller`:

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
assert compiler.validate_caller(caller)
result = compiler.execute(caller)
```

The witness is part of the recorded problem identity.
If you change witness values, the replay record changes.

## Write a contract for your kernel

1. List each argument by position in the source signature.
2. Give inclusive bounds for every scalar that controls a loop or an index.
3. For each memref, give the permissions that the kernel needs and the bytes that must be initialized. Initialize every readable view completely.
4. Add a separation pair for each input and output that must not alias.
5. Give the natural alignment of the element type, unless the kernel needs more.
6. Write one witness that satisfies every clause. Add tail bytes after outputs so comparisons can detect out-of-bounds writes.

If admission rejects the package, read the diagnostic.
It gives the source path of the instruction that has no proof under the facts that are available.
[Admission and refinement](admission.md#when-admission-rejects-a-kernel) explains the diagnostics.

## Further reading

- [Admission and refinement](admission.md): how the compiler turns contract clauses into execution facts.
- [Bring your own kernel](../get-started/your-kernel.md): the full package layout.
- Maintainer manual: [source input contracts](https://github.com/ut-infraai/kcert/blob/main/docs/INPUT_CONTRACT_MODEL.md).
- Rocq schema: [`src/spec/problem/InputContract.v`](https://github.com/ut-infraai/kcert/blob/main/src/spec/problem/InputContract.v).
