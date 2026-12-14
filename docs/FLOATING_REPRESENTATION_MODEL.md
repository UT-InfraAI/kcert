# Floating-point representation and typed storage

Date: 2026-10-04. This checkpoint supplies portable FP16 and FP32 representation proofs and a typed byte codec.
It adds no floating-point instruction admission or arithmetic semantics.
The selected A100 fragment remains `gpu-core-int/v1`.

## Representation

[FloatingBits.v](../src/spec/ir/FloatingBits.v) defines two formats.
Each raw representation is a nonnegative integer below the format capacity.
The raw integer stores bits; it does not give the floating-point numerical value.

| Format | Total bits | Sign bits | Exponent bits | Fraction bits | Exponent bias | Bytes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Binary16, FP16 | 16 | 1 | 5 | 10 | 15 | 2 |
| Binary32, FP32 | 32 | 1 | 8 | 23 | 127 | 4 |

NVIDIA documents the [half format](https://docs.nvidia.com/cuda/archive/12.3.2/cuda-math-api/struct____half.html) and [single-precision representation](https://docs.nvidia.com/cuda/archive/12.3.2/floating-point/index.html#formats).
These references specify format data, without proving device conformance to this model.

The module separates the sign, biased exponent, and fraction fields.
The classifier identifies zero, subnormal, normal, infinity, and NaN representations.
The fields retain both zero signs and every NaN fraction payload.
Classification does not canonicalize NaNs or specify their arithmetic propagation.
The raw validity checker rejects negative and oversized representations.

`floating_pack_unpack` proves complete raw-bit reconstruction for every valid representation.
`floating_unpack_pack` proves complete field reconstruction for every valid field record.
`floating_pack_injective` proves that distinct valid field records cannot share a raw representation.
Five classification theorems identify the exact field conditions for each class.

## Typed storage

[TypedStorage.v](../src/spec/machine/TypedStorage.v) adds an independent storage schema.
`IntegerStorage` retains the existing integer storage width.
`FloatingStorage` retains the floating-point format.
Each stored value contains its storage kind and raw representation bits.

An i32 value and an FP32 value each use four bytes.
Their storage kinds remain distinct.
The codec reuses the existing byte-order parameter and integer bit-container encoding.
This reuse supplies no integer arithmetic interpretation for floating-point values.

The decoder requires the exact byte count and valid byte values from 0 through 255.
It returns the requested storage kind and the reconstructed raw bits.
Malformed byte lists cause rejection.
The encoder has a well-formed value premise for its inverse theorem.
It remains a low-level bit-container function, like the existing integer encoder.

`typed_storage_decode_encode` preserves every valid value, including its storage kind, in either byte order.
`typed_storage_encode_decode` preserves every byte list that the decoder accepts.
`typed_storage_decode_valid` proves the range of every accepted result.
`typed_storage_decode_type` proves that decoding preserves the requested interpretation.
The generic byte inverse and range proofs cover both integer and floating-point storage.

These universal proofs preserve signed zeros and NaN payloads through the codec.
They do not rely on a finite list of special-value examples.

## Execution integration boundary

The current integer SSA model, memref types, access events, and instruction evaluator retain their existing definitions.
The new storage schema is a foundation for their later extension.
No parser, normalized type decoder, sealed registry, or backend admits floating-point operations through this checkpoint.
The older floating-point fixture functions still lack complete IEEE semantics.

The [typed memory model](TYPED_MEMORY_MODEL.md) now supplies interpreted memref execution, event consistency, and visible-byte reconstruction.
Extend typed SSA values and structured instruction execution before normalized floating-point admission.
Retain the existing integer validity, ownership, scheduling, barrier, and visibility laws.
Audit every proof that depends on an integer-only value constructor.

Arithmetic contracts must specify rounding, subnormal handling, signed zero, infinities, NaN propagation, conversions, and FMA.
Per-GPU contracts must state each supported instruction mode.
Compiler recipes must retain the numerical attributes that select these modes.
Representation correctness alone does not establish numerical legality.

## Arithmetic library policy

The project now uses Flocq 4.2.2 for its separate numerical reference.
The representation modules in this document import no Flocq dependency.
Their existing 28 audited results remain free of global axioms.

The [foundation policy](FLOATING_FOUNDATIONS.md) records the accepted mathematical dependencies and CI checks.
The [arithmetic model](FLOATING_ARITHMETIC_MODEL.md) supplies the bit bridge, addition, multiplication, and FMA reference.
Its separate audit checks exact dependencies for each registered constant.
The integer proof audit retains its zero-global-axiom requirement.
Per-GPU numerical contracts and floating-point instruction admission remain open.

## Validation

The checkpoint adds 28 audited results without global axioms.
[FloatingRegression.v](../test/ir/FloatingRegression.v) contains 44 examples.
They cover both zero signs, finite boundaries, subnormal boundaries, infinities, signed NaN payloads, byte orders, and malformed bytes.
Two examples apply the universal byte roundtrip theorem to every valid representation of their selected format.

Run these commands from the repository root:

```sh
make floating-regression
python3 ci/check_assumptions.py
python3 ci/check_admitted.py
python3 ci/check_protected_paths.py
python3 ci/freeze_core.py
```

The full developer CI includes these regression examples through `make regression`.
The integer source proofs, sealed API, real builds, and hardware comparisons remain required checks.
