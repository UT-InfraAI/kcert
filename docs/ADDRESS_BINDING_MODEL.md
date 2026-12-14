# M1 canonical allocation mappings

Date: 2026-10-03. The minimum A100 subset uses one canonical virtual mapping per allocation.
Ordinary aliased memrefs, casts, and subviews remain permitted.
Different virtual mappings of the same physical bytes need a future alias-proxy capability.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Checked address bindings

[AddressBinding.v](../src/spec/machine/AddressBinding.v) associates each listed allocation identity with one native virtual base.
The existing allocation record supplies its memory domain, abstract byte base, size, lifetime, and permissions.
The mapping checker rejects duplicate allocation identities and missing or dead allocations.
It also rejects negative addresses, unrepresentable pointers, address-range overflow, and alignment differences.

For each pair in the same memory domain, the checker requires disjoint abstract allocation ranges and disjoint virtual ranges.
Different workgroup and private namespaces can use the same numeric address.
A zero-size allocation still needs a representable native pointer.
Its mapping does not give initialized bytes or permit an access outside its size.

The checker examines the supplied binding list.
Full caller-memory coverage is a separate predicate.
With coverage, checked pair separation proves allocation disjointness for the caller state.
The invocation layer must construct or validate that coverage before admission.

## Access correspondence

A successful access uses the canonical virtual base plus its recorded relative byte offset.
The proofs give native pointer bounds, full access bounds, and target alignment.
The alignment checker keeps each supported width's address alignment unchanged between the abstract and native bases.
The widths are one, two, four, and eight bytes.

An external translation premise connects native addresses to abstract byte addresses.
With this premise, each byte of a valid event maps to its recorded allocation byte.
The abstract addresses identify modeled memory locations; they are not a model of GPU memory-controller addresses.
The backend must bind the premise to its actual memory representation.

Two ordinary descriptors can refer to the same allocation with different offsets or widths.
For each byte they share, the canonical mapping gives the same native byte address.
This includes partially overlapping aliases.
It does not introduce another virtual mapping of those bytes.

## Execution and trust boundaries

Reference stores keep allocation headers unchanged.
Read and publication steps also keep headers unchanged.
The whole-trace theorem proves that canonical binding validity holds through reference execution.
It does not permit new allocations without additional binding and lifetime proofs.

The mapping checker does not inspect device page tables or prove compiler pointer conversion.
Device translation and backend representation remain explicit conformance premises.
The baseline also excludes concurrent external memory interference.
These conditions are separate from the [logical ordering laws](ORDERING_MODEL.md).

The selected restriction follows the [PTX proxy rules](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#proxies).
PTX distinguishes access proxies and requires a proxy fence for synchronization through virtual aliases.
The baseline has no proxy-fence operation or law instance.
Ordinary memref aliases use the selected canonical mapping and do not require this extension.

## Validation and next work

The checkpoint adds 24 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [binding regressions](../test/ir/AddressBindingRegression.v) contain 23 examples.
They cover pointer bounds, zero-size allocations, dead allocations, alignment, range separation, partial aliases, caller coverage, and execution preservation.

```sh
make binding-regression
make regression
python3 ci/check_assumptions.py
```

Next, include canonical bindings in invocation and backend contracts.
Complete caller arguments, full launch coverage, and fresh static scratch allocations.
Use the [visibility laws](VISIBILITY_MODEL.md) independently of these mapping checks.
Use the general reference-trace visibility correspondence under allocation separation.
Complete scheduling laws.
