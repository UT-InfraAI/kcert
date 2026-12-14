# Formal development guide for transformations

A current source pass changes the normalized program and constructs a complete source-step certificate.
This guide explains the proof responsibilities in that certificate.
Use the [extension guide](project/contributing.md) for the full implementation and registration procedure.

## Source and rewrite

Start from an admitted source stage, exact caller contract, and selected target.
Define the accepted structural fragment and data parameters.
Implement an AST rewrite with preserved parameter signature, valid scope, and fresh generated identifiers.

For integer addition exchange, the rewrite replaces `add x y` with `add y x` at one checked site.
For parallelization, it inserts GPU coordinate computations and changes the loop bounds and launch assertions.
For vectorization, it creates complete groups, guarded transport, and a scalar tail.
The [catalogue](VERIFIED_PASSES.md) shows these programs and proof packages.

## Proof obligations

| Obligation | Required conclusion |
| --- | --- |
| Premise checker | Accepted data establish the theorem's exact semantic conditions |
| Generated declarations | The rewritten module decodes with valid types, attributes, and scope |
| Parameter equality | Original caller arguments retain the same ordered signature |
| Candidate admission | Every original permitted caller has complete valid candidate execution |
| Observation refinement | Complete candidate outcomes preserve the source observation relation |
| Launch mapping | Every source work item has the required physical owner and coverage |
| Memory | Accesses satisfy bounds, alignment, initialization, domains, permissions, and independence or synchronization |
| Progress | Permitted maximal candidate executions complete under the selected model premises |
| Numerical behavior | Arithmetic changes satisfy the selected relation and its composition laws |
| Framing | Caller memory outside the declared changes retains its required observation |

A serial equality rewrite can reuse existing total admission through proved execution correspondence.
A new physical plan needs actual transition and collective evidence for its generated structure.
Generic laws supply reusable pieces; the pass combines them for its accepted fragment.

## Construct the source-step record

The current interface lives in [SourcePass.v](../src/framework/SourcePass.v):

```coq
(* Pseudocode; dependent target, source, selector, and schema parameters omitted. *)
Record source_step current := {
  step_source : normalized_module;
  step_checked : checked_source_stage step_source;
  step_parameters : parameters current = parameters step_checked;
  step_refinement : source_stage_refines current step_checked
}.
```

The registered extension returns this record on acceptance.
The common engine composes parameter equality and refinement with the immutable original source.
Intermediate stage composition precedes binary resource binding.

## File structure

A pass package can separate these responsibilities:

```text
forms/<pass>/
  README.md
  Rewrite.v
  Decoded.v
  Preparation.v
  Admission.v
  Refinement.v
  Extension.v
```

Smaller passes can use fewer files.
Keep analyses that only this pass uses in its package.
Put facts useful across passes in the matching `analyses/<component>/` directory and half-dot facts in `domains/halfdot/`.
Put target-independent execution laws in `spec/`.
Keep workload sources and measured decisions under `bench/problems/`.
A module may import only its own or lower layers; [check_layers.py](../ci/check_layers.py) rejects anything else.
The [architecture](ARCHITECTURE.md#layers) lists the layers.

## Reuse shared constructions

Use the shared constructions before writing a new proof:
- An elementwise mapping builds a `mapped_preparation` and supplies its independence evidence and phase certificate. [MappedRefinement.v](../src/forms/loop_parallelize/MappedRefinement.v) gives the admitted stage, the exact run and the refinement; `loop.output-group` shows the pattern.
- A tracked pass that only takes exact steps on owned stages supplies a `prepare` function. [PassCatalog.v](../src/numerics/registry/PassCatalog.v) wraps it with `exact_step_pass`, and `exact_step_extension` provides the refusal and history theorems.
- An exact step between owned stages uses `owned_rewrite_exact_step` in [OwnedExactStep.v](../src/framework/OwnedExactStep.v).
- A complete-launch owned rewrite uses `complete_launch_rewrite_owned_stage` in [OwnedLaunchRewrite.v](../src/framework/OwnedLaunchRewrite.v).
- An exact pass that also acts on owned stages supplies an `owned_stage_rule`, as the rules in `core/Owned*Rule.v` do.

## Registry integration

A serial pass whose candidate completes whenever the source completes can use
`certify_forward_serial_step` in [ForwardSerialStep.v](../src/framework/ForwardSerialStep.v).
It re-admits the candidate against the original contract, checks the parameter list, and builds the source step.
The pass supplies only its own check and a `serial_forward_execution` proof.
[store_schedule](../src/forms/store_schedule/Extension.v) is a short example.

Register the pass by adding one `kdsl_pass` record to `kdsl_strict_passes` in [StrictPassCatalog.v](../src/core/StrictPassCatalog.v).
Every catalog, description list and replay function is generated from the record lists; there is no other registration point.
The record gives the name, version, stage, and versioned `source_extension`.
Add the record to `kdsl_numerical_passes` in [PassCatalog.v](../src/numerics/registry/PassCatalog.v) instead when the pass needs numerical foundations or is a tracked numerical pass.
Add owned-stage support through the record's optional owned rule.
`kdsl_strict_identities` or `kdsl_exact_identities` must still close by `repeat constructor`.
That proof checks that the record's name, version, and stage match the form's extension.
The strict list must stay axiom-free: the strict assumption audit checks it, and a dependency on a numerical foundation fails the audit.
Add `Print Assumptions` lines for the new module to [check_statement_assumptions.v](../test/check_statement_assumptions.v).
Numerical modules also need their axiom sets in [floating_foundation_policy.json](../ci/floating_foundation_policy.json).
Expose required extracted definitions and validate the public data schema.
Keep candidate constructors private through the sealed OCaml interface.
Add accepted requests, rejected requests, stale cases, exact replay, and emission tests.

Test reuse with at least two source bodies.
Update public capability or pass documentation with concrete before/after MLIR.
Connect applicable backend, resource, and native checks.
Use [reproduction](REPRODUCTION_GUIDE.md) for validation gates and audit policy.

## Retired interfaces

The closed integer and fixed-family ReLU clients and the legacy `FormDef` packages have been retired.
New passes use the `source_step` interface and the pass record described here.
The [historical guides](README.md#research-and-history) retain reproduction context for earlier records.
