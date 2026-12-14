(** The fixed typed proposal constructs the entry freshness certificate before
    a closed numerical output law can turn it into a registered transition. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceFamily SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Core Require Import OriginalParallelProposalSchema.
From Kcert.Domains.halfdot Require Import OriginalParallelEntryFreshness.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation certify_original_parallel_entry := (certify_original_parallel_entry (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation original_parallel_catalog_proposal := (original_parallel_catalog_proposal (product_cap:=product_cap)).
Local Notation original_parallel_proposal := (original_parallel_proposal (product_cap:=product_cap)).
Local Notation parallel_candidate_original_proposal := (parallel_candidate_original_proposal (product_cap:=product_cap)).
Section FreshProposal.
Context{target:baseline_target}{session:source_session target}{bound:nat}
 (initialized:compiled_halfdot_initialization target session bound)
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition original_parallel_fresh_catalog_proposal(current:tracked_execution_handle context)(parameters:pass_parameters):
 option{lanes:Z &{source:normalized_module &checked_original_parallel_entry target session bound initialized lanes source}}.
Proof.
 destruct(original_parallel_catalog_proposal initialized context current parameters)as[[lanes[source candidate]]|];[|exact None].
 destruct(certify_original_parallel_entry target session bound initialized lanes source candidate)as[checked|];[|exact None].
 exact(Some(existT _ lanes(existT _ source checked))).
Defined.
Theorem original_parallel_fresh_proposal_requires_base_proposal:forall current parameters,
 original_parallel_catalog_proposal initialized context current parameters=None->
 original_parallel_fresh_catalog_proposal current parameters=None.
Proof. intros;unfold original_parallel_fresh_catalog_proposal;rewrite H;reflexivity. Qed.
Theorem original_parallel_fresh_proposal_uses_immutable_original:forall current parameters lanes source checked,
 original_parallel_fresh_catalog_proposal current parameters=Some(existT _ lanes(existT _ source checked))->
 original_parallel_proposal target session bound initialized lanes=Some source.
Proof. intros;exact(parallel_candidate_original_proposal _ _ _ _ _ _(original_entry_candidate _ _ _ _ _ _ checked)). Qed.
End FreshProposal.

End CapacityProductCap.
