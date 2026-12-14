(** Finite source, worker, numerical setup, and tree-output certificates. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import admission.AdmissionCertificate correspondence.CanonicalParallelParentAgreement correspondence.CanonicalPostFactory correspondence.OwnedPostDispatch.
From Kcert.Domains.halfdot Require Import TreeImmutableOutput.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceFocus NestedHalfDotSourceAdmission OriginalParallelSyntax OriginalParallelCandidate ParallelPhaseCandidate CheckedParallelWorker CheckedParallelWorkerEntry ParallelWorkerNumericalChecks.
Section TreeEntry.
Context {product_cap:half_product_cap}.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Let site:=initialized_nested_site _ _ _ initialized.
Let output_position:=admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized).
Record checked_tree_parallel_entry := {
 tree_entry_phase:checked_parallel_phase_candidate target session bound initialized lanes source;
 tree_entry_worker:checked_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source tree_entry_phase;
 tree_entry_numerical:checked_parallel_worker_numerical_entry(product_cap:=product_cap)target session bound initialized lanes source tree_entry_phase;
 tree_entry_fresh:nat;
 tree_entry_output:checked_tree_immutable_output(source_contract_index target)
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _
 (worker_parent _ _ _ _ _ _ tree_entry_phase(worker_entry_checked _ _ _ _ _ _ tree_entry_phase tree_entry_worker)))
 (original_parallel_count _ _ _ initialized)
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _(phase_candidate_preparation _ _ _ _ _ _ tree_entry_phase)))
 (session_schema _ session)output_position
 (parallel_output_ids site(phase_candidate_syntax _ _ _ _ _ _ tree_entry_phase))
 (nested_original_half_dot_instruction site)(parallel_original_following site)
 (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ tree_entry_phase)))
 (Z.to_nat lanes)tree_entry_fresh
}.
Definition certify_tree_parallel_entry (fresh:nat):option checked_tree_parallel_entry.
Proof.
 destruct(certify_parallel_phase_candidate target session bound initialized lanes source)as[phase|];[|exact None].
 destruct(certify_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source phase)as[worker|];[|exact None].
 destruct(certify_parallel_worker_numerical_entry(product_cap:=product_cap)target session bound initialized lanes source phase)as[numerical|];[|exact None].
 destruct(certify_tree_immutable_output default_admission_rules(source_contract_index target)
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _
 (worker_parent _ _ _ _ _ _ phase(worker_entry_checked _ _ _ _ _ _ phase worker)))
 (original_parallel_count _ _ _ initialized)
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _(phase_candidate_preparation _ _ _ _ _ _ phase)))
 (session_schema _ session)output_position(parallel_output_ids site(phase_candidate_syntax _ _ _ _ _ _ phase))
 (nested_original_half_dot_instruction site)(parallel_original_following site)
 (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(phase_candidate_post _ _ _ _ _ _ phase)))
 (Z.to_nat lanes)fresh)as[output|];[|exact None].
 exact(Some(@Build_checked_tree_parallel_entry phase worker numerical fresh output)).
Defined.
End TreeEntry.
