(** Source-derived worker evidence is independent of the post-barrier join. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import admission.AdmissionCertificate correspondence.CanonicalParallelParentAgreement.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceFocus NestedHalfDotSourceAdmission OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate ParallelPhaseCandidate.
Import ListNotations.
Section Worker.
Context {product_cap:half_product_cap}.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Let site:=initialized_nested_site _ _ _ initialized.
Let syntax:=phase_candidate_syntax _ _ _ _ _ _ phase.
Let parameters:=decoded_function_parameters(owned_preparation_kernel _ _ _ _(phase_candidate_preparation _ _ _ _ _ _ phase)).
Let output_position:=admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized).
Record checked_parallel_worker := {
 worker_parent:checked_parallel_parent_chain(source_contract_index target)
 (admitted_nested_initial_facts _ _ _ _(session_admission _ session))
 (parallel_original_root site)(parallel_original_row site)(parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)
 (original_parallel_rows _ _ _ initialized)(original_parallel_columns _ _ _ initialized);
 worker_local:checked_parallel_local_template(product_cap:=product_cap)(session_original _ session)(source_contract_index target)
 (session_selector _ session)bound site syntax(original_parallel_extra site syntax)lanes;
 worker_operands:checked_original_operand_local_transport(source_contract_index target)
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _ worker_parent)(nested_dot_induction _ _ _ _ site)(original_parallel_count _ _ _ initialized)
 (nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax)parameters(session_schema _ session)output_position;
 worker_following:checked_scalar_store_following(nested_dot_postfix _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site)
}.
Definition certify_parallel_worker:option checked_parallel_worker.
Proof.
 destruct(certify_parallel_parent_chain default_admission_rules(source_contract_index target)
 (admitted_nested_initial_facts _ _ _ _(session_admission _ session))
 (parallel_original_root site)(parallel_original_row site)(parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)
 (original_parallel_rows _ _ _ initialized)(original_parallel_columns _ _ _ initialized))as[parent|];[|exact None].
 destruct(certify_parallel_local_template(product_cap:=product_cap)(session_original _ session)(source_contract_index target)
 (session_selector _ session)bound site syntax(original_parallel_extra site syntax)lanes)as[local|];[|exact None].
 destruct(certify_original_operand_local_transport default_admission_rules(source_contract_index target)
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _ parent)(nested_dot_induction _ _ _ _ site)(original_parallel_count _ _ _ initialized)
 (nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax)parameters(session_schema _ session)output_position)as[operands|];[|exact None].
 destruct(certify_scalar_store_following(nested_dot_postfix _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)
 (nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site))as[following|];[|exact None].
 exact(Some{|worker_parent:=parent;worker_local:=local;worker_operands:=operands;worker_following:=following|}).
Defined.
End Worker.
Definition original_parallel_worker {product_cap:half_product_cap} target session bound initialized lanes source
 (candidate:checked_original_parallel_candidate(product_cap:=product_cap)target session bound initialized lanes source):
 checked_parallel_worker(product_cap:=product_cap)target session bound initialized lanes source(original_parallel_phase_candidate target session bound initialized lanes source candidate).
Proof.
 refine {|worker_parent:=parallel_candidate_parent _ _ _ _ _ _ candidate|}.
 - exact(parallel_candidate_local _ _ _ _ _ _ candidate).
 - exact(parallel_candidate_operands _ _ _ _ _ _ candidate).
 - exact(parallel_candidate_following _ _ _ _ _ _ candidate).
Defined.
