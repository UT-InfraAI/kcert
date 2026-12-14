(** Finite numerical entry checks retain source names and exact leader setup. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses Require Import halfdot.FP32LocalSyntax halfdot.GuardedHalfDotSyntax.
From Kcert.Domains.halfdot Require Import CheckedLocalProtocolBindings.
From Kcert.Analyses Require Import correspondence.OriginalSourceControls execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory correspondence.OwnedPostDispatch execution.StructuredEquality memory.ModeledExactReadset contextual.ContextualValuePrefix.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotContextInitialization.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate NestedHalfDotSourceAdmission OriginalParallelEntryFreshness CheckedParallelOutputBindings.
From Kcert.Analyses Require Import halfdot.CapacityDotHeadroom.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_local_source_protocol := (checked_local_source_protocol (product_cap:=product_cap)).
Local Notation checked_original_parallel_entry := (checked_original_parallel_entry (product_cap:=product_cap)).
Local Notation checked_parallel_local_template := (checked_parallel_local_template (product_cap:=product_cap)).
Local Notation local_parallel_body := (local_parallel_body (product_cap:=product_cap)).
Local Notation local_parallel_induction := (local_parallel_induction (product_cap:=product_cap)).
Local Notation local_parallel_negative := (local_parallel_negative (product_cap:=product_cap)).
Local Notation local_parallel_partial_carry := (local_parallel_partial_carry (product_cap:=product_cap)).
Local Notation local_parallel_positive := (local_parallel_positive (product_cap:=product_cap)).
Local Notation local_parallel_stride_query := (local_parallel_stride_query (product_cap:=product_cap)).
Local Notation local_parallel_tid_query := (local_parallel_tid_query (product_cap:=product_cap)).
Local Notation local_parallel_true := (local_parallel_true (product_cap:=product_cap)).
Local Notation local_parallel_upper := (local_parallel_upper (product_cap:=product_cap)).
Local Notation local_parallel_validity_carry := (local_parallel_validity_carry (product_cap:=product_cap)).
Local Notation local_parallel_zero := (local_parallel_zero (product_cap:=product_cap)).
Local Notation local_protocol_body := (local_protocol_body (product_cap:=product_cap)).
Local Notation local_protocol_carry := (local_protocol_carry (product_cap:=product_cap)).
Local Notation local_protocol_induction := (local_protocol_induction (product_cap:=product_cap)).
Local Notation local_protocol_lane := (local_protocol_lane (product_cap:=product_cap)).
Local Notation local_protocol_negative := (local_protocol_negative (product_cap:=product_cap)).
Local Notation local_protocol_positive := (local_protocol_positive (product_cap:=product_cap)).
Local Notation local_protocol_seed := (local_protocol_seed (product_cap:=product_cap)).
Local Notation local_protocol_stride := (local_protocol_stride (product_cap:=product_cap)).
Local Notation local_protocol_true := (local_protocol_true (product_cap:=product_cap)).
Local Notation local_protocol_upper := (local_protocol_upper (product_cap:=product_cap)).
Local Notation local_protocol_validity := (local_protocol_validity (product_cap:=product_cap)).
Local Notation original_entry_candidate := (original_entry_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_post := (parallel_candidate_post (product_cap:=product_cap)).
Local Notation parallel_candidate_protocol := (parallel_candidate_protocol (product_cap:=product_cap)).
Local Notation parallel_candidate_syntax := (parallel_candidate_syntax (product_cap:=product_cap)).
Definition parallel_local_template_source_protocol source iw selector bound
 (site:checked_nested_original_half_dot_site source iw selector bound)syntax extra lanes
 (checked:checked_parallel_local_template source iw selector bound site syntax extra lanes):
 checked_local_source_protocol syntax(nested_dot_induction _ _ _ _ site)(nested_dot_form _ _ _ _ site)
 (parallel_guard_ids syntax)(nested_dot_upper _ _ _ _ site).
Proof.
 refine{|Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_induction:=local_parallel_induction _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_carry:=local_parallel_partial_carry _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_validity:=local_parallel_validity_carry _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_upper:=local_parallel_upper _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_body:=local_parallel_body _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_seed:=local_parallel_zero _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_true:=local_parallel_true _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_negative:=local_parallel_negative _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_positive:=local_parallel_positive _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_stride:=local_parallel_stride_query _ _ _ _ _ _ _ _ checked;
 Kcert.Domains.halfdot.CheckedLocalProtocolBindings.local_protocol_lane:=local_parallel_tid_query _ _ _ _ _ _ _ _ checked|}.
Defined.
Section NumericalChecks.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable entry:checked_original_parallel_entry target session bound initialized lanes source.
Let candidate:=original_entry_candidate _ _ _ _ _ _ entry.
Let site:=initialized_nested_site _ _ _ initialized.
Let syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate.
Let post:=canonical_dispatch _ _ _ _ _ _ _(parallel_candidate_post _ _ _ _ _ _ candidate).
Record checked_original_parallel_numerical_entry:={
 original_numerical_setup:checked_parallel_output_bindings(source_contract_index target)(protocol_setup syntax)(parallel_output_ids site syntax)lanes;
 original_numerical_publication_readset:result_ids_disjointb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 [protocol_partial_result syntax;protocol_validity_result syntax;protocol_flag_word_result syntax]=true;
 original_numerical_publication_absence_closed:admission_absence_closedb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 (boolean_protocol_setup_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate))
 (boolean_protocol_final_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate))=true;
 original_numerical_guard_readset:result_ids_disjointb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 (runtime_prefix_result_ids(postrelease_prefix _ _ _ _ post))=true;
 original_numerical_absence_closed:admission_absence_closedb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 (boolean_protocol_setup_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate))
 (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ post))=true;
 original_numerical_terminal_post:postrelease_following _ _ _ _ post=RegionEnd ReturnExit[];
 original_numerical_column_pitch:original_index_lower(admitted_source_columns _ _ _ _ _ _ _ (initialized_nested_controls _ _ _ initialized))=original_parallel_columns _ _ _ initialized;
 original_numerical_count_limit:capacity_product_guardb product_cap (Z.to_nat(original_parallel_count _ _ _ initialized))=true
}.
Definition certify_original_parallel_numerical_entry:option checked_original_parallel_numerical_entry.
Proof.
 destruct(certify_parallel_output_bindings(source_contract_index target)(protocol_setup syntax)(parallel_output_ids site syntax)lanes)as[setup|];[|exact None].
 destruct(result_ids_disjointb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 [protocol_partial_result syntax;protocol_validity_result syntax;protocol_flag_word_result syntax])eqn:Publication;[|exact None].
 destruct(admission_absence_closedb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 (boolean_protocol_setup_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate))
 (boolean_protocol_final_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate)))eqn:PublicationAbsence;[|exact None].
 destruct(result_ids_disjointb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))(runtime_prefix_result_ids(postrelease_prefix _ _ _ _ post)))eqn:Guards;[|exact None].
 destruct(admission_absence_closedb(original_operand_entry_ids(nested_dot_form _ _ _ _ site))
 (boolean_protocol_setup_facts _ _ _ _ _ _(parallel_candidate_protocol _ _ _ _ _ _ candidate))
 (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _ post)))eqn:Absence;[|exact None].
 destruct(structured_region_eq_dec(postrelease_following _ _ _ _ post)(RegionEnd ReturnExit[]))as[Terminal|Different];[|exact None].
 destruct(Z.eq_dec(original_index_lower(admitted_source_columns _ _ _ _ _ _ _ (initialized_nested_controls _ _ _ initialized)))(original_parallel_columns _ _ _ initialized))as[Pitch|Different];[|exact None].
 destruct(capacity_product_guardb product_cap (Z.to_nat(original_parallel_count _ _ _ initialized)))eqn:Limit;[|exact None].
 exact(Some{|original_numerical_setup:=setup;original_numerical_publication_readset:=Publication;original_numerical_publication_absence_closed:=PublicationAbsence;original_numerical_guard_readset:=Guards;
 original_numerical_absence_closed:=Absence;original_numerical_terminal_post:=Terminal;original_numerical_column_pitch:=Pitch;original_numerical_count_limit:=Limit|}).
Defined.
End NumericalChecks.

End CapacityProductCap.
