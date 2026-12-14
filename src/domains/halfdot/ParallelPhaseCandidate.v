(** Finite phase admission for owned parallel programs with arbitrary checked local loops. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission NormalizedStructured NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext StaticAttributions.
From Kcert.Analyses Require Import execution.StructuredEquality admission.ArgumentAdmission admission.OwnedAttributionAdmission admission.AdmissionCertificate contextual.ContextualAdmission halfdot.HalfDotForm correspondence.CanonicalParallelParentAgreement readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax correspondence.CanonicalPostFactory correspondence.OwnedPostDispatch.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization NestedHalfDotSourceAdmission NestedHalfDotSourceFocus.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import boolean.OwnedBooleanEntryFactory.
From Kcert.Domains.halfdot Require Import OwnedParallelWriterSetup OwnedBooleanEventSourceFactory.
From Kcert.Domains.halfdot Require Import CanonicalImmutableOutput.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelLocalChecks.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
Section Candidate.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Let shape:=original_parallel_shape target session bound initialized lanes.
Let settings:=baseline_settings target shape.
Let iw:=source_contract_index target.
Let site:=initialized_nested_site _ _ _ initialized.
Let schema:=session_schema _ session.
Let operand_prefix:=half_dot_prefix(nested_dot_form _ _ _ _ site).
Let root:=parallel_original_root site.
Let row:=parallel_original_row site.
Let row_setup:=parallel_original_row_setup site.
Let column:=parallel_original_column site.
Let dot:=nested_dot_prefix _ _ _ _ site.
Let row_max:=original_parallel_rows _ _ _ initialized.
Let column_max:=original_parallel_columns _ _ _ initialized.
Let count_max:=original_parallel_count _ _ _ initialized.
Let output_position:=admitted_source_output_position _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized).
Let output_extent:=admitted_source_output_extent _ _ _ _ _ _ _(initialized_nested_controls _ _ _ initialized).
Record checked_parallel_phase_candidate:={
 phase_candidate_preparation:owned_source_preparation target source(session_selector _ session)shape;
 phase_candidate_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ phase_candidate_preparation)=
 source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session));
 phase_candidate_initial_facts:admission_facts;
 phase_candidate_syntax:boolean_block_protocol_syntax;
 phase_candidate_entry:checked_owned_boolean_entry settings
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))schema phase_candidate_initial_facts phase_candidate_syntax lanes;
 phase_candidate_protocol:checked_boolean_block_protocol iw(launch_context_scope shape)phase_candidate_initial_facts
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ phase_candidate_preparation)))operand_prefix phase_candidate_syntax;
 phase_candidate_post:checked_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ phase_candidate_protocol)
 (parallel_post_roles site phase_candidate_syntax lanes)(decoded_function_parameters(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))
 operand_prefix(protocol_post phase_candidate_syntax);
 phase_candidate_index:nat;phase_candidate_left:nat;phase_candidate_right:nat;
 phase_candidate_writer_origin:original_parallel_writer site=Some(phase_candidate_index,(phase_candidate_left,phase_candidate_right));
 phase_candidate_writer:checked_owned_parallel_writer_setup
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))
 (protocol_setup phase_candidate_syntax)(boolean_protocol_following phase_candidate_syntax)
 root row row_setup column dot(original_parallel_extra site phase_candidate_syntax)
 phase_candidate_index phase_candidate_left phase_candidate_right column_max;
 phase_candidate_events:checked_boolean_event_source settings
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ phase_candidate_preparation))schema phase_candidate_syntax
 (parallel_post_roles site phase_candidate_syntax lanes)operand_prefix
 (fold_right RegionDo(boolean_protocol_following phase_candidate_syntax)(original_parallel_extra site phase_candidate_syntax))
 phase_candidate_index column_max lanes output_position output_extent
}.
Definition certify_parallel_phase_candidate:option checked_parallel_phase_candidate.
Proof.
 destruct(certify_owned_source_preparation target source(session_selector _ session)shape)as[preparation|];[|exact None].
 set(kernel:=owned_preparation_kernel _ _ _ _ preparation).
 destruct(list_eq_dec(parallel_parameter_eq_dec)(decoded_function_parameters kernel)
 (source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session))))as[Signature|Different];[|exact None].
 destruct(derive_parameter_facts iw(source_contract_memory target)schema 0(decoded_function_parameters kernel))as[parameter_facts|];[|exact None].
 destruct(derive_owned_attribution_facts(source_contract_memory target)(decoded_function_attributions kernel)parameter_facts)as[initial_facts|];[|exact None].
 destruct(describe_parallel_boolean_protocol(decoded_body(decoded_function_region kernel)))as[syntax|];[|exact None].
 destruct(certify_owned_boolean_entry settings(decoded_function_attributions kernel)(decoded_function_parameters kernel)schema initial_facts syntax lanes)as[entry|];[|exact None].
 destruct(certify_boolean_block_protocol iw(launch_context_scope shape)(certify_contextual_launch_instruction iw shape)initial_facts
 (decoded_body(decoded_function_region kernel))operand_prefix syntax)as[protocol|];[|exact None].
 destruct(certify_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ protocol)(parallel_post_roles site syntax lanes)
 (decoded_function_parameters kernel)operand_prefix(protocol_post syntax))as[post|];[|exact None].
 destruct(original_parallel_writer site)as[[index[lhs rhs]]|]eqn:Writer;[|exact None].
 destruct(certify_owned_parallel_writer_setup(decoded_function_attributions kernel)(decoded_function_parameters kernel)
 (protocol_setup syntax)(boolean_protocol_following syntax)root row row_setup column dot(original_parallel_extra site syntax)index lhs rhs column_max)as[writer|];[|exact None].
 destruct(certify_boolean_event_source settings(decoded_function_parameters kernel)schema syntax(parallel_post_roles site syntax lanes)operand_prefix
 (fold_right RegionDo(boolean_protocol_following syntax)(original_parallel_extra site syntax))index column_max lanes output_position output_extent)as[events|];[|exact None].
 exact(Some{|phase_candidate_preparation:=preparation;phase_candidate_signature:=Signature;
 phase_candidate_initial_facts:=initial_facts;phase_candidate_syntax:=syntax;phase_candidate_entry:=entry;phase_candidate_protocol:=protocol;
 phase_candidate_post:=post;
 phase_candidate_index:=index;phase_candidate_left:=lhs;phase_candidate_right:=rhs;phase_candidate_writer_origin:=Writer;
 phase_candidate_writer:=writer;phase_candidate_events:=events|}).
Defined.
End Candidate.
Definition original_parallel_phase_candidate {product_cap:half_product_cap}
 target session bound initialized lanes source
 (candidate:checked_original_parallel_candidate(product_cap:=product_cap)target session bound initialized lanes source):
 checked_parallel_phase_candidate target session bound initialized lanes source:=
 {|phase_candidate_preparation:=parallel_candidate_preparation _ _ _ _ _ _ candidate;
 phase_candidate_signature:=parallel_candidate_signature _ _ _ _ _ _ candidate;
 phase_candidate_initial_facts:=parallel_candidate_initial_facts _ _ _ _ _ _ candidate;
 phase_candidate_syntax:=parallel_candidate_syntax _ _ _ _ _ _ candidate;
 phase_candidate_entry:=parallel_candidate_entry _ _ _ _ _ _ candidate;
 phase_candidate_protocol:=parallel_candidate_protocol _ _ _ _ _ _ candidate;
 phase_candidate_post:=parallel_candidate_post _ _ _ _ _ _ candidate;
 phase_candidate_index:=parallel_candidate_index _ _ _ _ _ _ candidate;
 phase_candidate_writer_origin:=parallel_candidate_writer_origin _ _ _ _ _ _ candidate;
 phase_candidate_writer:=parallel_candidate_writer _ _ _ _ _ _ candidate;
 phase_candidate_events:=parallel_candidate_events _ _ _ _ _ _ candidate;
 phase_candidate_left:=parallel_candidate_left _ _ _ _ _ _ candidate;
 phase_candidate_right:=parallel_candidate_right _ _ _ _ _ _ candidate|}.
