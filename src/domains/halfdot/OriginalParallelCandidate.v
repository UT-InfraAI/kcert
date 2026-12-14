(** Finite candidate construction binds the retained original source to owned
    decode, entry, protocol, post, writer and numerical-site certificates. *)
From Kcert.Analyses.base Require Import Deciders.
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
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation certify_parallel_local_template := (certify_parallel_local_template (product_cap:=product_cap)).
Local Notation checked_parallel_local_template := (checked_parallel_local_template (product_cap:=product_cap)).
Local Notation original_parallel_proposal := (original_parallel_proposal (product_cap:=product_cap)).
Definition original_parallel_shape target session bound(initialized:compiled_halfdot_initialization target session bound)lanes:launch_shape:=
 {|launch_grid:={|dim_x:=original_parallel_columns _ _ _ initialized;dim_y:=original_parallel_rows _ _ _ initialized;dim_z:=1|};
 launch_block:={|dim_x:=lanes;dim_y:=1;dim_z:=1|}|}.
Definition original_parallel_extra{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound)syntax:=
 skipn(length(canonical_parallel_parent_prefix(parallel_original_root site)(parallel_original_row site)(parallel_original_row_setup site)
 (parallel_original_column site)(nested_dot_prefix _ _ _ _ site)))(protocol_setup syntax).
Definition parallel_parameter_eq_dec(first second:nat*runtime_type):{first=second}+{first<>second}.
Proof. kdec. Defined.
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
Record checked_original_parallel_candidate:={
 parallel_candidate_original_proposal:original_parallel_proposal target session bound initialized lanes=Some source;
 parallel_candidate_preparation:owned_source_preparation target source(session_selector _ session)shape;
 parallel_candidate_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation)=
 source_stage_parameters _ _ _ _(SerialSourceStage(session_admission _ session));
 parallel_candidate_initial_facts:admission_facts;
 parallel_candidate_syntax:boolean_block_protocol_syntax;
 parallel_candidate_entry:checked_owned_boolean_entry settings
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))schema parallel_candidate_initial_facts parallel_candidate_syntax lanes;
 parallel_candidate_protocol:checked_boolean_block_protocol iw(launch_context_scope shape)parallel_candidate_initial_facts
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation)))operand_prefix parallel_candidate_syntax;
 parallel_candidate_post:checked_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ parallel_candidate_protocol)
 (parallel_post_roles site parallel_candidate_syntax lanes)(decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))
 operand_prefix(protocol_post parallel_candidate_syntax);
 parallel_candidate_parent:checked_parallel_parent_chain iw(admitted_nested_initial_facts _ _ _ _(session_admission _ session))root row row_setup column dot row_max column_max;
 parallel_candidate_local:checked_parallel_local_template(session_original _ session)iw(session_selector _ session)bound site parallel_candidate_syntax
 (original_parallel_extra site parallel_candidate_syntax)lanes;
 parallel_candidate_operands:checked_original_operand_local_transport iw
 (parallel_chain_next_facts _ _ _ _ _ _ _ _ _ parallel_candidate_parent)(nested_dot_induction _ _ _ _ site)count_max(nested_dot_form _ _ _ _ site)
 (parallel_guard_ids parallel_candidate_syntax)(decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))schema output_position;
 parallel_candidate_following:checked_scalar_store_following(nested_dot_postfix _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site);
 parallel_candidate_output:checked_canonical_immutable_output iw(parallel_chain_next_facts _ _ _ _ _ _ _ _ _ parallel_candidate_parent)count_max
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))schema output_position
 (parallel_output_ids site parallel_candidate_syntax)(nested_original_half_dot_instruction site)(parallel_original_following site)
 (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ parallel_candidate_post));
 parallel_candidate_index:nat;parallel_candidate_left:nat;parallel_candidate_right:nat;
 parallel_candidate_writer_origin:original_parallel_writer site=Some(parallel_candidate_index,(parallel_candidate_left,parallel_candidate_right));
 parallel_candidate_writer:checked_owned_parallel_writer_setup
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))
 (protocol_setup parallel_candidate_syntax)(boolean_protocol_following parallel_candidate_syntax)
 root row row_setup column dot(original_parallel_extra site parallel_candidate_syntax)
 parallel_candidate_index parallel_candidate_left parallel_candidate_right column_max;
 parallel_candidate_events:checked_boolean_event_source settings
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ parallel_candidate_preparation))schema parallel_candidate_syntax
 (parallel_post_roles site parallel_candidate_syntax lanes)operand_prefix
 (fold_right RegionDo(boolean_protocol_following parallel_candidate_syntax)(original_parallel_extra site parallel_candidate_syntax))
 parallel_candidate_index column_max lanes output_position output_extent
}.
Definition certify_original_parallel_candidate(Proposal:original_parallel_proposal target session bound initialized lanes=Some source):option checked_original_parallel_candidate.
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
 destruct(certify_parallel_parent_chain default_admission_rules iw(admitted_nested_initial_facts _ _ _ _(session_admission _ session))
 root row row_setup column dot row_max column_max)as[parent|];[|exact None].
 destruct(certify_parallel_local_template(session_original _ session)iw(session_selector _ session)bound site syntax(original_parallel_extra site syntax)lanes)as[local|];[|exact None].
 destruct(certify_original_operand_local_transport default_admission_rules iw(parallel_chain_next_facts _ _ _ _ _ _ _ _ _ parent)
 (nested_dot_induction _ _ _ _ site)count_max(nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax)
 (decoded_function_parameters kernel)schema output_position)as[operands|];[|exact None].
 destruct(certify_scalar_store_following(nested_dot_postfix _ _ _ _ site)(nested_dot_truncated _ _ _ _ site)(nested_dot_output_view _ _ _ _ site)(nested_dot_output_indices _ _ _ _ site))as[following|];[|exact None].
 destruct(certify_canonical_immutable_output default_admission_rules iw(parallel_chain_next_facts _ _ _ _ _ _ _ _ _ parent)count_max
 (decoded_function_parameters kernel)schema output_position(parallel_output_ids site syntax)(nested_original_half_dot_instruction site)(parallel_original_following site)
 (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ post)))as[output|];[|exact None].
 destruct(original_parallel_writer site)as[[index[lhs rhs]]|]eqn:Writer;[|exact None].
 destruct(certify_owned_parallel_writer_setup(decoded_function_attributions kernel)(decoded_function_parameters kernel)
 (protocol_setup syntax)(boolean_protocol_following syntax)root row row_setup column dot(original_parallel_extra site syntax)index lhs rhs column_max)as[writer|];[|exact None].
 destruct(certify_boolean_event_source settings(decoded_function_parameters kernel)schema syntax(parallel_post_roles site syntax lanes)operand_prefix
 (fold_right RegionDo(boolean_protocol_following syntax)(original_parallel_extra site syntax))index column_max lanes output_position output_extent)as[events|];[|exact None].
 exact(Some{|parallel_candidate_original_proposal:=Proposal;parallel_candidate_preparation:=preparation;parallel_candidate_signature:=Signature;
 parallel_candidate_initial_facts:=initial_facts;parallel_candidate_syntax:=syntax;parallel_candidate_entry:=entry;parallel_candidate_protocol:=protocol;
 parallel_candidate_post:=post;parallel_candidate_parent:=parent;parallel_candidate_local:=local;parallel_candidate_operands:=operands;parallel_candidate_following:=following;parallel_candidate_output:=output;
 parallel_candidate_index:=index;parallel_candidate_left:=lhs;parallel_candidate_right:=rhs;parallel_candidate_writer_origin:=Writer;
 parallel_candidate_writer:=writer;parallel_candidate_events:=events|}).
Defined.
End Candidate.
Definition prepare_original_parallel_candidate target session bound(initialized:compiled_halfdot_initialization target session bound)lanes:
 option{source:normalized_module &checked_original_parallel_candidate target session bound initialized lanes source}.
Proof.
 destruct(original_parallel_proposal target session bound initialized lanes)as[source|]eqn:Proposed;[|exact None].
 destruct(certify_original_parallel_candidate target session bound initialized lanes source Proposed)as[checked|];[|exact None].
 exact(Some(existT _ source checked)).
Defined.

End CapacityProductCap.
