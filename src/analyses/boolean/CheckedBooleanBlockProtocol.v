(** * Finite admission constructor for an owned one-barrier publication template.
    The candidate shape and its setup, local loop, lane identity, and flag cast
    are checked once. Runtime caller inputs contain no execution certificate. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep FixedViews.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredEquality admission.PrimitivePrefixAdmissionControl prefix.PrimitivePrefixIdentityFrame readonly.ReadonlyTerminalLoopSafety readonly.ReadonlyValueSuffix readonly.ReadonlySuffixSafety execution.StructuredControlFrame publication.PublicationBindingFrame publication.ValidityPublicationValue execution.StructuredInputReadEvents base.SuffixSourceScope prefix.PurePrefix collective.BarrierViews.
From Kcert.Analyses Require Import boolean.BooleanLanePublication boolean.BooleanLanePublicationControl boolean.TypedBooleanPublication vector.LanePublicationControl.
Import ListNotations.
Record boolean_block_protocol_syntax := {
 protocol_setup:list structured_instruction;
 protocol_partial_view_id:nat;protocol_flag_view_id:nat;protocol_tid_id:nat;
 protocol_upper_id:nat;protocol_stride_id:nat;protocol_induction_id:nat;
 protocol_partial_argument:nat;protocol_validity_argument:nat;
 protocol_partial_initial:nat;protocol_validity_initial:nat;
 protocol_partial_result:nat;protocol_validity_result:nat;protocol_flag_word_result:nat;
 protocol_local_body:structured_region;
 protocol_barrier:barrier_operation;protocol_post:structured_region;
}.
Definition boolean_protocol_suffix syntax:=boolean_publication_region
 (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
 (protocol_validity_result syntax)(protocol_tid_id syntax)(protocol_barrier syntax)(protocol_post syntax).
Definition boolean_protocol_local syntax:=ForInstruction
 (protocol_tid_id syntax)(protocol_upper_id syntax)(protocol_stride_id syntax)(protocol_induction_id syntax)
 [protocol_partial_argument syntax;protocol_validity_argument syntax][protocol_partial_initial syntax;protocol_validity_initial syntax]
 [protocol_partial_result syntax;protocol_validity_result syntax]boolean_local_types(protocol_local_body syntax).
Definition boolean_protocol_source syntax:=fold_right RegionDo
 (RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))(protocol_setup syntax).
Record checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax := {
 protocol_source_identity:source=boolean_protocol_source syntax;
 protocol_local_fixed_views_checked:fixed_views_region(protocol_local_body syntax)=true;
 protocol_post_fixed_views_checked:fixed_views_region(protocol_post syntax)=true;
 protocol_source_views_checked:barrier_views_region source=true;
 protocol_barrier_declaration_checked:barrier_declaration_check(protocol_barrier syntax)=true;
 protocol_setup_pure_checked:forallb pure_prefix_instruction(protocol_setup syntax)=true;
 protocol_lane_writer_checked:physical_tid_prefixb(protocol_tid_id syntax)(protocol_setup syntax)=true;
 protocol_setup_operand_scope_checked:original_input_scopeb(fold_right RegionDo(RegionEnd ReturnExit[])(protocol_setup syntax))operand_prefix=true;
 protocol_operand_scope_checked:original_input_scopeb(protocol_local_body syntax)operand_prefix=true;
 protocol_setup_checked:checked_readonly_primitive_prefix iw scope initial_facts(protocol_setup syntax);
 protocol_lane_fact:admission_fact;
 protocol_lane_fact_present:admission_lookup(readonly_primitive_final_facts _ _ _ _ protocol_setup_checked)(protocol_tid_id syntax)=Some protocol_lane_fact;
 protocol_local_checked:checked_terminal_value_loop iw scope(readonly_primitive_final_facts _ _ _ _ protocol_setup_checked)
 (protocol_tid_id syntax)(protocol_upper_id syntax)(protocol_stride_id syntax)(protocol_induction_id syntax)
 [protocol_partial_argument syntax;protocol_validity_argument syntax][protocol_partial_initial syntax;protocol_validity_initial syntax]
 [protocol_partial_result syntax;protocol_validity_result syntax]boolean_local_types(protocol_local_body syntax);
 protocol_flag_checked:contextual_instruction_admission iw scope
 (terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ protocol_local_checked)
 (validity_word_instruction(protocol_flag_word_result syntax)(protocol_validity_result syntax));
 protocol_flag_fresh:admission_lookup(terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ protocol_local_checked)(protocol_flag_word_result syntax)=None;
}.
Definition certify_boolean_block_protocol iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 initial_facts source operand_prefix syntax:option(checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax).
Proof.
 destruct(structured_region_equalb source(boolean_protocol_source syntax))eqn:Source;[|exact None].
 destruct(fixed_views_region(protocol_local_body syntax))eqn:LocalFixed;[|exact None].
 destruct(fixed_views_region(protocol_post syntax))eqn:PostFixed;[|exact None].
 destruct(barrier_views_region source)eqn:SourceViews;[|exact None].
 destruct(barrier_declaration_check(protocol_barrier syntax))eqn:Declaration;[|exact None].
 destruct(forallb pure_prefix_instruction(protocol_setup syntax))eqn:Pure;[|exact None].
 destruct(physical_tid_prefixb(protocol_tid_id syntax)(protocol_setup syntax))eqn:Lane;[|exact None].
 destruct(original_input_scopeb(fold_right RegionDo(RegionEnd ReturnExit[])(protocol_setup syntax))operand_prefix)eqn:SetupOperand;[|exact None].
 destruct(original_input_scopeb(protocol_local_body syntax)operand_prefix)eqn:Operand;[|exact None].
 destruct(certify_readonly_primitive_prefix iw scope checker initial_facts(protocol_setup syntax))as[Setup|];[|exact None].
 destruct(admission_lookup(readonly_primitive_final_facts _ _ _ _ Setup)(protocol_tid_id syntax))as[LaneFact|]eqn:Known;[|exact None].
 destruct(certify_terminal_value_loop iw scope checker(readonly_primitive_final_facts _ _ _ _ Setup)
 (protocol_tid_id syntax)(protocol_upper_id syntax)(protocol_stride_id syntax)(protocol_induction_id syntax)
 [protocol_partial_argument syntax;protocol_validity_argument syntax][protocol_partial_initial syntax;protocol_validity_initial syntax]
 [protocol_partial_result syntax;protocol_validity_result syntax]boolean_local_types(protocol_local_body syntax))as[Local|];[|exact None].
 destruct(admission_lookup(terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ Local)(protocol_flag_word_result syntax))as[Old|]eqn:Fresh;[exact None|].
 destruct(checker(terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _ Local)
 (validity_word_instruction(protocol_flag_word_result syntax)(protocol_validity_result syntax)))as[Cast|];[|exact None].
 exact(Some{|protocol_source_identity:=proj1(structured_region_equalb_spec _ _)Source;
 protocol_local_fixed_views_checked:=LocalFixed;protocol_post_fixed_views_checked:=PostFixed;
 protocol_source_views_checked:=SourceViews;protocol_barrier_declaration_checked:=Declaration;protocol_setup_pure_checked:=Pure;protocol_lane_writer_checked:=Lane;
 protocol_setup_operand_scope_checked:=SetupOperand;protocol_operand_scope_checked:=Operand;protocol_setup_checked:=Setup;protocol_lane_fact:=LaneFact;protocol_lane_fact_present:=Known;
 protocol_local_checked:=Local;protocol_flag_checked:=Cast;protocol_flag_fresh:=Fresh|}).
Defined.
Definition boolean_protocol_final_facts iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax):=
 contextual_instruction_next _ _ _ _(protocol_flag_checked _ _ _ _ _ _ checked).
Lemma boolean_protocol_prefix_part :forall syntax,
 structured_region_part(RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))(boolean_protocol_source syntax).
Proof.
 intros syntax;unfold boolean_protocol_source;induction(protocol_setup syntax);cbn[fold_right];[constructor|apply StructuredPartNext;exact IHl].
Qed.
Definition boolean_protocol_runtime_sink iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)cfg context base env
 (Models:admission_environment_models iw cfg(execution_access_context context)base
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))env):=
 readonly_value_suffix iw cfg context base boolean_local_types[protocol_partial_result syntax;protocol_validity_result syntax]
 (boolean_protocol_suffix syntax)(readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))
 (terminal_loop_result_facts _ _ _ _ _ _ _ _ _ _ _ _(protocol_local_checked _ _ _ _ _ _ checked))env
 (terminal_loop_results_binding _ _ _ _ _ _ _ _ _ _ _ _(protocol_local_checked _ _ _ _ _ _ checked))Models.
Theorem checked_boolean_protocol_local_enters_publication :forall iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)cfg context base env memory
 (Models:admission_environment_models iw cfg(execution_access_context context)base
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))env)
 partial_view flag_view lane P,
 check_execution_context iw context=Returned tt ->environment_frame_property P ->P env ->
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view lane env ->
 exists active,step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))env FinishThread)memory=Returned(active,memory) /\
 typed_boolean_publication_control iw scope cfg context base(boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg context base env Models)source
 (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)
 (protocol_validity_result syntax)(protocol_tid_id syntax)partial_view flag_view lane(protocol_barrier syntax)(protocol_post syntax)
 (boolean_protocol_final_facts _ _ _ _ _ _ checked)memory active /\
 source_suffix_control(protocol_local_body syntax)[protocol_partial_result syntax;protocol_validity_result syntax](boolean_protocol_suffix syntax)env active /\
 structured_control_frame source P active.
Proof.
 intros iw scope initial_facts source operand_prefix syntax checked cfg context base env memory Models partial_view flag_view lane P Context Stable Property Bindings.
 destruct(checked_terminal_value_loop_step _ _ _ _ _ _ _ _ _ _ _ _(protocol_local_checked _ _ _ _ _ _ checked)
 cfg context base env memory(boolean_protocol_suffix syntax)Models Context)as[active[Step Local]].
 exists active;split;[exact Step|];split.
 - eapply TypedBooleanReadonly;[exact Local|].
   eapply actual_publication_binding_frame_step;[exact Context| |exact Step].
   unfold structured_control_frame;split.
   + rewrite(protocol_source_identity _ _ _ _ _ _ checked);apply boolean_protocol_prefix_part.
   + split;[exact Bindings|exact I].
 - split.
   + eapply actual_terminal_for_source_scope;[exact Context|constructor|exact Step].
   + eapply structured_control_step_frame;[exact Stable|exact Context| |exact Step].
     split;[rewrite(protocol_source_identity _ _ _ _ _ _ checked);apply boolean_protocol_prefix_part|split;[exact Property|exact I]].
Qed.
