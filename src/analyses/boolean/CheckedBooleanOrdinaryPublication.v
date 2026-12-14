(** A finite checked local For constructs its actual numerical result and
    publishes those exact bits before waiting at the barrier. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryTotality Memref LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import contextual.ContextualAdmission memory.RankOneAccess admission.IndexSequenceAdmission admission.LoopAdmission admission.MappedLoopAdmission readonly.ReadonlyTerminalLoopSafety readonly.ReadonlyValueSuffix admission.PrimitivePrefixAdmissionControl publication.BlockWordPublication prefix.PurePrefix prefix.PureIdentityPrefixExecution prefix.PrimitivePrefixIdentityFrame execution.IterationFootprints execution.StructuredBindingFrame publication.PublicationBindingFrame publication.ValidityPublicationValue execution.TerminalValueLoopExecution.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.BooleanLanePublication boolean.BooleanLanePublicationControl vector.LanePublicationControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import boolean.ExactBooleanPublication.
Import ListNotations.
Definition boolean_local_ordinary_budget iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax):=
 contextual_instruction_budget _ _ _ _(checked_terminal_loop_instruction _ _ _ _ _ _ _ _ _ _ _ _(protocol_local_checked _ _ _ _ _ _ checked)).
Definition ordinary_boolean_publication_evidence iw cfg context syntax env memory fuel partial_view flag_view lane:Prop:=
 exists lower upper stride initial raw flag local waiting final,
 env(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index lower)) /\env(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index upper)) /\
 env(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index stride)) /\lookup_bindings env[protocol_partial_initial syntax;protocol_validity_initial syntax]=Returned initial /\
 (0<=lower<scalar_half iw Index)%Z /\(0<=upper<scalar_half iw Index)%Z /\(0<stride<scalar_half iw Index)%Z /\
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)(boolean_protocol_local syntax)env memory=Returned(local,memory) /\
 run_runtime_for fuel iw boolean_local_types(ordinary_terminal_loop_body fuel iw cfg context env(protocol_induction_id syntax)
 [protocol_partial_argument syntax;protocol_validity_argument syntax]boolean_local_types(protocol_local_body syntax))lower upper stride initial memory=
 Returned([FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)],memory) /\
 bind_runtime_values env[protocol_partial_result syntax;protocol_validity_result syntax]
 [FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)]=Returned local /\
 floating_raw_valid Binary32 raw /\value_well_formed iw(Bits(Integer W1)flag) /\
 thread_execution iw cfg context(ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))env FinishThread)memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)waiting)final /\
 memory_initialized_extension memory final /\initialized_word cfg final(view_allocation partial_view)(4*lane)raw /\
 initialized_word cfg final(view_allocation flag_view)(4*lane)flag /\waiting(protocol_flag_word_result syntax)=Some(ScalarBinding(Bits(Integer W32)flag)) /\(flag=0%Z\/flag=1%Z).
Theorem checked_boolean_ordinary_publication_prefix:forall iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)cfg context base env memory fuel partial_view flag_view extent lane
 (Models:admission_environment_models iw cfg(execution_access_context context)base
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))env),
 scope context->check_execution_context iw context=Returned tt->memory_initialized_extension base memory->
 (N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat->
 dense_owned_word_access iw cfg(execution_access_context context)memory partial_view extent->dense_owned_word_access iw cfg(execution_access_context context)memory flag_view extent->
 view_allocation partial_view<>view_allocation flag_view->(0<=lane<extent)%Z->
 publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view lane env->
 ordinary_boolean_publication_evidence iw cfg context syntax env memory fuel partial_view flag_view lane.
Proof.
 intros iw scope initial_facts source operand_prefix syntax checked cfg context base env memory fuel partial_view flag_view extent lane Models Scope Context Extension Budget PartialDense FlagDense Different Range Bindings.
 unfold ordinary_boolean_publication_evidence.
 pose(Loop:=protocol_local_checked _ _ _ _ _ _ checked).
 destruct(checked_terminal_loop_actual_evaluation _ _ _ _ _ _ _ _ _ _ _ _ Loop cfg context base env memory fuel Scope Context Models Extension Budget)as[local[Execute LocalModels]].
 destruct(checked_mapped_loop_geometry _ _ _ _ _ _ _ _ _ _(terminal_loop_geometry_checked _ _ _ _ _ _ _ _ _ _ _ _ Loop)Models)
 as[lower[upper[Lower[Upper[Stride[LowerBits[UpperBits[StrideBits[LowerRange[LowerBound[UpperRange[Step Last]]]]]]]]]]]].
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _(terminal_loop_initial_checked _ _ _ _ _ _ _ _ _ _ _ _ Loop)Models)as[initial[Initial InitialDefined]].
 destruct(actual_bound_terminal_loop_runtime_result fuel iw cfg context _ _ _ _ _ _ _ _ _ env memory local lower upper(geometry_step(terminal_loop_geometry _ _ _ _ _ _ _ _ _ _ _ _ Loop))initial
 Context Lower Upper Stride Initial Execute)as[returned[Run Bind]].
 destruct(checked_value_suffix_ready_values iw cfg context base(boolean_protocol_runtime_sink _ _ _ _ _ _ checked cfg context base env Models)local LocalModels)as[values[Lookup Defined]].
 pose proof(successful_runtime_results_readback _ _ _ _ Bind)as Readback;change(lookup_bindings local[protocol_partial_result syntax;protocol_validity_result syntax]=Returned values)in Lookup;rewrite Lookup in Readback;injection Readback as Same;subst returned.
 destruct(boolean_local_results_actual_words iw values Defined)as[raw[flag[Values[Raw Flag]]]];subst values.
 destruct(actual_lookup_boolean_words _ _ _ _ _ Lookup)as[PartialValue ValidityValue].
 assert(Fresh:local(protocol_flag_word_result syntax)=None)by(eapply modeled_validity_word_freshness;[exact LocalModels|exact(protocol_flag_fresh _ _ _ _ _ _ checked)]).
 assert(LocalBindings:publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view lane local).
 { destruct Bindings as[Partial[FlagView Tid]];unfold publication_bindings;repeat split;eapply structured_instruction_preserves_existing;[exact Execute|exact Partial|exact Execute|exact FlagView|exact Execute|exact Tid]. }
 destruct(exact_boolean_extension_and_two_publications iw cfg context memory partial_view flag_view extent lane raw flag
 (protocol_partial_view_id syntax)(protocol_partial_result syntax)(protocol_flag_view_id syntax)(protocol_flag_word_result syntax)(protocol_validity_result syntax)(protocol_tid_id syntax)(protocol_barrier syntax)(protocol_post syntax)local
 Context PartialDense FlagDense Different Range Raw Flag Fresh LocalBindings PartialValue ValidityValue)as[waiting[final[Published[Initialized[PartialReady[FlagReady[Word Boolean]]]]]]].
 assert(LocalExecution:thread_execution iw cfg context(ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))env FinishThread)memory
 (ThreadRunning ReturnExit[](boolean_protocol_suffix syntax)local FinishThread)memory).
 { eapply actual_terminal_loop_evaluation_has_thread_prefix;[exact Context|exact Execute]. }
 assert(Full:thread_execution iw cfg context(ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))env FinishThread)memory
 (publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)waiting)final)by(eapply thread_execution_trans;[exact LocalExecution|exact Published]).
 rewrite(signed_nonnegative_index iw lower ltac:(lia)),(signed_nonnegative_index iw upper ltac:(lia)),
 (signed_nonnegative_index iw(geometry_step(terminal_loop_geometry _ _ _ _ _ _ _ _ _ _ _ _ Loop))ltac:(lia))in Run.
 exists lower,upper,(geometry_step(terminal_loop_geometry _ _ _ _ _ _ _ _ _ _ _ _ Loop)),initial,raw,flag,local,waiting,final.
 unfold floating_raw_valid in Raw;unfold value_well_formed in Flag;repeat split;try assumption;lia.
Qed.

Theorem checked_boolean_ordinary_pre_prefix:forall iw scope initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol iw scope initial_facts source operand_prefix syntax)cfg limits physical base env memory fuel partial_view flag_view extent
 (Models:admission_environment_models iw cfg(physical_access_context physical)base initial_facts env),
 scope(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->memory_initialized_extension base memory->
 (N.to_nat(boolean_local_ordinary_budget _ _ _ _ _ _ checked)<=fuel)%nat->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view extent->dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view extent->
 view_allocation partial_view<>view_allocation flag_view->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z->
 env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view)->env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view)->
 physical_tid_pending(protocol_tid_id syntax)physical env->
 exists setup_env,eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)env=Returned setup_env /\
 admission_environment_models iw cfg(physical_access_context physical)base(readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))setup_env /\
 thread_execution iw cfg(PhysicalContext limits physical)(ThreadRunning ReturnExit[]source env FinishThread)memory
 (ThreadRunning ReturnExit[](RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))setup_env FinishThread)memory /\
 ordinary_boolean_publication_evidence iw cfg(PhysicalContext limits physical)syntax setup_env memory fuel partial_view flag_view
 (Z.of_N(context_thread(physical_access_context physical))).
Proof.
 intros iw scope initial_facts source operand_prefix syntax checked cfg limits physical base env memory fuel partial_view flag_view extent Models Scope Context Y Z Extension Budget PartialDense FlagDense Different Range Partial Flag Pending.
 destruct(actual_pure_identity_prefix_total iw scope initial_facts(protocol_setup syntax)
 (readonly_primitive_final_facts _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))
 (readonly_primitive_prefix_tree _ _ _ _(protocol_setup_checked _ _ _ _ _ _ checked))cfg limits physical base env memory
 (RegionDo(boolean_protocol_local syntax)(boolean_protocol_suffix syntax))(protocol_tid_id syntax)Scope Context Y Z
 (protocol_setup_pure_checked _ _ _ _ _ _ checked)(protocol_lane_writer_checked _ _ _ _ _ _ checked)Models Extension Pending)
 as[setup_env[History[SetupModels[SetupPending SetupExecution]]]].
 assert(Tid:setup_env(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical)))))).
 { destruct SetupPending as[Absent|Present];[|exact Present].
   pose proof(SetupModels(protocol_tid_id syntax))as Binding;rewrite(protocol_lane_fact_present _ _ _ _ _ _ checked)in Binding;destruct Binding as[value[Present Modeled]];congruence. }
 assert(Bindings:publication_bindings(protocol_partial_view_id syntax)(protocol_flag_view_id syntax)(protocol_tid_id syntax)partial_view flag_view
 (Z.of_N(context_thread(physical_access_context physical)))setup_env).
 { unfold publication_bindings;split;[eapply pure_prefix_preserves_existing;[exact History|exact Partial]|];split;[eapply pure_prefix_preserves_existing;[exact History|exact Flag]|exact Tid]. }
 exists setup_env;split;[exact History|];split;[exact SetupModels|];split.
 - rewrite(protocol_source_identity _ _ _ _ _ _ checked);exact SetupExecution.
 - eapply checked_boolean_ordinary_publication_prefix;[exact SetupModels|exact Scope|exact Context|exact Extension|exact Budget|exact PartialDense|exact FlagDense|exact Different|exact Range|exact Bindings].
Qed.
