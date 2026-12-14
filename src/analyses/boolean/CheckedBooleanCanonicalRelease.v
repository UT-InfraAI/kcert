(** * A real complete publication initializes the checked canonical suffix.
    The suffix retains its release memory as a common admission base. Later
    stores preserve that base by the proved initialized-memory extension. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame correspondence.OwnedOriginalEntryAgreement.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanCollectiveControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl.
Import ListNotations.
Section ReleaseBridge.
Variable iw:index_width.
Variable shape:launch_shape.
Variable initial_facts:admission_facts.
Variable source:structured_region.
Variable operand_prefix:list structured_instruction.
Variable syntax:boolean_block_protocol_syntax.
Variable checked:checked_boolean_block_protocol iw(launch_context_scope shape)initial_facts source operand_prefix syntax.
Variable roles:canonical_post_roles.
Variable parameters:list(nat*runtime_type).
Variable original_prefix:list structured_instruction.
Variable post_checked:checked_canonical_post iw shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)
 roles parameters original_prefix(protocol_post syntax).
Hypothesis PartialIdentity:canonical_partial_id roles=protocol_partial_view_id syntax.
Hypothesis FlagIdentity:canonical_flag_id roles=protocol_flag_view_id syntax.
Hypothesis TidIdentity:canonical_tid_id roles=protocol_tid_id syntax.

Definition checked_canonical_released_control cfg limits physical P memory control:=exists release initial,
 memory_initialized_extension release memory /\
 canonical_post_control iw shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)roles parameters original_prefix(protocol_post syntax)post_checked
 cfg limits physical release P initial control.

Theorem actual_published_pre_initializes_canonical_suffix :forall cfg limits physical base origin memory env partial_view flag_view P,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 memory_initialized_extension base memory ->
 checked_boolean_pre_control iw(launch_context_scope shape)cfg limits physical base initial_facts source operand_prefix syntax checked
 partial_view flag_view(P physical)origin memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view(canonical_extent roles) ->
 published_dense_word_array iw cfg memory partial_view(canonical_extent roles) ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view(canonical_extent roles) ->
 published_dense_word_array iw cfg memory flag_view(canonical_extent roles) ->
 checked_canonical_released_control cfg limits physical P memory(ThreadRunning ReturnExit[](protocol_post syntax)env FinishThread).
Proof.
 intros cfg limits physical base origin memory env partial_view flag_view P Context Y Z Initialized Pre PartialDense PartialPublished FlagDense FlagPublished.
 destruct(checked_boolean_pre_barrier_environment _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ Pre)as[Models[Frame[Bindings[PartialWord FlagWord]]]].
 destruct Bindings as[Partial[Flag Tid]].
 exists memory,env;split;[apply memory_initialized_extension_refl|].
 eapply canonical_post_release_initial with(first:=base)(partial_view:=partial_view)(flag_view:=flag_view).
 - exact Models.
 - exact Initialized.
 - rewrite PartialIdentity;exact Partial.
 - rewrite FlagIdentity;exact Flag.
 - rewrite TidIdentity.
   assert(Valid:launch_context_valid limits physical)by(exact(proj2(check_physical_execution_context_sound _ _ _ Context))).
   rewrite <-(one_dimensional_thread_identity _ _ Valid Y Z)in Tid;exact Tid.
 - exact Frame.
 - exact PartialDense.
 - exact PartialPublished.
 - exact FlagDense.
 - exact FlagPublished.
Qed.

Theorem checked_canonical_release_memory_frame :forall cfg limits physical P memory final control,
 checked_canonical_released_control cfg limits physical P memory control ->memory_initialized_extension memory final ->
 checked_canonical_released_control cfg limits physical P final control.
Proof.
 intros cfg limits physical P memory final control[release[initial[Initialized Cap]]]Extension.
 exists release,initial;split;[eapply memory_initialized_extension_trans;eassumption|exact Cap].
Qed.

Theorem checked_canonical_released_progress :forall cfg limits physical P memory control,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->checked_canonical_released_control cfg limits physical P memory control ->control<>ThreadFinished ->
 exists active final,step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\
 checked_canonical_released_control cfg limits physical P final active.
Proof.
 intros cfg limits physical P memory control Scope Context Stable[release[initial[Initialized Cap]]]Unfinished.
 destruct(canonical_post_control_progress _ _ _ _ _ _ _ post_checked _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Unfinished)
 as[active[final[Step[Next Extension]]]];exists active,final;split;[exact Step|exists release,initial;split;assumption].
Qed.

Theorem checked_canonical_released_thread_step_preserves :forall cfg limits physical P memory control active final,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->checked_canonical_released_control cfg limits physical P memory control ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) ->
 checked_canonical_released_control cfg limits physical P final active.
Proof.
 intros cfg limits physical P memory control active final Scope Context Stable[release[initial[Initialized Cap]]]Step.
 destruct(canonical_post_control_step_preserves _ _ _ _ _ _ _ post_checked _ _ _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Step)as[Next Extension].
 exists release,initial;split;assumption.
Qed.

Theorem checked_canonical_released_positive :forall cfg limits physical P memory control,
 checked_canonical_released_control cfg limits physical P memory control ->Kcert.Spec.machine.ThreadRank.control_positive control.
Proof.
 intros cfg limits physical P memory control[release[initial[Initialized Cap]]];eapply canonical_post_control_positive;exact Cap.
Qed.

Theorem checked_canonical_released_collective_progress :forall settings capabilities physical P memory control generation,
 iw=launch_index_width(settings_limits settings) ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)physical=Returned tt ->
 launch_context_scope shape(PhysicalContext(settings_limits settings)physical) ->
 environment_frame_property(P physical) ->
 checked_canonical_released_control(settings_memory settings)(settings_limits settings)physical P memory control ->control<>ThreadFinished ->
 exists next final,step_collective_thread settings capabilities
 {|collective_thread:={|thread_context:=physical;thread_state:=control|};collective_generation:=generation;collective_wait:=None|}memory=Returned(next,final) /\
 checked_canonical_released_control(settings_memory settings)(settings_limits settings)physical P final(thread_state(collective_thread next)).
Proof.
 intros settings capabilities physical P memory control generation Width Bound Scope Stable Cap Unfinished.
 destruct(checked_canonical_released_progress _ _ _ _ _ _ Scope ltac:(rewrite Width;exact(Kcert.Analyses.admission.MappedCollectiveAdmission.bound_context_execution _ _ _ Bound))Stable Cap Unfinished)
 as[active[final[Step Next]]];eexists _,final;split;[eapply actual_normal_thread_step_lifts_collective;[exact Bound|rewrite <-Width;exact Step]|exact Next].
Qed.

Theorem checked_canonical_released_collective_step_preserves :forall settings capabilities physical P memory thread next final,
 iw=launch_index_width(settings_limits settings) ->thread_context(collective_thread thread)=physical ->
 launch_context_scope shape(PhysicalContext(settings_limits settings)physical)->check_execution_context iw(PhysicalContext(settings_limits settings)physical)=Returned tt ->
 environment_frame_property(P physical)->
 checked_canonical_released_control(settings_memory settings)(settings_limits settings)physical P memory(thread_state(collective_thread thread)) ->
 step_collective_thread settings capabilities thread memory=Returned(next,final) ->
 checked_canonical_released_control(settings_memory settings)(settings_limits settings)physical P final(thread_state(collective_thread next)).
Proof.
 intros settings capabilities physical P memory thread next final Width Physical Scope Context Stable Cap Step.
 destruct(actual_collective_step_arrival_or_thread_step _ _ _ _ _ _ Step)as[[Same Memory]|Actual].
 - subst final;rewrite Same;exact Cap.
 - rewrite Physical,<-Width in Actual;eapply checked_canonical_released_thread_step_preserves;eassumption.
Qed.
End ReleaseBridge.
