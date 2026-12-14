(** Actual release retains the source rectangle used by the checked output guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier Trace.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.StructuredControlFrame correspondence.OwnedOriginalEntryAgreement.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl boolean.CheckedBooleanCollectiveControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
From Kcert.Analyses Require Import correspondence.CanonicalPostControl execution.SelectedCanonicalControl publication.PublishedAdmissionUpgrade.
From Kcert.Analyses Require Import boolean.CheckedBooleanCanonicalRelease.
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

Definition checked_selected_released_control cfg limits physical P batch batch_upper column column_upper memory control:=exists release initial,
 memory_initialized_extension release memory /\
 selected_canonical_post_control iw shape(boolean_protocol_final_facts _ _ _ _ _ _ checked)roles parameters original_prefix(protocol_post syntax)post_checked
 cfg limits physical release P initial batch batch_upper column column_upper control.

Theorem actual_published_pre_initializes_selected_suffix :forall cfg limits physical base origin memory env partial_view flag_view P batch batch_upper column column_upper,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->
 memory_initialized_extension base memory ->
 checked_boolean_pre_control iw(launch_context_scope shape)cfg limits physical base initial_facts source operand_prefix syntax checked
 partial_view flag_view(P physical)origin memory(publication_barrier_control(protocol_barrier syntax)(protocol_post syntax)env) ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory partial_view(canonical_extent roles) ->
 published_dense_word_array iw cfg memory partial_view(canonical_extent roles) ->
 dense_owned_word_access iw cfg(physical_access_context physical)memory flag_view(canonical_extent roles) ->
 published_dense_word_array iw cfg memory flag_view(canonical_extent roles) ->
 selected_coordinate_bindings roles batch batch_upper column column_upper env ->
 checked_selected_released_control cfg limits physical P batch batch_upper column column_upper memory(ThreadRunning ReturnExit[](protocol_post syntax)env FinishThread).
Proof.
 intros cfg limits physical base origin memory env partial_view flag_view P batch batch_upper column column_upper Context Y Z Initialized Pre PartialDense PartialPublished FlagDense FlagPublished Coordinates.
 destruct(checked_boolean_pre_barrier_environment _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ Pre)as[Models[Frame[Bindings[PartialWord FlagWord]]]].
 destruct Bindings as[Partial[Flag Tid]].
 exists memory,env;split;[apply memory_initialized_extension_refl|].
 assert(PartialBinding:env(canonical_partial_id roles)=Some(FloatingMemrefBinding Binary32 partial_view))by(rewrite PartialIdentity;exact Partial).
 assert(FlagBinding:env(canonical_flag_id roles)=Some(MemrefBinding flag_view))by(rewrite FlagIdentity;exact Flag).
 assert(TidBinding:env(canonical_tid_id roles)=Some(ScalarBinding(Bits Index(dim_x(context_thread_coordinates physical))))).
 { rewrite TidIdentity.
   assert(Valid:launch_context_valid limits physical)by(exact(proj2(check_physical_execution_context_sound _ _ _ Context))).
   rewrite <-(one_dimensional_thread_identity _ _ Valid Y Z)in Tid;exact Tid. }
 eapply selected_canonical_post_from_published_models;[| |exact Coordinates].
 - unfold canonical_post_upgraded_facts;eapply actual_published_owned_entry_models with
   (partial_old:=AdmissionFloatingView Binary32(canonical_extent roles)false true)(flag_old:=AdmissionView Store32(canonical_extent roles)false true).
   + exact(canonical_partial_not_flag _ _ _ _ _ _ _ post_checked).
   + exact(canonical_partial_fact _ _ _ _ _ _ _ post_checked).
   + exact(canonical_flag_fact _ _ _ _ _ _ _ post_checked).
   + exact PartialBinding.
   + exact FlagBinding.
   + exact Models.
   + exact Initialized.
   + exact PartialDense.
   + exact PartialPublished.
   + exact FlagDense.
   + exact FlagPublished.
 - split;[exact Frame|];split;[exact TidBinding|];eapply canonical_modeled_zero_binding;
   [exact Models|exact(canonical_zero_fact _ _ _ _ _ _ _ post_checked)].
Qed.

Theorem checked_selected_release_memory_frame :forall cfg limits physical P batch batch_upper column column_upper memory final control,
 checked_selected_released_control cfg limits physical P batch batch_upper column column_upper memory control ->memory_initialized_extension memory final ->
 checked_selected_released_control cfg limits physical P batch batch_upper column column_upper final control.
Proof.
 intros cfg limits physical P batch batch_upper column column_upper memory final control[release[initial[Initialized Cap]]]Extension.
 exists release,initial;split;[eapply memory_initialized_extension_trans;eassumption|exact Cap].
Qed.

Theorem checked_selected_released_thread_step_preserves :forall cfg limits physical P batch batch_upper column column_upper memory control active final,
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property(P physical)->checked_selected_released_control cfg limits physical P batch batch_upper column column_upper memory control ->
 step_thread iw cfg(PhysicalContext limits physical)control memory=Returned(active,final) ->
 checked_selected_released_control cfg limits physical P batch batch_upper column column_upper final active.
Proof.
 intros cfg limits physical P batch batch_upper column column_upper memory control active final Scope Context Stable[release[initial[Initialized Cap]]]Step.
 destruct(selected_canonical_post_step_preserves _ _ _ _ _ _ _ post_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Step)as[Next Extension].
 exists release,initial;split;assumption.
Qed.
Theorem checked_selected_released_collective_step_preserves :forall settings capabilities physical P batch batch_upper column column_upper memory thread next final,
 iw=launch_index_width(settings_limits settings) ->thread_context(collective_thread thread)=physical ->
 launch_context_scope shape(PhysicalContext(settings_limits settings)physical)->check_execution_context iw(PhysicalContext(settings_limits settings)physical)=Returned tt ->
 environment_frame_property(P physical)->
 checked_selected_released_control(settings_memory settings)(settings_limits settings)physical P batch batch_upper column column_upper memory(thread_state(collective_thread thread)) ->
 step_collective_thread settings capabilities thread memory=Returned(next,final) ->
 checked_selected_released_control(settings_memory settings)(settings_limits settings)physical P batch batch_upper column column_upper final(thread_state(collective_thread next)).
Proof.
 intros settings capabilities physical P batch batch_upper column column_upper memory thread next final Width Physical Scope Context Stable Cap Step.
 destruct(actual_collective_step_arrival_or_thread_step _ _ _ _ _ _ Step)as[[Same Memory]|Actual].
 - subst final;rewrite Same;exact Cap.
 - rewrite Physical,<-Width in Actual;eapply checked_selected_released_thread_step_preserves;eassumption.
Qed.
Theorem checked_selected_released_event_bounds:forall cfg limits physical P batch batch_upper column column_upper memory control event,
 checked_selected_released_control cfg limits physical P batch batch_upper column column_upper memory control ->
 thread_access iw cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 selected_coordinate_bounds batch batch_upper column column_upper.
Proof.
 intros cfg limits physical P batch batch_upper column column_upper memory control event[release[initial[Initialized Cap]]]Access.
 eapply selected_canonical_post_event_bounds;eassumption.
Qed.
End ReleaseBridge.
