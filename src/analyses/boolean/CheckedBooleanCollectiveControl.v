(** * Actual collective transitions for a checked Boolean publication phase.
    A barrier arrival retains the established local capability. The release
    consumes that capability only after every physical lane has published. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality Memref LaunchContext ThreadStep Interleaving Barrier CollectiveRank.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.MappedCollectiveAdmission collective.SingleBarrierCollective execution.StructuredControlFrame.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol boolean.CheckedBooleanBlockControl.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import vector.LanePublicationControl.
Import ListNotations.

Lemma actual_returned_thread_step_has_no_barrier_head : forall iw cfg context expected types operation operands following env rest memory active final,
 step_thread iw cfg context(ThreadRunning expected types(RegionDo(BarrierInstruction operation operands)following)env rest)memory<>Returned(active,final).
Proof.
 intros iw cfg context expected types operation operands following env rest memory active final Step;unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Step;try discriminate.
 unfold eval_instruction_in_context in Step;rewrite Context in Step;discriminate.
Qed.

Lemma actual_normal_thread_step_lifts_collective : forall settings capabilities context generation control memory active final,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)control memory=Returned(active,final) ->
 step_collective_thread settings capabilities
 {|collective_thread:={|thread_context:=context;thread_state:=control|};collective_generation:=generation;collective_wait:=None|}memory=
 Returned({|collective_thread:={|thread_context:=context;thread_state:=active|};collective_generation:=generation;collective_wait:=None|},final).
Proof.
 intros settings capabilities context generation control memory active final Bound Step.
 unfold step_collective_thread;cbn[collective_thread thread_context collective_wait thread_state];rewrite Bound;cbn[bind_execution].
 destruct control as[expected types region env rest|];[|rewrite Step;reflexivity].
 destruct region as[kind ids|instruction following];[rewrite Step;reflexivity|].
 destruct instruction;try(rewrite Step;reflexivity).
 exfalso;eapply actual_returned_thread_step_has_no_barrier_head;exact Step.
Qed.

Definition actual_publication_wait operation following env generation:barrier_wait:=
 {|wait_occurrence:={|occurrence_site:=barrier_site operation;occurrence_loops:=[];occurrence_generation:=generation|};
   wait_resume:=ThreadRunning ReturnExit[]following env FinishThread|}.

Lemma actual_publication_barrier_arrival : forall settings capabilities context generation operation following env memory,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 barrier_capabilities_check capabilities=true ->barrier_declaration_check operation=true ->
 step_collective_thread settings capabilities
 {|collective_thread:={|thread_context:=context;thread_state:=publication_barrier_control operation following env|};
   collective_generation:=generation;collective_wait:=None|}memory=
 Returned({|collective_thread:={|thread_context:=context;thread_state:=publication_barrier_control operation following env|};
   collective_generation:=generation;collective_wait:=Some(actual_publication_wait operation following env generation)|},memory).
Proof.
 intros;unfold step_collective_thread,publication_barrier_control;cbn[collective_thread thread_context collective_wait thread_state];rewrite H;cbn[bind_execution];rewrite H0,H1;reflexivity.
Qed.

Lemma actual_publication_wait_single_shape : forall operation following env,
 single_barrier_wait_shape operation following(actual_publication_wait operation following env 0%N).
Proof. intros;split;[reflexivity|exists env;reflexivity]. Qed.

Lemma actual_collective_step_arrival_or_thread_step : forall settings capabilities thread memory next final,
 step_collective_thread settings capabilities thread memory=Returned(next,final) ->
 (thread_state(collective_thread next)=thread_state(collective_thread thread) /\final=memory) \/
 step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)(thread_context(collective_thread thread)))
 (thread_state(collective_thread thread))memory=Returned(thread_state(collective_thread next),final).
Proof.
 intros settings capabilities [[physical control]generation wait]memory next final Step.
 unfold step_collective_thread in Step;cbn[collective_thread thread_context collective_wait thread_state]in Step.
 destruct(check_bound_launch_context _ _ _)as[[]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct wait;[discriminate|].
 destruct control as[expected types region env rest|].
 - destruct region as[kind ids|instruction following].
   + destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;cbn[bind_execution]in Step;try discriminate;inversion Step;subst;right;reflexivity.
   + destruct instruction.
     all:try(destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;cbn[bind_execution]in Step;try discriminate;inversion Step;subst;right;reflexivity).
     destruct(_&&_);[|discriminate];destruct operands;[|discriminate];inversion Step;subst;left;split;reflexivity.
 - destruct(step_thread _ _ _ _ _)as[[active written]|reason| |reason|reason]eqn:Actual;cbn[bind_execution]in Step;try discriminate;inversion Step;subst;right;reflexivity.
Qed.

Theorem checked_boolean_pre_collective_step_preserves : forall settings capabilities scope physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))scope initial_facts source operand_prefix syntax)
 partial_view flag_view P origin memory thread next final extent,
 thread_context(collective_thread thread)=physical ->
 scope(PhysicalContext(settings_limits settings)physical) ->check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)physical)=Returned tt ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->environment_frame_property P ->
 (forall env,P env ->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view) /\env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view)) ->
 memory_initialized_extension base memory ->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory partial_view extent ->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z ->
 checked_boolean_pre_control(launch_index_width(settings_limits settings))scope(settings_memory settings)(settings_limits settings)physical base
 initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory(thread_state(collective_thread thread)) ->
 step_collective_thread settings capabilities thread memory=Returned(next,final) ->
 memory_initialized_extension memory final /\
 checked_boolean_pre_control(launch_index_width(settings_limits settings))scope(settings_memory settings)(settings_limits settings)physical base
 initial_facts source operand_prefix syntax checked partial_view flag_view P origin final(thread_state(collective_thread next)).
Proof.
 intros settings capabilities scope physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory thread next final extent
 Physical Scope Context Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap Step.
 destruct(actual_collective_step_arrival_or_thread_step _ _ _ _ _ _ Step)as[[Same Memory]|Actual].
 - subst final;rewrite Same;split;[apply memory_initialized_extension_refl|exact Cap].
 - rewrite Physical in Actual.
   destruct(checked_boolean_pre_boundary_case _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ Cap)as[[env Same]|NotBarrier].
   + rewrite Same in Actual;unfold publication_barrier_control in Actual;exfalso;eapply actual_returned_thread_step_has_no_barrier_head;exact Actual.
   + eapply checked_boolean_pre_step_preserves;[exact Scope|exact Context|exact Y|exact Z|exact Stable|exact Views|exact Initialized|exact PartialAccess|exact FlagAccess|exact Different|exact Range|exact Cap|exact NotBarrier|exact Actual].
Qed.

Theorem checked_boolean_pre_collective_progress : forall settings capabilities scope physical base initial_facts source operand_prefix syntax
 (checked:checked_boolean_block_protocol(launch_index_width(settings_limits settings))scope initial_facts source operand_prefix syntax)
 partial_view flag_view P origin memory control extent generation,
 check_bound_launch_context(settings_limits settings)(settings_shape settings)physical=Returned tt ->
 barrier_capabilities_check capabilities=true ->barrier_declaration_check(protocol_barrier syntax)=true ->
 scope(PhysicalContext(settings_limits settings)physical) ->
 dim_y(launch_block(context_launch physical))=1 ->dim_z(launch_block(context_launch physical))=1 ->environment_frame_property P ->
 (forall env,P env ->env(protocol_partial_view_id syntax)=Some(FloatingMemrefBinding Binary32 partial_view) /\env(protocol_flag_view_id syntax)=Some(MemrefBinding flag_view)) ->
 memory_initialized_extension base memory ->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory partial_view extent ->
 dense_owned_word_access(launch_index_width(settings_limits settings))(settings_memory settings)(physical_access_context physical)memory flag_view extent ->
 view_allocation partial_view<>view_allocation flag_view ->(0<=Z.of_N(context_thread(physical_access_context physical))<extent)%Z ->
 checked_boolean_pre_control(launch_index_width(settings_limits settings))scope(settings_memory settings)(settings_limits settings)physical base
 initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control ->
 exists next final,step_collective_thread settings capabilities
 {|collective_thread:={|thread_context:=physical;thread_state:=control|};collective_generation:=generation;collective_wait:=None|}memory=Returned(next,final) /\
 memory_initialized_extension memory final /\
 checked_boolean_pre_control(launch_index_width(settings_limits settings))scope(settings_memory settings)(settings_limits settings)physical base
 initial_facts source operand_prefix syntax checked partial_view flag_view P origin final(thread_state(collective_thread next)).
Proof.
 intros settings capabilities scope physical base initial_facts source operand_prefix syntax checked partial_view flag_view P origin memory control extent generation
 Bound Capabilities Declaration Scope Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap.
 destruct(checked_boolean_pre_boundary_case _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ Cap)as[[env Same]|NotBarrier].
 - subst control;eexists _,memory;split;[eapply actual_publication_barrier_arrival;eassumption|].
   split;[apply memory_initialized_extension_refl|exact Cap].
 - destruct(checked_boolean_pre_progress _ _ _ _ _ _ _ _ _ _ checked _ _ _ _ _ _ extent Scope
     (bound_context_execution _ _ _ Bound)Y Z Stable Views Initialized PartialAccess FlagAccess Different Range Cap NotBarrier)
     as[active[final[Step[Extension Next]]]].
   eexists _,final;split;[eapply actual_normal_thread_step_lifts_collective;eassumption|].
   split;[exact Extension|exact Next].
Qed.
