(** A checked scalar writer tail stores its actual half result and finishes.
    The owned output law transfers that value to every complete schedule. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress OperationalConfluence.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import correspondence.OriginalParallelPostfixChecks.
From Kcert.Domains.halfdot Require Import CanonicalOutputExecution.
From Kcert.Analyses Require Import collective.CollectivePostReplay collective.BlockPoolConflicts prefix.PurePrefix prefix.PurePrefixCorrespondence admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import correspondence.ActualOrdinaryHalfCompletion.
Import ListNotations.
Open Scope Z_scope.
Theorem actual_scalar_writer_tail_defines_every_complete_half:forall initial(certificate:operational_source_certificate initial)
 inputs output slot,
 (forall a b,slot a=slot b->a=b)->
 (forall current,reachable_collective initial current->forall index next events event,
 traced_action(AdvanceThread index)current=Returned(next,events)->In(MemoryEvent event)events->
 owned_block_pool_event inputs output slot current event)->
 forall settings capabilities state index context generation control memory prefix half_id view_id indices
 (checked:checked_scalar_store_following prefix half_id view_id indices)after parent view raw fuel final,
 reachable_collective initial state->collective_settings state=settings->collective_capabilities state=capabilities->collective_memory state=memory->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation control)->
 thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 control memory(ThreadRunning YieldExit[](scalar_store_following prefix half_id view_id indices)after(terminal_void_branch_continuation parent))memory->
 after half_id=Some(FloatingBinding(FloatBits Binary16 raw))->after view_id=Some(FloatingMemrefBinding Binary16 view)->view_element view=Store16->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
 YieldExit[](scalar_store_following prefix half_id view_id indices)after memory=Returned([],final)->
 exists post_schedule post_events middle completion complete completion_events,
 run_trace post_schedule state=Returned(middle,post_events)/\
 run_trace completion middle=Returned(complete,completion_events)/\collective_finished complete/\
 forall schedule other other_events,
 run_trace schedule initial=Returned(other,other_events)->collective_finished other->
 floating_slot_value(config_byte_order(settings_memory settings))(collective_memory other)
 {|output_format:=Binary16;output_allocation:=output;output_offset:=2*slot(context_block(physical_access_context context))|}=Some raw.
Proof.
 intros initial certificate inputs output slot Injective Roles settings capabilities state index context generation control memory prefix half_id view_id indices checked after parent view raw fuel final
 Reach Settings Capabilities Memory Context Selected Prefix Half View Width Run.
 pose proof(bound_context_execution _ _ _ Context)as ExecutionContext.
 destruct(actual_scalar_store_following_reaches_literal_store prefix half_id view_id indices checked
 _ _ _ fuel after memory final raw ExecutionContext Half Run)as(local&remaining&Pure&LocalHalf&Literal).
 destruct(actual_scalar_writer_prefix_reaches_half_store_control prefix half_id view_id indices checked
 (launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context) after local memory(terminal_void_branch_continuation parent)raw ExecutionContext Half Pure)as[Preserved Writer].
 assert(LocalView:local view_id=Some(FloatingMemrefBinding Binary16 view)).
 { eapply pure_prefix_preserves_existing;[exact Pure|exact View]. }
 destruct(actual_region_instruction_then_tail _ _ _ _ _ _ _ _ _ _ _ _ Literal)
 as(rest&stored&written&Fuel&Store&Tail).
 assert(Same:stored=local)by(eapply actual_literal_half_store_keeps_environment;exact Store);subst stored.
 assert(Written:written=final).
 { destruct rest;cbn[eval_region_in_context]in Tail;rewrite ExecutionContext in Tail;cbn[bind_execution]in Tail;try discriminate;inversion Tail;reflexivity. }
 subst written.
 set(store_control:=ThreadRunning YieldExit[](RegionDo(StoreInstruction view_id half_id indices)(RegionEnd YieldExit[]))local(terminal_void_branch_continuation parent)).
 set(after_store:=ThreadRunning YieldExit[](RegionEnd YieldExit[])local(terminal_void_branch_continuation parent)).
 assert(Step:step_thread(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)store_control memory=Returned(after_store,final)).
 { unfold store_control,after_store;rewrite(step_thread_primitive_correspondence (launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context) YieldExit[](StoreInstruction view_id half_id indices)(RegionEnd YieldExit[])local
 (terminal_void_branch_continuation parent)memory rest(eval_region_in_context rest(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context))ltac:(reflexivity)ExecutionContext),Store;reflexivity. }
 assert(Finish:thread_execution(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)after_store final ThreadFinished final).
 { unfold after_store;apply actual_terminal_void_branch_finishes;exact ExecutionContext. }
 eapply(actual_ordinary_half_store_defines_complete_output (output_profile:=Kcert.Analyses.collective.OwnedOutputProfile.half_output_profile) initial certificate inputs output slot);
 [exact Injective|exact Roles|exact Reach|exact Settings|exact Capabilities|exact Memory|exact Context|exact Selected|
 eapply thread_execution_trans;[exact Prefix|exact Writer]|exact LocalView|exact LocalHalf|exact Width|left;reflexivity|exact Step|exact Finish].
Qed.
