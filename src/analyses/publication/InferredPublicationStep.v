(** One actual reducing-thread step advances its source-derived trail and
    discharges the matching delayed store while keeping all peer queues. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep AccessEvents Trace Ordering MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference readonly.ReadonlyFixedViews execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl.
From Kcert.Analyses Require Import prefix.InferredPrefixCursor prefix.InferredPrefixTrail execution.PendingWriteFrame scheduling.PendingOwnerQueue.
Import ListNotations.

Theorem inferred_publication_step_with_inclusion:forall parameters schema values entries owned root origin iw cfg context initial terminal
 events control memory next after observation pending ahead,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->control<>terminal->
 inferred_prefix_memory root origin initial memory->step_thread iw cfg context control memory=Returned(next,after)->
 thread_access iw cfg context control memory=Returned observation->
 pending_write_frame iw cfg pending memory ahead->
 pending_owner_queue(execution_access_context context)pending=write_trail events->
 (forall earlier event,In earlier pending->event_owner earlier<>execution_access_context context->
 observation=Some event->event_mode event=WriteAccess->~byte_conflict earlier event)->
 exists remaining rest,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal rest next/\
 inferred_prefix_memory root origin initial after/\pending_write_frame iw cfg remaining after ahead/\
 pending_owner_queue(execution_access_context context)remaining=write_trail rest/\
 (forall other,other<>execution_access_context context->pending_owner_queue other remaining=pending_owner_queue other pending)/\
 incl remaining pending.
Proof.
 intros parameters schema values entries owned root origin iw cfg context initial terminal events control memory next after observation pending ahead
 Contract Parameters Direct Separate Origin Caller Trail Different Memory Step Access Frame Queue Independent.
 destruct(inferred_prefix_trail_follows_actual_step parameters schema values entries owned root origin iw cfg context initial terminal
 Contract Parameters Direct Separate Origin Caller events control memory next after observation Trail Different Memory Step Access)
 as[rest[Events[Next Final]]].
 destruct observation as[event|].
 - destruct(event_mode event)eqn:Mode.
   + destruct(thread_access_effect _ _ _ _ _ _ _ _ Step Access)as[[Same Read]|Write].
     2:{ destruct Write as[Write Rest];congruence. }
     subst after;exists pending,rest;split;[exact Next|];split;[exact Final|];split;[exact Frame|];split;[|split;[intros;reflexivity|intros selected Member;exact Member]].
     rewrite Events in Queue;unfold write_trail in Queue;cbn[filter]in Queue;rewrite Mode in Queue;exact Queue.
   + assert(Write:reference_event_step iw cfg memory(MemoryEvent event)after).
     { destruct(thread_access_effect _ _ _ _ _ _ _ _ Step Access)as[[Same Read]|Write].
       - destruct Read as[Read Rest];congruence.
       - eapply ReferenceWrite;[exact(proj1(thread_access_valid _ _ _ _ _ _ Access))|exact Write]. }
     assert(Head:pending_owner_queue(execution_access_context context)pending=event::write_trail rest).
     { rewrite Queue,Events;unfold write_trail;cbn[filter];rewrite Mode;reflexivity. }
     destruct(pending_owner_frame_discharge iw cfg pending memory ahead(execution_access_context context)event(write_trail rest)after
       Head Frame ltac:(intros earlier Member Other;apply(Independent earlier event Member Other eq_refl Mode))Write)
       as[remaining[Remaining[QueueAfter Others]]].
     exists remaining,rest;split;[exact Next|];split;[exact Final|];split;[exact Remaining|];split;[exact QueueAfter|];split;[exact Others|].
     eapply pending_owner_queue_tail_keeps_entries;[exact Head|exact QueueAfter|exact Others].
 - pose proof(thread_silent_memory _ _ _ _ _ _ _ Step Access)as Same;subst after.
   exists pending,rest;split;[exact Next|];split;[exact Final|];split;[exact Frame|];split;[rewrite Events in Queue;exact Queue|split;[intros;reflexivity|intros selected Member;exact Member]].
Qed.

Theorem inferred_publication_step:forall parameters schema values entries owned root origin iw cfg context initial terminal
 events control memory next after observation pending ahead,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->control<>terminal->
 inferred_prefix_memory root origin initial memory->step_thread iw cfg context control memory=Returned(next,after)->
 thread_access iw cfg context control memory=Returned observation->
 pending_write_frame iw cfg pending memory ahead->
 pending_owner_queue(execution_access_context context)pending=write_trail events->
 (forall earlier event,In earlier pending->event_owner earlier<>execution_access_context context->
 observation=Some event->event_mode event=WriteAccess->~byte_conflict earlier event)->
 exists remaining rest,
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal rest next/\
 inferred_prefix_memory root origin initial after/\pending_write_frame iw cfg remaining after ahead/\
 pending_owner_queue(execution_access_context context)remaining=write_trail rest/\
 (forall other,other<>execution_access_context context->pending_owner_queue other remaining=pending_owner_queue other pending).
Proof.
 intros parameters schema values entries owned root origin iw cfg context initial terminal events control memory next after observation pending ahead
 Contract Parameters Direct Separate Origin Caller Trail Different Memory Step Access Frame Queue Independent.
 destruct(inferred_publication_step_with_inclusion parameters schema values entries owned root origin iw cfg context initial terminal
 events control memory next after observation pending ahead Contract Parameters Direct Separate Origin Caller Trail Different Memory Step Access Frame Queue Independent)
 as[remaining[rest[Next[Final[Remaining[QueueAfter[Others Included]]]]]]].
 exists remaining,rest;split;[exact Next|];split;[exact Final|];split;[exact Remaining|];split;[exact QueueAfter|exact Others].
Qed.
