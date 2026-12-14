(** A checked participant is ready at the source cut or can take an actual prefix step. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace AccessEvents Ordering OperationalMemory OperationalCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail prefix.InferredPrefixCursor scheduling.PendingOwnerQueue execution.PendingWriteFrame readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl scheduling.ThreadFragmentContext collective.CollectivePostReplay collective.OrdinaryCollectiveReplay.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants execution.InferredReadEvents.
Import ListNotations.

Definition fused_prefix_observation parameters values root pending observation:=match observation with
 |None=>True|Some event=>inferred_read_event_origin parameters values(region_read_view_ids root)event\/
 (In event pending/\event_mode event=WriteAccess)end.
Theorem inferred_prefix_access_origin:forall parameters schema values entries owned root origin iw cfg context initial terminal events control memory event,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values origin->
 direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 inferred_prefix_trail parameters values owned root origin iw cfg context initial terminal events control->control<>terminal->
 inferred_prefix_memory root origin initial memory->thread_access iw cfg context control memory=Returned(Some event)->
 inferred_read_event_origin parameters values(region_read_view_ids root)event\/(In event(write_trail events)/\event_mode event=WriteAccess).
Proof.
 intros parameters schema values entries owned root origin iw cfg context initial terminal events control memory event
 Contract Parameters Direct Separate Origin Caller Trail Different Memory Access.
 destruct(event_mode event)eqn:Mode.
 - left;inversion Trail as[recorded active reference final FrameMemory Frame Path];subst.
   eapply checked_nested_thread_read_event_origin;[exact Contract|exact Direct|exact Frame|exact Access|exact Mode].
 - right;split;[|reflexivity].
   destruct(inferred_prefix_trail_enabled parameters schema values entries owned root origin iw cfg context initial terminal
    Contract Parameters Direct Separate Origin Caller events control memory Trail Different Memory)
    as[next[after[observation[rest[Step[Observed[Events[Next Final]]]]]]]].
   rewrite Access in Observed;injection Observed as Same;subst observation;rewrite Events.
   unfold write_trail;cbn[filter];rewrite Mode;left;reflexivity.
Qed.

Theorem fused_participant_traced_progress:forall parameters schema values entries owned root origin settings initial capabilities
 pending first second memory ahead,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 fused_launch_participant parameters values owned root origin settings initial pending first second->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)(thread_context(collective_thread second))=Returned tt->
 inferred_prefix_memory root origin initial memory->
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)pending memory ahead->
 (forall a b,In a pending->In b pending->event_owner a<>event_owner b->~byte_conflict a b)->
 (first=second/\pending_owner_queue(physical_access_context(thread_context(collective_thread second)))pending=[])\/
 exists remaining next after observation,
 step_collective_thread settings capabilities second memory=Returned(next,after)/\
 collective_access settings second memory=Returned observation/\
 fused_launch_participant parameters values owned root origin settings initial remaining first next/\
 inferred_prefix_memory root origin initial after/\
 pending_write_frame(launch_index_width(settings_limits settings))(settings_memory settings)remaining after ahead/\
 (forall other,other<>physical_access_context(thread_context(collective_thread second))->pending_owner_queue other remaining=pending_owner_queue other pending)/\
 incl remaining pending/\fused_prefix_observation parameters values root pending observation.
Proof.
 intros parameters schema values entries owned root origin settings initial capabilities pending first second memory ahead
 Contract Parameters Direct Separate Origin Caller Pair Bound Memory Frame Independent.
 destruct Pair as[thread Empty|context generation frame terminal control events Live Trail Queue Boundary Generation].
 - left;split;[reflexivity|exact Empty].
 - destruct(inferred_trail_has_finite_cursor _ _ _ _ _ _ _ _ _ _ _ _ Trail)as[count Cursor].
   destruct count as[|count].
   + pose proof(inferred_prefix_cursor_zero _ _ _ _ _ _ _ _ _ _ _ Cursor)as Equal;subst control.
     destruct(inferred_trail_boundary_empty _ _ _ _ _ _ _ _ _ _ _ _ Trail Live Boundary)as[Empty Same];subst events.
     left;split;[reflexivity|exact Queue].
   + assert(Different:control<>terminal).
     { intro Same;subst control.
       destruct(inferred_prefix_cursor_boundary _ _ _ _ _ _ _ _ _ _ _ _ Live Cursor Boundary)as[Equal Zero];discriminate. }
     destruct(fused_participant_prefix_advance parameters values owned root origin settings initial schema entries pending memory ahead
      context generation frame terminal control events Contract Parameters Direct Separate Origin Caller Live Different Trail Memory Frame Queue
      ltac:(intros earlier event Earlier Other Event;assert(Present:In event pending/\event_owner event=physical_access_context context)
       by(apply(proj1(pending_owner_queue_member _ _ _));rewrite Queue;exact Event);
       apply(Independent earlier event Earlier(proj1 Present));rewrite(proj2 Present);exact Other)
      Boundary Generation)as[remaining[next[after[observation[Step[Access[Next[After[Pending[Others Included]]]]]]]]]].
     right;exists remaining,(nonwaiting_thread context generation(fragment_control frame next)),after,observation;split.
     * eapply successful_nonwaiting_collective_step;[exact Bound|exact Step].
     * split;[exact Access|];split;[exact Next|];split;[exact After|];split;[exact Pending|];split;[exact Others|];split;[exact Included|].
       unfold fused_prefix_observation;destruct observation as[event|];[|exact I].
       assert(Internal:fragment_internalb control=true)by(eapply inferred_trail_internal_before_boundary;[exact Trail|exact Live|exact Different]).
       rewrite fragment_access in Access by exact Internal.
       destruct(inferred_prefix_access_origin parameters schema values entries owned root origin
        (launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
        initial terminal events control memory event Contract Parameters Direct Separate Origin Caller Trail Different Memory Access)
       as[Read|[Write Mode]];[left;exact Read|right;split;[|exact Mode]].
       assert(Member:In event(pending_owner_queue(physical_access_context context)pending))by(rewrite Queue;exact Write).
       exact(proj1(proj1(pending_owner_queue_member _ _ _)Member)).
Qed.
