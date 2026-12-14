(** Every fused-prefix access is a caller read or an actual pending publication. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace OperationalCommutation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl prefix.InferredPrefixCursor prefix.InferredPrefixTrail scheduling.PendingOwnerQueue scheduling.ThreadFragmentContext.
From Kcert.Analyses Require Import fusion.FusedLaunchParticipants execution.InferredReadEvents.
Import ListNotations.
Theorem fused_participant_access_class:forall parameters schema values entries owned root origin settings initial pending source candidate memory event,
 input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries->
 parameter_environment parameters values origin->direct_read_view_parametersb parameters(region_read_view_ids root)=true->
 inferred_read_write_separationb parameters schema(region_read_view_ids root)(inferred_parameter_write_ids parameters root)=true->
 inferred_write_origin_checkb parameters owned root=true->caller_allocations_present entries initial->
 fused_launch_participant parameters values owned root origin settings initial pending source candidate->
 inferred_prefix_memory root origin initial memory->collective_access settings candidate memory=Returned(Some event)->
 (source=candidate/\pending_owner_queue(participant_owner candidate)pending=[])\/
 inferred_read_event_origin parameters values(region_read_view_ids root)event\/
 (In event pending/\event_mode event=WriteAccess).
Proof.
 intros parameters schema values entries owned root origin settings initial pending source candidate memory event
 Contract Parameters Direct Separate Origin Caller Pair Memory Access.
 destruct Pair as[thread Empty|context generation frame terminal control events Live Trail Queue Boundary Generation].
 - left;split;[reflexivity|exact Empty].
 - destruct(fragment_internalb control)eqn:Internal.
   + assert(Different:control<>terminal)by(intro Equal;subst control;congruence).
     change(thread_access(launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
      (fragment_control frame control)memory=Returned(Some event))in Access.
     rewrite fragment_access in Access by exact Internal;right;destruct(event_mode event)eqn:Mode.
     * left;inversion Trail as[recorded active reference final Reference Frame Path];subst.
       eapply checked_nested_thread_read_event_origin;[exact Contract|exact Direct|exact Frame|exact Access|exact Mode].
     * right;split;[|reflexivity].
       destruct(inferred_prefix_trail_enabled parameters schema values entries owned root origin
        (launch_index_width(settings_limits settings))(settings_memory settings)(PhysicalContext(settings_limits settings)context)
        initial terminal Contract Parameters Direct Separate Origin Caller events control memory Trail Different Memory)
        as[next[after[observation[rest[Step[Observed[Events[Next Final]]]]]]]].
       rewrite Access in Observed;injection Observed as Same;subst observation.
       rewrite Events in Queue;unfold write_trail in Queue;cbn[filter]in Queue;rewrite Mode in Queue.
       assert(Member:In event(pending_owner_queue(physical_access_context context)pending))by(rewrite Queue;left;reflexivity).
       exact(proj1(proj1(pending_owner_queue_member _ _ _)Member)).
   + destruct(inferred_trail_boundary_empty _ _ _ _ _ _ _ _ _ _ _ _ Trail Live Internal)as[Empty Same];subst control events.
     left;split;[reflexivity|exact Queue].
Qed.
