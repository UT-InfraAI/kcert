(** Existing source admission derives complete pure setup execution. The proof
    advances the selected source participant and retains all memory bytes. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress
 CollectiveRank OperationalConfluence OperationalCommutation.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixHistory coalesce.CoalescedMacroProgress collective.CollectivePostReplay collective.CollectiveThreadExecution collective.OrdinaryCollectiveReplay admission.MappedCollectiveAdmission.
Import ListNotations.

Theorem admitted_pure_setup_complete : forall prefix initial(certificate:operational_source_certificate initial)
 state settings capabilities context generation expected types following env rest index,
 reachable_collective initial state ->collective_settings state=settings ->collective_capabilities state=capabilities ->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread context generation
 (ThreadRunning expected types(fold_right RegionDo following prefix)env rest)) ->
 forallb pure_prefix_instruction prefix=true ->
 exists local,
 eval_pure_prefix(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)prefix env=Returned local /\
 run_trace(repeat(AdvanceThread index)(length prefix))state=Returned
 (nonwaiting_update state index context generation(ThreadRunning expected types following local rest)(collective_memory state),[]) /\
 reachable_collective initial(nonwaiting_update state index context generation
 (ThreadRunning expected types following local rest)(collective_memory state)).
Proof.
 induction prefix as[|instruction prefix IH];intros initial certificate state settings capabilities context generation expected types following env rest index
 Reach Settings Capabilities Context Selected Pure.
 - cbn[fold_right]in Selected;exists env;split;[reflexivity|];split.
   + unfold nonwaiting_update;cbn[repeat run_trace fold_right];rewrite(replace_collective_same _ _ _ Selected),with_collective_same;reflexivity.
   + unfold nonwaiting_update;rewrite(replace_collective_same _ _ _ Selected),with_collective_same;exact Reach.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   destruct(source_local_safety initial certificate state Reach index
   (nonwaiting_thread context generation(ThreadRunning expected types(fold_right RegionDo following(instruction::prefix))env rest))
   Selected eq_refl ltac:(discriminate))as[active[written Step]].
   rewrite Settings,Capabilities in Step.
   assert(Ordinary:ordinary_control_headb(ThreadRunning expected types(fold_right RegionDo following(instruction::prefix))env rest)=true).
   { destruct instruction;cbn[pure_prefix_instruction]in Head;try discriminate;reflexivity. }
   rewrite(ordinary_nonwaiting_collective_step _ _ _ _ _ _ Context Ordinary)in Step.
   destruct(step_thread(launch_index_width(settings_limits settings))(settings_memory settings)
   (PhysicalContext(settings_limits settings)context)
   (ThreadRunning expected types(fold_right RegionDo following(instruction::prefix))env rest)(collective_memory state))
   as[[next final]|reason| |reason|reason]eqn:Thread;cbn[bind_execution]in Step;try discriminate.
   destruct(coalesced_macro_pure_head_step _ _ _ instruction(fold_right RegionDo following prefix)env expected types rest
   (collective_memory state)next final Head(bound_context_execution _ _ _ Context)Thread)
   as[local[Run[Memory Control]]];subst next final.
   assert(Advance:traced_action(AdvanceThread index)state=Returned
   (nonwaiting_update state index context generation(ThreadRunning expected types(fold_right RegionDo following prefix)local rest)
   (collective_memory state),[])).
   { apply traced_advance_construct with(observation:=None)(thread:=nonwaiting_thread context generation
     (ThreadRunning expected types(fold_right RegionDo following(instruction::prefix))env rest));[exact Selected| |].
     - rewrite Settings,Capabilities;eapply successful_nonwaiting_collective_step;[exact Context|exact Thread].
     - unfold collective_access;rewrite Settings;destruct instruction;cbn[pure_prefix_instruction]in Head;try discriminate;reflexivity. }
   set(middle:=nonwaiting_update state index context generation
   (ThreadRunning expected types(fold_right RegionDo following prefix)local rest)(collective_memory state)).
   assert(MiddleReach:reachable_collective initial middle)by(eapply ReachAction;[exact Reach|exact Advance]).
   destruct(IH initial certificate middle settings capabilities context generation expected types following local rest index
   MiddleReach Settings Capabilities Context ltac:(unfold middle,nonwaiting_update;cbn[with_collective collective_threads];
   eapply replace_collective_lookup;exact Selected)Tail)as[after[After[Later FinalReach]]].
   exists after;split;[cbn[eval_pure_prefix];rewrite Run;cbn[bind_execution];exact After|].
   assert(Final:nonwaiting_update middle index context generation(ThreadRunning expected types following after rest)(collective_memory middle)=
    nonwaiting_update state index context generation(ThreadRunning expected types following after rest)(collective_memory state)).
   { unfold middle,nonwaiting_update;cbn[with_collective collective_threads collective_memory collective_publications];
     rewrite replace_collective_overwrite;reflexivity. }
   split.
   + cbn[length repeat run_trace];rewrite Advance;cbn[bind_execution].
     fold middle;rewrite Later;cbn[bind_execution];rewrite Final;reflexivity.
   + rewrite<-Final;exact FinalReach.
Qed.
