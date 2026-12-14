(** The admitted source supplies setup completion for a generated member.
    A body completion premise is unnecessary at the controller entry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress
 OperationalConfluence.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseMemberExecution coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath coalesce.CoalescedIdentityTransport coalesce.CoalescedPoolStepFacts scheduling.ThreadFragmentContext execution.VoidScopeControl scheduling.SilentThreadPath admission.PureSetupAdmission collective.CollectivePostReplay.
Import ListNotations.
Open Scope Z_scope.

Theorem coarsened_admitted_member_entry : forall bound limits factor original physical member prefix body cfg
 initial(certificate:operational_source_certificate initial)state capabilities generation index
 source_frame source_root parent expected types following rest,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->0<=member<factor ->
 environment_absent_above(bound+1)%nat parent ->environments_agree_below bound source_root parent ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->
 fragment_void_rootb YieldExit body=true ->reachable_collective initial state ->
 collective_settings state={|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|} ->
 collective_capabilities state=capabilities ->
 nth_error(collective_threads state)index=Some(nonwaiting_thread(coarsened_virtual_context factor original physical member)generation
 (ThreadRunning(fragment_outer_exit source_frame)(fragment_outer_types source_frame)
 (fold_right RegionDo(fragment_replace_end(fragment_outer_suffix source_frame)body)prefix)source_root
 (fragment_outer_continuation source_frame))) ->
 exists source_setup setup current,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 prefix source_root=Returned source_setup /\
 reachable_collective initial(nonwaiting_update state index(coarsened_virtual_context factor original physical member)generation
 (fragment_control source_frame(ThreadRunning YieldExit[]body source_setup FinishThread))(collective_memory state)) /\
 environments_agree_below bound source_setup current /\
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix body)following)parent rest)
 (coarsened_member_entry_steps prefix)
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[]body current FinishThread)).
Proof.
 intros bound limits factor original physical member prefix body cfg initial certificate state capabilities generation index
 source_frame source_root parent expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Void Reach Settings Capabilities Selected.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member)as Virtual.
 pose proof(coalesced_valid_bound_context limits original(coarsened_virtual_context factor original physical member)eq_refl Virtual)as Bound.
 destruct(admitted_pure_setup_complete prefix initial certificate state
 {|settings_limits:=limits;settings_shape:=original;settings_memory:=cfg|}capabilities
 (coarsened_virtual_context factor original physical member)generation(fragment_outer_exit source_frame)(fragment_outer_types source_frame)
 (fragment_replace_end(fragment_outer_suffix source_frame)body)source_root(fragment_outer_continuation source_frame)index
 Reach Settings Capabilities Bound Selected(coarsened_source_prefix_pure _ _ Prefix))as[source_setup[Source[Run Ready]]].
 destruct(coarsened_phase_member_setup _ _ _ _ _ _ _ Checked Shape Context Member Absent Truth)
 as[setup[Setup[SetupAgree[VirtualBinding[Zero[LocalTruth Fresh]]]]]].
 assert(EntryAgree:environments_agree_below bound source_root setup).
 { intros id Below;rewrite<-(SetupAgree id Below);apply Agree;exact Below. }
 destruct(coarsened_prefix_transport prefix limits factor original physical member bound(bound+5)%nat(bound+6)%nat
 source_root setup source_setup Checked Shape Context Member ltac:(lia)ltac:(lia)EntryAgree Prefix VirtualBinding Zero Source)
 as[current[Mapped[Related Frames]]].
 exists source_setup,setup,current;split;[exact Source|];split;[exact Ready|];split;[exact Related|].
 eapply coarsened_member_entry_path;eassumption.
Qed.
