(** Actual entry and exit of generated logical-member scopes. Entry uses only
    setup execution. It does not require a completed source body execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedThreadSetup coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseMemberExecution affine.LaunchDimensionConstants scheduling.ThreadFragmentContext execution.VoidScopeControl.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_member_body_frame expected types following parent setup rest:=
 void_scope_frame YieldExit[](RegionEnd YieldExit[])setup
 (ResumeBranch(void_scope_parent expected types following parent)rest).

Theorem coarsened_member_enter_body : forall bound limits factor original physical member prefix body cfg
 source_root source_setup parent memory expected types following rest,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->
 0<=member<factor ->environment_absent_above(bound+1)%nat parent ->
 environments_agree_below bound source_root parent ->lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->fragment_void_rootb YieldExit body=true ->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 prefix source_root=Returned source_setup ->
 exists setup current,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])parent=Returned setup /\
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_rewrite_prefix original(bound+5)%nat(bound+6)%nat prefix)setup=Returned current /\
 environments_agree_below bound source_setup current /\
 thread_execution(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix body)following)parent rest)memory
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[]body current FinishThread))memory.
Proof.
 intros bound limits factor original physical member prefix body cfg source_root source_setup parent memory expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Void Source.
 destruct(coarsened_phase_member_setup _ _ _ _ _ _ _ Checked Shape Context Member Absent Truth)
 as[setup[Setup[SetupAgree[Virtual[Zero[LocalTruth Fresh]]]]]].
 assert(EntryAgree:environments_agree_below bound source_root setup).
 { intros id Below;rewrite<-(SetupAgree id Below);apply Agree;exact Below. }
 destruct(coarsened_prefix_transport prefix limits factor original physical member bound(bound+5)%nat(bound+6)%nat
 source_root setup source_setup Checked Shape Context Member ltac:(lia)ltac:(lia)EntryAgree Prefix Virtual Zero Source)
 as[current[Mapped[Related Frames]]].
 exists setup,current;split;[exact Setup|];split;[exact Mapped|];split;[exact Related|].
 set(outer:=void_scope_parent expected types following parent).
 set(inner:=void_scope_parent YieldExit[](RegionEnd YieldExit[])setup).
 assert(Plug:fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[]body current FinishThread)=
 ThreadRunning YieldExit[]body current(ResumeBranch inner(ResumeBranch outer rest))).
 { change(ThreadRunning YieldExit[](fragment_replace_end(RegionEnd YieldExit[])body)current
   (ResumeBranch inner(ResumeBranch outer rest))=ThreadRunning YieldExit[]body current
   (ResumeBranch inner(ResumeBranch outer rest))).
   rewrite(fragment_void_root_suffix body YieldExit Void);reflexivity. }
 rewrite Plug.
 pose proof(pure_prefix_thread_execution
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])
 (launch_index_width limits)cfg(PhysicalContext limits physical)YieldExit[]
 (RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)(RegionEnd YieldExit[]))
 parent setup memory(ResumeBranch outer rest)Context
 ltac:(rewrite forallb_app,coarsened_member_setup_pure;reflexivity)Setup)as Generated.
 pose proof(pure_prefix_thread_execution(coarsened_rewrite_prefix original(bound+5)%nat(bound+6)%nat prefix)
 (launch_index_width limits)cfg(PhysicalContext limits physical)YieldExit[]body setup current memory
 (ResumeBranch inner(ResumeBranch outer rest))Context(coarsened_rewritten_prefix_pure _ _ _ _ _ Prefix)Mapped)as Rewritten.
 eapply thread_execution_step.
 - unfold coarsened_phase_member;apply void_scope_entry;[exact Context|exact Truth].
 - eapply thread_execution_trans;[exact Generated|].
   eapply thread_execution_step.
   + unfold coarsened_member_call;apply void_scope_entry;[exact Context|exact LocalTruth].
   + exact Rewritten.
Qed.

Theorem coarsened_member_close_scopes : forall iw cfg context expected types following parent setup local rest memory,
 check_execution_context iw context=Returned tt ->
 run_thread_steps 2 iw cfg context
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))memory=
 Returned(ThreadRunning expected types following parent rest,memory).
Proof.
 intros iw cfg context expected types following parent setup local rest memory Context.
 cbn[run_thread_steps];unfold coarsened_member_body_frame.
 rewrite(void_scope_exit iw cfg context YieldExit[](RegionEnd YieldExit[])setup local
 (ResumeBranch(void_scope_parent expected types following parent)rest)memory Context);cbn[bind_execution].
 pose proof(void_scope_exit iw cfg context expected types following parent setup rest memory Context)as Exit.
 change(step_thread iw cfg context(ThreadRunning YieldExit[](RegionEnd YieldExit[])setup
 (ResumeBranch(void_scope_parent expected types following parent)rest))memory=
 Returned(ThreadRunning expected types following parent rest,memory))in Exit.
 rewrite Exit;reflexivity.
Qed.

Theorem coarsened_member_exit_steps_silent : forall iw cfg context expected types following parent setup local rest memory,
 thread_access iw cfg context
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))memory=Returned None /\
 thread_access iw cfg context
 (fragment_control(void_scope_frame expected types following parent rest)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])setup FinishThread))memory=Returned None.
Proof. intros;split;reflexivity. Qed.

Definition coarsened_source_pre_frame source:thread_fragment_context:={|
 fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source);
 fragment_outer_continuation:=FinishThread|}.
Theorem coarsened_source_pre_boundary : forall source env,
 fragment_control(coarsened_source_pre_frame source)
 (ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source))env FinishThread)=
 ThreadRunning ReturnExit[](fold_right RegionDo
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))
 (coarsened_phase_before source))env FinishThread.
Proof. intros;change(ThreadRunning ReturnExit[](fragment_replace_end
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_before source)))env FinishThread=
 ThreadRunning ReturnExit[](fold_right RegionDo
 (RegionDo(BarrierInstruction(coarsened_phase_barrier source)[])(coarsened_phase_after source))
 (coarsened_phase_before source))env FinishThread).
 rewrite fragment_replace_end_prefix;reflexivity. Qed.
