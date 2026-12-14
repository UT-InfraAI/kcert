(** Generated member entry and exit are silent finite control paths. The
    witnesses remain valid after arbitrary writes by other physical threads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import prefix.PurePrefix coarsen.CoarsenedMemberCall coarsen.CoarsenedPhaseProgram coarsen.CoarsenedThreadSetup coarsen.CoarsenedPrefixTransport coarsen.CoarsenedPhaseMemberExecution coarsen.CoarsenedMemberBoundary affine.LaunchDimensionConstants scheduling.ThreadFragmentContext execution.VoidScopeControl scheduling.SilentThreadPath.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_member_entry_steps(prefix:list structured_instruction):= (8+length prefix)%nat.

Theorem coarsened_member_entry_path : forall bound iw cfg limits factor original physical member prefix body
 expected types following parent setup current rest,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->lookup_scalar setup bound=Returned(Bits(Integer W1)1) ->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->fragment_void_rootb YieldExit body=true ->
 eval_pure_prefix iw(PhysicalContext limits physical)
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])parent=Returned setup ->
 eval_pure_prefix iw(PhysicalContext limits physical)
 (coarsened_rewrite_prefix original(bound+5)%nat(bound+6)%nat prefix)setup=Returned current ->
 silent_thread_path iw cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix body)following)parent rest)
 (coarsened_member_entry_steps prefix)
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[]body current FinishThread)).
Proof.
 intros bound iw cfg limits factor original physical member prefix body expected types following parent setup current rest
 Context Truth LocalTruth Prefix Void Setup Mapped.
 set(outer:=void_scope_parent expected types following parent).
 set(inner:=void_scope_parent YieldExit[](RegionEnd YieldExit[])setup).
 assert(Plug:fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[]body current FinishThread)=
 ThreadRunning YieldExit[]body current(ResumeBranch inner(ResumeBranch outer rest))).
 { change(ThreadRunning YieldExit[](fragment_replace_end(RegionEnd YieldExit[])body)current
   (ResumeBranch inner(ResumeBranch outer rest))=ThreadRunning YieldExit[]body current(ResumeBranch inner(ResumeBranch outer rest))).
   rewrite(fragment_void_root_suffix _ _ Void);reflexivity. }
 rewrite Plug.
 pose proof(pure_prefix_silent_path
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]])
 iw cfg(PhysicalContext limits physical)YieldExit[]
 (RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)(RegionEnd YieldExit[]))
 parent setup(ResumeBranch outer rest)Context ltac:(rewrite forallb_app,coarsened_member_setup_pure;reflexivity)Setup)as Generated.
 pose proof(pure_prefix_silent_path(coarsened_rewrite_prefix original(bound+5)%nat(bound+6)%nat prefix)
 iw cfg(PhysicalContext limits physical)YieldExit[]body setup current(ResumeBranch inner(ResumeBranch outer rest))
 Context(coarsened_rewritten_prefix_pure _ _ _ _ _ Prefix)Mapped)as Rewritten.
 assert(Inner: silent_thread_path iw cfg(PhysicalContext limits physical)
 (ThreadRunning YieldExit[](RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)
 (RegionEnd YieldExit[]))setup(ResumeBranch outer rest))
 (1+length(coarsened_rewrite_prefix original(bound+5)%nat(bound+6)%nat prefix))%nat
 (ThreadRunning YieldExit[]body current(ResumeBranch inner(ResumeBranch outer rest)))).
 { eapply silent_path_append;[unfold coarsened_member_call;apply void_scope_entry_path;assumption|exact Rewritten]. }
 assert(Tail:=silent_path_append _ _ _ _ _ _ Generated _ _ Inner).
 assert(Entry:=void_scope_entry_path iw cfg(PhysicalContext limits physical)expected types bound
 (fold_right RegionDo(RegionDo(coarsened_member_call original(bound+5)%nat(bound+6)%nat bound prefix body)(RegionEnd YieldExit[]))
 (coarsened_thread_setup factor member(bound+1)%nat++[ScalarInstruction(bound+6)%nat(launch_index_constant 0)[]]))
 (RegionEnd YieldExit[])following parent rest Context Truth).
 pose proof(silent_path_append _ _ _ _ _ _ Entry _ _ Tail)as Complete.
 unfold coarsened_rewrite_prefix in Complete;rewrite length_map in Complete.
 change(silent_thread_path iw cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix body)following)parent rest)
 (coarsened_member_entry_steps prefix)
 (ThreadRunning YieldExit[]body current(ResumeBranch inner(ResumeBranch outer rest))))in Complete.
 exact Complete.
Qed.

Theorem coarsened_member_close_path : forall iw cfg context expected types following parent setup local rest,
 check_execution_context iw context=Returned tt ->
 silent_thread_path iw cfg context
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))2
 (ThreadRunning expected types following parent rest).
Proof.
 intros iw cfg context expected types following parent setup local rest Context.
 change(silent_thread_path iw cfg context
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])local
 (ResumeBranch(void_scope_parent YieldExit[](RegionEnd YieldExit[])setup)
 (ResumeBranch(void_scope_parent expected types following parent)rest)))2
 (ThreadRunning expected types following parent rest)).
 eapply silent_path_append with(count:=1%nat)(remaining:=1%nat).
 - apply void_scope_exit_path;exact Context.
 - apply void_scope_exit_path;exact Context.
Qed.
