(** After collective release, replay setup from its retained original result.
    The pre-phase small-step frame relates the actual source continuation to
    the generated member. No second execution of source setup is required. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.BoundedStructured prefix.PurePrefix execution.CheckedStructuredIdentities coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedMemberCall coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseMemberExecution coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath coalesce.CoalescedIdentityTransport affine.LaunchDimensionConstants scheduling.ThreadFragmentContext scheduling.SilentThreadPath execution.RootEnvironmentFrame scheduling.SmallStepRefocus scheduling.ScopedIdentityAgreement correspondence.SourceContinuationRefocus execution.RegionExitTransport execution.StructuredBodyCorrespondence coalesce.CoalescedControlTransport scheduling.WorkgroupScopedThread.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_source_post_frame:thread_fragment_context:={|
 fragment_outer_exit:=ReturnExit;fragment_outer_types:=[];
 fragment_outer_suffix:=RegionEnd ReturnExit[];fragment_outer_continuation:=FinishThread|}.

Theorem coarsened_source_post_exact:forall post env,
 coarsened_phase_void_returnb post=true ->
 fragment_control coarsened_source_post_frame
 (ThreadRunning YieldExit[](region_with_exit YieldExit post)env FinishThread)=initial_thread_control post env.
Proof.
 intros post env Checked.
 change(ThreadRunning ReturnExit[](fragment_replace_end(RegionEnd ReturnExit[])(region_with_exit YieldExit post))env FinishThread=
 ThreadRunning ReturnExit[]post env FinishThread).
 f_equal;induction post as[kind ids|instruction following IH].
 - destruct kind,ids;cbn[coarsened_phase_void_returnb]in Checked;try discriminate;reflexivity.
 - cbn[coarsened_phase_void_returnb]in Checked;cbn[region_with_exit fragment_replace_end];rewrite IH by exact Checked;reflexivity.
Qed.

Theorem coarsened_source_post_void_fragment:forall post,
 coarsened_phase_void_returnb post=true ->fragment_void_rootb YieldExit(region_with_exit YieldExit post)=true.
Proof.
 induction post as[kind ids|instruction tail IH];intro Void;
 cbn[coarsened_phase_void_returnb]in Void;cbn[region_with_exit fragment_void_rootb].
 - destruct kind,ids;discriminate||reflexivity.
 - exact(IH Void).
Qed.

Theorem coarsened_post_member_entry:forall bound limits factor original physical member prefix post cfg source_root source_setup
 source_after parent expected types following rest,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt ->0<=member<factor ->
 environment_absent_above(bound+1)%nat parent ->environments_agree_below bound source_root parent ->
 lookup_scalar parent bound=Returned(Bits(Integer W1)1) ->forallb(coarsened_prefix_instruction_checkb bound)prefix=true ->
 coarsened_phase_void_returnb post=true ->bounded_structured_regionb bound post=true ->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 prefix source_root=Returned source_setup ->
 root_environment_control(source_region_identity_scope post)source_setup
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])source_after FinishThread) ->
 exists setup current,
 workgroup_scoped_controls bound(structured_region_identities post)
 (ThreadRunning YieldExit[](region_with_exit YieldExit post)source_after FinishThread)
 (ThreadRunning YieldExit[](region_with_exit YieldExit post)current FinishThread) /\
 silent_thread_path(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(RegionDo(coarsened_phase_member factor original bound member prefix(region_with_exit YieldExit post))following)parent rest)
 (coarsened_member_entry_steps prefix)
 (fragment_control(coarsened_member_body_frame expected types following parent setup rest)
 (ThreadRunning YieldExit[](region_with_exit YieldExit post)current FinishThread)).
Proof.
 intros bound limits factor original physical member prefix post cfg source_root source_setup source_after parent expected types following rest
 Checked Shape Context Member Absent Agree Truth Prefix Void Bounded Source Frame.
 destruct(coarsened_phase_member_setup _ _ _ _ _ _ _ Checked Shape Context Member Absent Truth)
 as[setup[Setup[SetupAgree[Virtual[Zero[LocalTruth Fresh]]]]]].
 assert(EntryAgree:environments_agree_below bound source_root setup).
 { intros id Below;rewrite<-(SetupAgree id Below);apply Agree;exact Below. }
 destruct(coarsened_prefix_transport prefix limits factor original physical member bound(bound+5)%nat(bound+6)%nat
 source_root setup source_setup Checked Shape Context Member ltac:(lia)ltac:(lia)EntryAgree Prefix Virtual Zero Source)
 as[current[Mapped[Related Frames]]].
 exists setup,current;split.
 - constructor;[| |constructor].
   + split;[reflexivity|];split;[rewrite region_exit_transport_bounded;exact Bounded|].
     unfold scoped_structured_region,identities_in_scope;rewrite region_exit_transport_identities;apply Forall_forall;auto.
   + intros id Inside;rewrite(source_prefix_frame_boundary _ _ _ Frame id Inside);apply Related.
     exact(proj1(Forall_forall _ _)(checked_structured_identities post bound Bounded)id Inside).
 - eapply coarsened_member_entry_path;try eassumption.
   exact(coarsened_source_post_void_fragment post Void).
Qed.

Theorem coarsened_source_post_finish_path:forall iw cfg context env,
 check_execution_context iw context=Returned tt ->
 silent_thread_path iw cfg context
 (fragment_control coarsened_source_post_frame(ThreadRunning YieldExit[](RegionEnd YieldExit[])env FinishThread))1 ThreadFinished.
Proof.
 intros iw cfg context env Context;econstructor;[|constructor];intro memory;split;[|reflexivity].
 change(step_thread iw cfg context(ThreadRunning ReturnExit[](RegionEnd ReturnExit[])env FinishThread)memory=Returned(ThreadFinished,memory)).
 unfold step_thread;rewrite Context;reflexivity.
Qed.
