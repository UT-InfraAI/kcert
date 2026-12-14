(** A pre-barrier member retains the setup values and absent result bindings
    that its post-barrier continuation observes. The frame follows actual steps. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.BoundedStructured scheduling.ScopedIdentityAgreement execution.RuntimeResultReadFrames correspondence.SourceContinuationRefocus scheduling.ThreadFragmentContext scheduling.WorkgroupFragmentSimulation execution.RootEnvironmentFrame.
Import ListNotations.

Theorem source_prefix_frame_initial:forall instructions post setup,
 continuation_independent_of_prefixb instructions post=true ->
 root_environment_control(source_region_identity_scope post)setup
 (ThreadRunning YieldExit[](fold_right RegionDo(RegionEnd YieldExit[])instructions)setup FinishThread).
Proof.
 intros instructions post setup Checked;apply RootEnvironmentTop.
 - rewrite root_result_ids_prefix;intros id Member;eapply result_ids_disjointb_sound;[exact Checked|exact Member].
 - apply environments_agree_in_scope_refl.
Qed.

Theorem source_prefix_frame_step:forall observed setup frame iw cfg context control memory active final,
 root_environment_control observed setup control ->fragment_internalb control=true ->
 step_thread iw cfg context(fragment_control frame control)memory=Returned(active,final) ->
 exists next,active=fragment_control frame next /\
 step_thread iw cfg context control memory=Returned(next,final) /\root_environment_control observed setup next.
Proof.
 intros observed setup frame iw cfg context control memory active final Frame Internal Step.
 destruct(fragment_step_inverse _ _ _ _ _ _ _ _ Internal Step)as[next[Local Active]].
 exists next;split;[exact Active|];split;[exact Local|eapply root_environment_step;eassumption].
Qed.

Theorem source_prefix_frame_boundary:forall post setup after,
 root_environment_control(source_region_identity_scope post)setup
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])after FinishThread) ->
 environments_agree_in_scope(source_region_identity_scope post)after setup.
Proof. intros;eapply root_environment_at_boundary;exact H. Qed.
