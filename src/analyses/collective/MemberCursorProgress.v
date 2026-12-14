(** A live source member cannot disappear during silent generated startup.
    Ready members expose either an internal body step or their root boundary. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import scheduling.ThreadFragmentContext collective.FragmentInternalProgress scheduling.SilentThreadPath scheduling.WorkgroupScopedThread scheduling.WorkgroupMemberCursor coalesce.CoalescedControlTransport.

Theorem silent_path_unfinished:forall iw cfg context first remaining final,
 silent_thread_path iw cfg context first remaining final ->final<>ThreadFinished ->first<>ThreadFinished.
Proof.
 intros iw cfg context first remaining final Path Live Finished;subst first.
 inversion Path;subst;[contradiction|].
 match goal with H:forall memory,_ |- _=>destruct(H(fun _=>None))as[Step Access] end.
 unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|reason| |reason|reason];discriminate.
Qed.

Theorem workgroup_scoped_finished_iff:forall bound observations first second,
 workgroup_scoped_controls bound observations first second ->(first=ThreadFinished <->second=ThreadFinished).
Proof. intros bound observations first second Related;destruct Related;split;discriminate||reflexivity. Qed.

Theorem workgroup_member_cursor_unfinished:forall bound observations retain setup iw cfg context source_frame target_frame remaining first current,
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame remaining first current ->
 first<>ThreadFinished ->current<>ThreadFinished.
Proof.
 intros bound observations retain setup iw cfg context source_frame target_frame remaining first current Cursor Live.
 destruct Cursor as[source target current count Related Frame Path].
 eapply silent_path_unfinished;[exact Path|];intro Finished.
 apply fragment_control_finished_iff in Finished.
 apply(proj2(workgroup_scoped_finished_iff _ _ _ _ Related))in Finished.
 subst source;apply Live;reflexivity.
Qed.

Theorem workgroup_member_cursor_ready_cases:forall bound observations retain setup iw cfg context source_frame target_frame first current,
 workgroup_member_cursor bound observations retain setup iw cfg context source_frame target_frame 0 first current ->
 first<>ThreadFinished ->
 (exists source target,first=fragment_control source_frame source /\current=fragment_control target_frame target /\
 workgroup_scoped_controls bound observations source target /\
 RootEnvironmentFrame.root_environment_control retain setup source /\fragment_internalb source=true) \/
 (exists env,first=ThreadRunning(fragment_outer_exit source_frame)(fragment_outer_types source_frame)
 (fragment_outer_suffix source_frame)env(fragment_outer_continuation source_frame)).
Proof.
 intros bound observations retain setup iw cfg context source_frame target_frame first current Cursor Live.
 destruct(workgroup_member_cursor_ready _ _ _ _ _ _ _ _ _ _ _ Cursor)as[source[target[First[Current[Related Frame]]]]].
 destruct(fragment_internalb source)eqn:Internal.
 - left;exists source,target;auto.
 - right;rewrite First;apply fragment_noninternal_root;[|exact Internal].
   intro Finished;subst source;apply Live;rewrite First;reflexivity.
Qed.
