(** * Actual mapped prefix setup establishes a serial-order participant frontier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryTotality LaunchContext ThreadStep ThreadCorrespondence
  FixedViews SingleThread Interleaving Barrier.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence base.BoundedEnvironment memory.GlobalMemoryContext execution.IterationControl execution.IterationFrontier admission.MappedControlAdmission admission.MappedCollectiveAdmission mapping.MappedLoopBoundary collective.CollectivePoolExecution correspondence.CanonicalIterationSchedule memory.RankOneAccess.
From Kcert.Analyses Require Import base.LaunchInitialization.
From Kcert.Spec.machine Require Import Trace.
Import ListNotations.
Open Scope Z_scope.

Theorem mapped_participant_setup : forall bound settings P first_context context prefix generated initial first lower upper step induction body
    owner stride memory fuel final,
  check_execution_context (launch_index_width (settings_limits settings)) first_context=Returned tt ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  0<=owner context<stride -> (upper<bound)%nat ->
  forallb (bounded_scalar_prefix_instructionb bound) prefix=true -> forallb (fresh_pure_instructionb bound) generated=true ->
  forallb pure_prefix_instruction (prefix++generated)=true ->
  eval_pure_prefix (launch_index_width (settings_limits settings)) first_context prefix initial=Returned first ->
  (forall parent,eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
    (prefix++generated) initial=Returned parent -> parent lower=Some (ScalarBinding (Bits Index (owner context))) /\
      parent step=Some (ScalarBinding (Bits Index stride))) ->
  mapped_control_admitted (launch_index_width (settings_limits settings)) (settings_memory settings) context
    (settings_shape settings) memory
    (initial_thread_control (iteration_prefix_region (prefix++generated) lower upper step induction body) initial) ->
  control_views P (initial_thread_control (iteration_prefix_region (prefix++generated) lower upper step induction body) initial) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) ReturnExit []
    (iteration_prefix_region (prefix++generated) lower upper step induction body) initial memory=Returned ([],final) ->
  exists high active,
    first upper=Some (ScalarBinding (Bits Index high)) /\ 0<=high /\ 0<stride<scalar_half (launch_index_width (settings_limits settings)) Index /\
    high+stride<=scalar_half (launch_index_width (settings_limits settings)) Index /\
    memory_preserving_participant settings memory P
      (single_thread context (initial_thread_control (iteration_prefix_region (prefix++generated) lower upper step induction body) initial)) active /\
    canonical_iteration_participant bound settings P first induction body owner high stride 0 active.
Proof.
  intros bound settings P first_context context prefix generated initial first lower upper step induction body owner stride memory fuel final
    Hfirst Hcontext Howner Hupperid Hprefix Hgenerated Hpure Efirst Hmapping Hadmitted Hviews Ewhole.
  pose proof (bound_context_execution _ _ _ Hcontext) as Hmapped.
  destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hrest].
  destruct (successful_pure_prefix_entry (prefix++generated) fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) ReturnExit [] (iteration_loop_region lower upper step induction body)
    initial memory [] final Hmapped Hpure Ewhole) as [remaining [parent [Eparent Eremaining]]].
  pose proof (retained_prefix_fresh_agreement prefix generated bound (launch_index_width (settings_limits settings)) first_context
    (PhysicalContext (settings_limits settings) context) initial first parent Hfirst Hmapped Hprefix Hgenerated Efirst Eparent) as Hagree.
  pose proof (pure_prefix_thread_execution (prefix++generated) (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) ReturnExit [] (iteration_loop_region lower upper step induction body)
    initial parent memory FinishThread Hmapped Hpure Eparent) as Hprefix_run.
  destruct (admitted_thread_execution_preserves _ _ _ _ _ _ _ _ _ _ Hprefix_run Hmapped Hshape Hadmitted
    (memory_initialized_extension_refl _)) as [Hboundary Hmemory].
  assert (Hboundary_views:control_views P (ThreadRunning ReturnExit [] (iteration_loop_region lower upper step induction body) parent FinishThread)).
  { eapply thread_execution_views;[exact Hprefix_run|exact Hviews]. }
  destruct (Hmapping _ Eparent) as [Elower Estep].
  destruct (admitted_void_loop_bound_value _ _ _ _ _ _ _ _ _ _ _ _ Hboundary Estep)
    as [high [Eupper [Hhigh [Hstride Hlast]]]].
  destruct (mapped_control_step _ _ _ _ _ _ _ _ Hmapped Hshape Hboundary (memory_initialized_extension_refl _)
    ltac:(discriminate)) as [control [next_memory [Estep_machine [Hnext Hnext_memory]]]].
  rewrite (void_loop_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Hmapped Elower Eupper Estep
    ltac:(lia) ltac:(lia) Hstride) in Estep_machine.
  destruct (enter_loop (launch_index_width (settings_limits settings)) (iteration_parent parent) induction [] [] body
    (owner context) high stride [] FinishThread) as [actual|r| |r|r] eqn:Eenter;cbn [bind_execution] in Estep_machine;try discriminate.
  inversion Estep_machine;subst actual next_memory.
  assert (Hrun:thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context)
    (initial_thread_control (iteration_prefix_region (prefix++generated) lower upper step induction body) initial) memory control memory).
  { eapply thread_execution_trans;[exact Hprefix_run|apply thread_execution_once].
    rewrite (void_loop_step_entry _ _ _ _ _ _ _ _ _ _ _ _ _ Hmapped Elower Eupper Estep ltac:(lia) ltac:(lia) Hstride),Eenter;reflexivity. }
  exists high,(single_thread context control);split.
  - rewrite (Hagree upper Hupperid);exact Eupper.
  - split;[exact Hhigh|];split;[exact Hstride|];split;[exact Hlast|];split.
    + exists context,(initial_thread_control (iteration_prefix_region (prefix++generated) lower upper step induction body) initial),control;
      split;[reflexivity|];split;[reflexivity|];split;[exact Hcontext|];split;[exact Hviews|exact Hrun].
    + exists context,parent,control;split;[reflexivity|];split;[exact Hcontext|];split;[exact Howner|];split;[exact Hagree|];split.
      * eapply thread_execution_views;[exact Hrun|exact Hviews].
      * rewrite (iteration_frontier_initial _ _ (proj1 Hstride) Howner);exact Eenter.
Qed.

Theorem mapped_pool_setup : forall bound settings capabilities P first upper induction body owner stride contexts full initial memory,
  contexts<>[] -> memory_global_domains memory ->
  (forall context,In context contexts -> exists high active,
    first upper=Some (ScalarBinding (Bits Index high)) /\ 0<=high /\
    0<stride<scalar_half (launch_index_width (settings_limits settings)) Index /\
    high+stride<=scalar_half (launch_index_width (settings_limits settings)) Index /\
    memory_preserving_participant settings memory P (single_thread context (initial_thread_control full initial)) active /\
    canonical_iteration_participant bound settings P first induction body owner high stride 0 active) ->
  exists high schedule events state,
    first upper=Some (ScalarBinding (Bits Index high)) /\ 0<=high /\
    0<stride<scalar_half (launch_index_width (settings_limits settings)) Index /\
    high+stride<=scalar_half (launch_index_width (settings_limits settings)) Index /\
    run_trace schedule (initial_launch_state settings capabilities contexts full initial memory)=Returned (state,events) /\
    collective_memory state=memory /\
    canonical_iteration_frontier bound settings P first induction body owner (map owner contexts) high stride 0 state.
Proof.
  intros bound settings capabilities P first upper induction body owner stride contexts full initial memory Hnonempty Hglobal Hsetup.
  destruct contexts as [|head rest];[contradiction|].
  destruct (Hsetup head (or_introl eq_refl)) as [high [active [Ehigh [Hhigh [Hstride [Hlast [Hactive Hcanonical]]]]]]].
  set (contexts:=head::rest).
  assert (Hchoices:forall old,In old (initial_launch_threads contexts full initial) -> exists next,
    memory_preserving_participant settings memory P old next /\
    canonical_iteration_participant bound settings P first induction body owner high stride 0 next /\
    participant_iteration_owner owner old=participant_iteration_owner owner next).
  { intros old Hin;unfold initial_launch_threads in Hin;apply in_map_iff in Hin as [context [<- Hin]].
    destruct (Hsetup context Hin) as [actual [next [Eactual [Ha [Hs [Hl [Hr Hp]]]]]]].
    rewrite Ehigh in Eactual;inversion Eactual;subst actual.
    exists next;split;[exact Hr|];split;[exact Hp|].
    destruct Hr as [same [control [final [Eold [Enext Hrest]]]]].
    inversion Eold;subst same;rewrite Enext;reflexivity. }
  destruct (finite_participant_choices Z (participant_iteration_owner owner) (memory_preserving_participant settings memory P)
    (canonical_iteration_participant bound settings P first induction body owner high stride 0)
    (initial_launch_threads contexts full initial) Hchoices) as [threads [Hpairs [Hfrontier Howners]]].
  destruct (collective_pool_memory_preserving settings memory P _ _ Hpairs
    (initial_launch_state settings capabilities contexts full initial memory) [] [] eq_refl eq_refl
    ltac:(cbn [initial_launch_state collective_threads];rewrite app_nil_r;reflexivity)) as [schedule [events Erun]].
  rewrite app_nil_r in Erun;cbn [app] in Erun.
  exists high,schedule,events,(with_collective (initial_launch_state settings capabilities contexts full initial memory) threads memory []).
  split;[exact Ehigh|];split;[exact Hhigh|];split;[exact Hstride|];split;[exact Hlast|];split;[exact Erun|];split;[reflexivity|].
  unfold canonical_iteration_frontier;cbn [with_collective collective_settings collective_memory collective_threads initial_launch_state];
    split;[reflexivity|];split;[exact Hglobal|];split;[|exact Hfrontier].
  rewrite <-Howners;unfold initial_launch_threads;rewrite map_map;reflexivity.
Qed.
