(** Small-step retained setup, actual post-member entry, complete-launch member
    indices, and frontier transfer for the participant-coarsening certificate. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext CompactParticipants ThreadStep ThreadCorrespondence
 Interleaving Barrier Trace OperationalFork Progress OperationalConfluence.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.BoundedStructured execution.RuntimeResultReadFrames execution.RootEnvironmentFrame scheduling.SmallStepRefocus correspondence.SourceContinuationRefocus execution.RegionExitTransport scheduling.ThreadFragmentContext coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedMemberCall coarsen.CoarsenedMemberBoundary coarsen.CoarsenedMemberPath coarsen.CoarsenedPostEntry coarsen.CoarsenedPoolCorrespondence coarsen.CoarsenedPoolFrontier coarsen.CoarsenedGroupedPool admission.PoolSetupAdmission collective.CollectivePostReplay scheduling.WorkgroupScopedThread scheduling.SilentThreadPath scheduling.ScopedIdentityAgreement.
From Kcert.Test.ir Require Import CoarsenedPhaseProgramRegression WorkgroupScopedRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Module F:=CoarsenedPhaseProgramRegression.
Module S:=WorkgroupScopedRegression.

Definition framed_post:=RegionDo(ScalarInstruction 14
 {|scalar_instruction:=Constant 91;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[])
 (RegionDo(StoreInstruction 0 14[1]%nat)(RegionEnd ReturnExit[])).
Definition framed_before:=match S.scoped_body with
 |RegionDo loop(RegionDo store _)=>[loop;store]|_=>[]end.
Definition framed_body:=fold_right RegionDo(RegionEnd YieldExit[])framed_before.
Definition framed_first:=ThreadRunning YieldExit[]framed_body S.scoped_origin FinishThread.
Definition framed_run count:=run_thread_steps count Index64 F.planned_config S.scoped_old framed_first F.planned_memory.

Example post_results_can_reuse_pre_phase_nested_local_ids:
 continuation_independent_of_prefixb framed_before framed_post=true /\
 root_region_result_ids framed_body=[12]%nat /\In 14%nat(structured_region_identities framed_body).
Proof. vm_compute;repeat split;tauto. Qed.

Example a_post_capture_of_a_root_pre_result_is_refused:
 continuation_independent_of_prefixb framed_before(RegionEnd ReturnExit[12]%nat)=false.
Proof. vm_compute;reflexivity. Qed.

Lemma framed_initial:root_environment_control(source_region_identity_scope framed_post)S.scoped_origin framed_first.
Proof. apply source_prefix_frame_initial;vm_compute;reflexivity. Qed.

Example retained_setup_follows_each_actual_local_step:forall count active memory,
 framed_run count=Returned(active,memory) ->
 root_environment_control(source_region_identity_scope framed_post)S.scoped_origin active.
Proof. intros count active memory Run;eapply root_environment_run_steps;[exact framed_initial|exact Run]. Qed.

Example a_protected_absent_id_can_be_bound_inside_a_nested_scope:
 bind_execution(framed_run 3)(fun '(control,memory)=>match control with
 |ThreadRunning _ _ _ env(ResumeBranch _ (ResumeLoop _ FinishThread))=>Returned(env 14%nat,S.scoped_origin 14%nat)
 |_=>Unsupported "expected nested local"end)=Returned(Some(ScalarBinding(Bits(Integer W32)43)),None).
Proof. vm_compute;reflexivity. Qed.

Example nested_exit_restores_the_absent_post_result:
 bind_execution(framed_run 14)(fun '(control,memory)=>match control with
 |ThreadRunning YieldExit[](RegionEnd YieldExit[])env FinishThread=>Returned(env 14%nat,env 12%nat)
 |_=>Unsupported "expected pre-phase boundary"end)=Returned(None,Some(ScalarBinding(Bits(Integer W32)45))).
Proof. vm_compute;reflexivity. Qed.

Example actual_boundary_retains_every_post_observation:forall after memory,
 framed_run 14=Returned(ThreadRunning YieldExit[](RegionEnd YieldExit[])after FinishThread,memory) ->
 environments_agree_in_scope(source_region_identity_scope framed_post)after S.scoped_origin.
Proof.
 intros after memory Run;apply source_prefix_frame_boundary.
 eapply root_environment_run_steps;[exact framed_initial|exact Run].
Qed.

Definition framed_parent:runtime_environment:=fun id=>if Nat.eqb id 20 then Some(ScalarBinding(Bits(Integer W1)1))else S.scoped_candidate id.
Definition framed_after:=match framed_run 14 with Returned(ThreadRunning _ _ _ env _,_)=>env|_=>S.scoped_origin end.
Definition framed_published:=match framed_run 14 with Returned(_,memory)=>memory|_=>F.planned_memory end.
Definition framed_boundary_shapeb:=match framed_run 14 with
 |Returned(ThreadRunning YieldExit[](RegionEnd YieldExit[])_ FinishThread,_)=>true|_=>false end.
Lemma framed_boundary_shape:framed_boundary_shapeb=true.
Proof. vm_compute;reflexivity. Qed.
Lemma framed_completed:framed_run 14=Returned
 (ThreadRunning YieldExit[](RegionEnd YieldExit[])framed_after FinishThread,framed_published).
Proof.
 pose proof framed_boundary_shape as Shape;unfold framed_boundary_shapeb in Shape.
 unfold framed_after,framed_published.
 destruct(framed_run 14)as[[control memory]|reason| |reason|reason];try discriminate.
 destruct control as[expected types body env rest|];try discriminate.
 destruct expected,types,body,rest;try discriminate.
 all:destruct kind,values;discriminate||reflexivity.
Qed.
Definition framed_candidate_first:=ThreadRunning ReturnExit[]
 (RegionDo(coarsened_phase_member 2 F.planned_source_shape 20 1[](region_with_exit YieldExit framed_post))(RegionEnd ReturnExit[]))
 framed_parent FinishThread.

Example post_source_embedding_is_the_original_program:
 fragment_control coarsened_source_post_frame
 (ThreadRunning YieldExit[](region_with_exit YieldExit framed_post)framed_after FinishThread)=
 initial_thread_control framed_post framed_after.
Proof. apply coarsened_source_post_exact;reflexivity. Qed.

Example post_member_and_original_source_write_the_same_bits:
 bind_execution(run_thread_steps 3 Index64 F.planned_config S.scoped_old
 (initial_thread_control framed_post framed_after)framed_published)(fun '(control,memory)=>
 bind_execution(eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=1|}memory 0 0 Store32)
 (fun value=>Returned(control,value)))=Returned(ThreadFinished,Bits(Integer W32)91) /\
 bind_execution(run_thread_steps 13 Index64 F.planned_config S.scoped_new framed_candidate_first framed_published)
 (fun '(control,memory)=>bind_execution(eval_byte_load Index64 F.planned_config{|context_block:=0;context_thread:=0|}memory 0 0 Store32)
 (fun value=>Returned(control,value)))=Returned(ThreadFinished,Bits(Integer W32)91).
Proof. vm_compute;split;reflexivity. Qed.

Example checked_post_entry_uses_retained_setup_without_rerunning_the_source:
 exists setup current,
 workgroup_scoped_controls 20(structured_region_identities framed_post)
 (ThreadRunning YieldExit[](region_with_exit YieldExit framed_post)framed_after FinishThread)
 (ThreadRunning YieldExit[](region_with_exit YieldExit framed_post)current FinishThread) /\
 silent_thread_path Index64 F.planned_config S.scoped_new framed_candidate_first 8
 (fragment_control(coarsened_member_body_frame ReturnExit[](RegionEnd ReturnExit[])framed_parent setup FinishThread)
 (ThreadRunning YieldExit[](region_with_exit YieldExit framed_post)current FinishThread)).
Proof.
 eapply(coarsened_post_member_entry 20 a100_launch_limits 2 F.planned_source_shape
 (F.planned_context F.planned_target_shape 0)1[]framed_post F.planned_config
 S.scoped_origin S.scoped_origin framed_after framed_parent ReturnExit[](RegionEnd ReturnExit[])FinishThread).
 - constructor;vm_compute;reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - lia.
 - intros id Above;unfold framed_parent;assert(Different:Nat.eqb id 20=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold S.scoped_candidate,S.scoped_env;do 7(destruct id as[|id];[lia|]);
   destruct id;[reflexivity|];cbn;destruct id;[reflexivity|];
   repeat match goal with|-context[match ?n with _=>_ end]=>destruct n;[reflexivity|]end;reflexivity.
 - intros id Below;unfold framed_parent;assert(Different:Nat.eqb id 20=false)by(apply Nat.eqb_neq;lia).
   rewrite Different;unfold S.scoped_origin,S.scoped_candidate,S.scoped_env.
   do 20(destruct id as[|id];[reflexivity|]);lia.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - eapply(root_environment_run_steps 14 _ _ Index64 F.planned_config S.scoped_old framed_first F.planned_memory _ framed_published);
   [exact framed_initial|exact framed_completed].
Qed.

Example two_physical_threads_select_distinct_source_participants:forall first second first_member second_member,
 first<>second ->(first_member<2)%nat ->(second_member<2)%nat ->
 coarsened_source_index 2 first first_member<>coarsened_source_index 2 second second_member.
Proof. intros;eapply coarsened_source_indices_distinct;lia. Qed.

Example canonical_four_to_two_pool_indices:
 map(fun coordinates=>let '(physical,member):=coordinates in coarsened_source_index 2 physical member)
 [(0%nat,0%nat);(0%nat,1%nat);(1%nat,0%nat);(1%nat,1%nat)]=[0;1;2;3]%nat.
Proof. reflexivity. Qed.

Example the_last_member_of_the_full_awq_launch_has_the_last_source_index:
 2*(512*128-1)+1=512*256-1.
Proof. reflexivity. Qed.

Example actual_complete_pool_lookup_uses_the_virtual_context:
 launch_participant_context F.planned_source_shape(Z.of_nat(coarsened_source_index 2 1 1))=
 coarsened_virtual_context 2 F.planned_source_shape(launch_participant_context F.planned_target_shape 1)1.
Proof. eapply(coarsened_complete_context_member a100_launch_limits 2 F.planned_source_shape 1 1);
 [constructor;vm_compute;reflexivity|vm_compute;lia|vm_compute;lia]. Qed.

Example whole_pool_frontiers_follow_the_admitted_source:forall source target member,
 frontier_nonconflicting source ->coarsened_frontier_reflects 2 member source target ->frontier_nonconflicting target.
Proof. intros source target member Front Reflect;eapply(coarsened_pool_frontier_nonconflicting 2 member source target);
 [lia|exact Front|exact Reflect]. Qed.

Definition pool_setup_following:=fold_right RegionDo
 (RegionDo(BarrierInstruction(coarsened_phase_barrier F.planned_source)[])(coarsened_phase_after F.planned_source))
 (coarsened_phase_before F.planned_source).
Definition pool_setup_initial:barrier_state:={|
 collective_settings:=F.planned_settings F.planned_source_shape;
 collective_capabilities:=Kcert.Spec.profiles.a100_v0.Barrier.a100_barrier_capabilities;
 collective_threads:=map(fun tid=>nonwaiting_thread(F.planned_context F.planned_source_shape tid)0
 (initial_thread_control(fold_right RegionDo pool_setup_following F.planned_prefix)F.planned_env))[0;1;2;3];
 collective_memory:=F.planned_memory;collective_publications:=[]|}.
Lemma pool_setup_entries:Forall(pure_pool_setup_entry(collective_settings pool_setup_initial)F.planned_prefix pool_setup_following)
 (collective_threads pool_setup_initial).
Proof.
 apply Forall_forall;intros thread Member;cbn[pool_setup_initial collective_threads map]in Member.
 destruct Member as[<-|[<-|[<-|[<-|[]]]]].
 all:do 6 eexists;split;[reflexivity|vm_compute;reflexivity].
Qed.
Example complete_source_admission_initializes_every_logical_setup:forall(certificate:operational_source_certificate pool_setup_initial),
 exists staged schedule,
 Forall2(pure_pool_setup_pair(collective_settings pool_setup_initial)F.planned_prefix pool_setup_following)
 (collective_threads pool_setup_initial)staged /\
 run_trace schedule pool_setup_initial=Returned(with_collective pool_setup_initial staged F.planned_memory[],[]) /\
 reachable_collective pool_setup_initial(with_collective pool_setup_initial staged F.planned_memory[]).
Proof.
 intro certificate;eapply admitted_complete_pool_setup;
 [exact certificate|constructor|vm_compute;reflexivity|exact pool_setup_entries].
Qed.
Example grouped_members_cover_both_virtual_threads_of_a_physical_thread:
 coarsened_cell_members 2(collective_threads pool_setup_initial)1=
 [nth_error(collective_threads pool_setup_initial)2;nth_error(collective_threads pool_setup_initial)3].
Proof. reflexivity. Qed.
Example a_source_step_in_another_group_retains_the_current_group:forall next,
 coarsened_cell_members 2(replace_collective 0 next(collective_threads pool_setup_initial))1=
 coarsened_cell_members 2(collective_threads pool_setup_initial)1.
Proof. intro next;apply(coarsened_cell_other_update 2 _ 0 0 next 1);lia. Qed.
