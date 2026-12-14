From Stdlib Require Import Lists.List Strings.String Bool.Bool NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
From Kcert.Test.ir Require Import CollectivePostReplayRegression.
From Kcert.Analyses Require Import collective.OrdinaryCollectiveReplay.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition publication_operation:barrier_operation:={|barrier_site:=3;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|}.
Definition publication_boundary:=RegionDo(BarrierInstruction publication_operation[])(RegionEnd ReturnExit[]).
Definition publication_body:=RegionDo(StoreInstruction 2 1[0%nat])publication_boundary.
Definition publication_control:=initial_thread_control publication_body replay_env.
Definition publication_wait_control:=initial_thread_control publication_boundary replay_env.
Definition publication_pool generation:barrier_state:={|collective_settings:=replay_settings;
 collective_capabilities:=a100_barrier_capabilities;
 collective_threads:=[nonwaiting_thread(replay_context 0)generation publication_control;replay_waiting];
 collective_memory:=replay_memory;collective_publications:=[]|}.
Example actual_publication_prefix_ends_at_the_barrier:
 run_thread_steps 1 Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))publication_control replay_memory=
 Returned(publication_wait_control,replay_final).
Proof. vm_compute;reflexivity. Qed.
Example ordinary_execution_does_not_cross_the_barrier:
 run_thread_steps 2 Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))publication_control replay_memory=
 Unsupported "gpu.barrier needs collective execution".
Proof. vm_compute;reflexivity. Qed.
Example publication_continuations_can_contain_a_barrier:
 fixed_views_region publication_body=false.
Proof. reflexivity. Qed.
Example the_generic_successful_prefix_embeds_with_its_barrier_continuation:forall generation,
 exists schedule events,run_trace schedule(publication_pool generation)=Returned
 (nonwaiting_update(publication_pool generation)0(replay_context 0)generation publication_wait_control replay_final,events).
Proof.
 intros generation.
 assert(Run:thread_execution Index64 replay_config(PhysicalContext a100_launch_limits(replay_context 0))
 publication_control replay_memory publication_wait_control replay_final).
 { apply(run_thread_steps_execution 1);exact actual_publication_prefix_ends_at_the_barrier. }
 assert(Context:check_bound_launch_context a100_launch_limits replay_shape(replay_context 0)=Returned tt).
 { vm_compute;reflexivity. }
 exact(ordinary_thread_execution_collective_embed replay_settings a100_barrier_capabilities(replay_context 0)generation
 publication_control replay_memory publication_wait_control replay_final Run Context(publication_pool generation)0%nat
 eq_refl eq_refl eq_refl eq_refl).
Qed.
Example the_separate_collective_step_records_actual_arrival:forall generation,
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](publication_pool generation))
 (fun '(state,_)=>Returned(map collective_wait(collective_threads state)))=
 Returned[Some{|wait_occurrence:={|occurrence_site:=3;occurrence_loops:=[];occurrence_generation:=generation|};
 wait_resume:=initial_thread_control(RegionEnd ReturnExit[])replay_env|};Some replay_wait].
Proof. intros;vm_compute;reflexivity. Qed.
