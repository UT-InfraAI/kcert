From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ThreadStep ThreadCorrespondence Interleaving Barrier Trace.
From Kcert.Analyses Require Import collective.CollectivePostReplay.
From Kcert.Test.ir Require Import CollectivePostReplayRegression OrdinaryCollectiveReplayRegression.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
Open Scope Z_scope.

Example actual_prefix_and_arrival_are_constructed : forall generation,
 exists prefix events,
 let before:=nonwaiting_update(publication_pool generation)0(replay_context 0)generation publication_wait_control replay_final in
 let waiting:=with_collective(publication_pool generation)
  (replace_collective 0(arrived_ordinary_thread(replay_context 0)generation ReturnExit [] publication_operation
   (RegionEnd ReturnExit [])replay_env FinishThread)(collective_threads(publication_pool generation)))replay_final [] in
 run_trace prefix(publication_pool generation)=Returned(before,events)/\
 traced_action(AdvanceThread 0)before=Returned(waiting,[])/\
 run_trace(prefix++[AdvanceThread 0])(publication_pool generation)=Returned(waiting,events).
Proof.
 intros generation.
 assert(Run:thread_execution Scalar.Index64 replay_config
 (LaunchContext.PhysicalContext a100_launch_limits(replay_context 0))
 publication_control replay_memory publication_wait_control replay_final).
 { apply(run_thread_steps_execution 1);exact actual_publication_prefix_ends_at_the_barrier. }
 assert(Context:LaunchContext.check_bound_launch_context a100_launch_limits replay_shape(replay_context 0)=Returned tt).
 { vm_compute;reflexivity. }
 exact(actual_ordinary_prefix_and_barrier_arrival replay_settings a100_barrier_capabilities
 (replay_context 0)generation publication_control replay_memory ReturnExit [] publication_operation
 (RegionEnd ReturnExit [])replay_env FinishThread replay_final(publication_pool generation)0%nat
 Context eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Run).
Qed.

Example arrival_preserves_published_word :
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](publication_pool 7))
 (fun '(state,_)=>Returned(collective_memory state))=Returned replay_final.
Proof. vm_compute;reflexivity. Qed.

Example arrival_preserves_waiting_neighbor :
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](publication_pool 7))
 (fun '(state,_)=>Returned(nth_error(collective_threads state)1))=Returned(Some replay_waiting).
Proof. vm_compute;reflexivity. Qed.

Example arrival_records_generation_and_resume :
 bind_execution(run_trace[AdvanceThread 0;AdvanceThread 0](publication_pool 7))
 (fun '(state,_)=>Returned(nth_error(collective_threads state)0))=
 Returned(Some(arrived_ordinary_thread(replay_context 0)7 ReturnExit [] publication_operation
 (RegionEnd ReturnExit [])replay_env FinishThread)).
Proof. vm_compute;reflexivity. Qed.
