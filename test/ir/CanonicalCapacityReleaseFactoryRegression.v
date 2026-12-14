(** A distinct eight-lane syntax instantiates the generic release constructor. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress BlockCommutation CollectiveRank.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout Barrier.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity boolean.CanonicalCapacityRelease.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
From Kcert.Test.ir Require Import CheckedBooleanCollectiveRegression.
Import ListNotations.
Definition factory_eight_start:=match eight_initialized with Returned state=>state|_=>{|collective_settings:=eight_settings;collective_capabilities:=a100_barrier_capabilities;collective_threads:=[];collective_memory:=eight_memory;collective_publications:=[]|}end.
Definition factory_eight_run:=run_trace eight_before_release_schedule factory_eight_start.
Definition factory_eight_waiting:=match factory_eight_run with Returned(state,_)=>state|_=>factory_eight_start end.
Definition factory_eight_environment lane:=match nth_error(collective_threads factory_eight_waiting)lane with Some thread=>match collective_wait thread with
 Some wait=>match wait_resume wait with ThreadRunning _ _ _ env _=>env|_=>eight_environment end|_=>eight_environment end|_=>eight_environment end.
Definition factory_eight_result lane:canonical_capacity_result:={|capacity_result_index:=lane;capacity_result_original:={|collective_thread:={|thread_context:=eight_physical(Z.of_nat lane);thread_state:=ThreadRunning ReturnExit[]eight_body eight_environment FinishThread|};collective_generation:=0;collective_wait:=None|};
 capacity_result_before:=factory_eight_start;capacity_result_setup:=eight_environment;capacity_result_raw:=0;capacity_result_flag:=1;capacity_result_publication:=factory_eight_environment lane|}.
Definition factory_eight_results:=map factory_eight_result(seq 0 8).
Example distinct_capacity_has_eight_actual_waiting_threads:match factory_eight_run with Returned(state,_)=>forallb(fun thread=>match collective_wait thread with Some _=>true|_=>false end)(collective_threads state)|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Lemma factory_eight_valid:collective_valid factory_eight_waiting.
Proof.
 assert(Initialized:eight_initialized=Returned factory_eight_start).
 { unfold factory_eight_start;destruct eight_initialized as[state|reason| |reason|reason]eqn:Run;[reflexivity| | | |];pose proof actual_full_eight_lane_initializer_accepts as Accepted;rewrite Run in Accepted;discriminate. }
 unfold factory_eight_waiting;destruct factory_eight_run as[[state events]|reason| |reason|reason]eqn:Run.
 - unfold factory_eight_run in Run;eapply reachable_collective_valid;[eapply initialize_barriers_valid;exact Initialized|];eapply run_trace_reachable;[constructor|exact Run].
 - pose proof distinct_capacity_has_eight_actual_waiting_threads as Accepted;rewrite Run in Accepted;discriminate.
 - pose proof distinct_capacity_has_eight_actual_waiting_threads as Accepted;rewrite Run in Accepted;discriminate.
 - pose proof distinct_capacity_has_eight_actual_waiting_threads as Accepted;rewrite Run in Accepted;discriminate.
 - pose proof distinct_capacity_has_eight_actual_waiting_threads as Accepted;rewrite Run in Accepted;discriminate.
Qed.
Lemma factory_eight_indices:map capacity_result_index factory_eight_results=seq 0(length(collective_threads factory_eight_waiting)).
Proof. vm_compute;reflexivity. Qed.
Lemma factory_eight_result_at:forall result,In result factory_eight_results->nth_error(collective_threads factory_eight_waiting)(capacity_result_index result)=Some(arrived_ordinary_thread
 (thread_context(collective_thread(capacity_result_original result)))0 ReturnExit[](protocol_barrier eight_protocol)(protocol_post eight_protocol)(capacity_result_publication result)FinishThread).
Proof.
 intros result Member;unfold factory_eight_results in Member;apply in_map_iff in Member as[lane[Same Member]];subst result;apply in_seq in Member.
 do 8 (destruct lane as[|lane];[vm_compute;reflexivity|]);lia.
Qed.
Theorem distinct_eight_capacity_uses_shared_release_factory:
 let thread:=arrived_ordinary_thread(eight_physical 0)0 ReturnExit[](protocol_barrier eight_protocol)(protocol_post eight_protocol)(factory_eight_environment 0)FinishThread in
 let publication:=release_publication thread(canonical_capacity_wait eight_protocol(factory_eight_environment 0))(collective_threads factory_eight_waiting)in
 traced_action(ReleaseBlock 0)factory_eight_waiting=Returned(released_state factory_eight_waiting(block_of_thread thread)publication,[PublicationEvent publication]).
Proof.
 apply(actual_full_canonical_capacity_releases eight_protocol factory_eight_waiting factory_eight_results factory_eight_valid factory_eight_indices factory_eight_result_at(factory_eight_result 0));vm_compute;auto.
Qed.
