(** A fully enumerated canonical waiting pool enables actual block release. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import LaunchContext ThreadStep Interleaving Barrier Trace BlockCommutation Progress.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import boolean.CanonicalBooleanCapacity.
From Kcert.Analyses Require Import collective.OrdinaryBarrierArrival.
Import ListNotations.
Theorem actual_capacity_trace_contexts:forall schedule state final events,
 run_trace schedule state=Returned(final,events)->
 map(fun t=>thread_context(collective_thread t))(collective_threads final)=map(fun t=>thread_context(collective_thread t))(collective_threads state).
Proof.
 induction schedule as[|action rest IH];intros state final events Run.
 - inversion Run;reflexivity.
 - cbn[run_trace]in Run;destruct(traced_action action state)as[[middle first]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(run_trace rest middle)as[[last later]|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Run;try discriminate;inversion Run;subst final.
   rewrite(IH _ _ _ Tail);pose proof(traced_action_erasure action state)as Erased;rewrite Step in Erased.
   assert(Actual:collective_action action state=Returned middle)by exact(eq_sym Erased).
   destruct action;cbn[collective_action]in Actual.
   + exact(proj1(proj2(proj2(advance_collective_local _ _ _ Actual)))).
   + exact(proj1(proj2(proj2(release_block_contexts_memory _ _ _ Actual)))).
Qed.
Theorem actual_capacity_trace_length:forall schedule state final events,
 run_trace schedule state=Returned(final,events)->length(collective_threads final)=length(collective_threads state).
Proof. intros;pose proof(f_equal (@length launch_context)(actual_capacity_trace_contexts _ _ _ _ H))as Length;rewrite !length_map in Length;exact Length. Qed.
Definition canonical_capacity_wait syntax env:barrier_wait:={|wait_occurrence:={|occurrence_site:=barrier_site(protocol_barrier syntax);occurrence_loops:=[];occurrence_generation:=0|};
 wait_resume:=ThreadRunning ReturnExit[](protocol_post syntax)env FinishThread|}.
Lemma canonical_capacity_thread_wait:forall syntax physical env,
 collective_wait(arrived_ordinary_thread physical 0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)env FinishThread)=Some(canonical_capacity_wait syntax env).
Proof. reflexivity. Qed.
Lemma canonical_capacity_thread_matches:forall syntax physical env selected_env,
 waiting_matches(wait_occurrence(canonical_capacity_wait syntax selected_env))(arrived_ordinary_thread physical 0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)env FinishThread)=true.
Proof. intros;unfold waiting_matches,arrived_ordinary_thread,canonical_capacity_wait;cbn -[occurrence_eqb];assert(Same:occurrence_eqb {|occurrence_site:=barrier_site(protocol_barrier syntax);occurrence_loops:=[];occurrence_generation:=0|} {|occurrence_site:=barrier_site(protocol_barrier syntax);occurrence_loops:=[];occurrence_generation:=0|}=true)by(apply occurrence_eqb_spec;reflexivity);rewrite Same;reflexivity. Qed.
Theorem actual_full_canonical_capacity_releases:forall syntax state results,
 collective_valid state->map capacity_result_index results=seq 0(length(collective_threads state))->
 (forall result,In result results->nth_error(collective_threads state)(capacity_result_index result)=Some(arrived_ordinary_thread
 (thread_context(collective_thread(capacity_result_original result)))0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)(capacity_result_publication result)FinishThread))->
 forall selected,In selected results->
 let thread:=arrived_ordinary_thread(thread_context(collective_thread(capacity_result_original selected)))0 ReturnExit[](protocol_barrier syntax)(protocol_post syntax)(capacity_result_publication selected)FinishThread in
 let publication:=release_publication thread(canonical_capacity_wait syntax(capacity_result_publication selected))(collective_threads state)in
 traced_action(ReleaseBlock(capacity_result_index selected))state=Returned(released_state state(block_of_thread thread)publication,[PublicationEvent publication]).
Proof.
 intros syntax state results Valid Indices Waiting selected Member thread publication.
 pose proof(Waiting selected Member)as Selected;change(nth_error(collective_threads state)(capacity_result_index selected)=Some thread)in Selected.
 assert(Wait:collective_wait thread=Some(canonical_capacity_wait syntax(capacity_result_publication selected)))by reflexivity.
 assert(Matches:forallb(waiting_matches(wait_occurrence(canonical_capacity_wait syntax(capacity_result_publication selected))))(block_participants(block_of_thread thread)(collective_threads state))=true).
 { apply forallb_forall;intros actual Participant;apply filter_In in Participant as[Participant SameBlock].
   apply In_nth_error in Participant as[index At].
   assert(Index:In index(map capacity_result_index results)).
   { rewrite Indices;apply in_seq;split;[lia|]. apply nth_error_Some;rewrite At;discriminate. }
   apply in_map_iff in Index as[result[Identity ResultMember]].
   pose proof(Waiting result ResultMember)as Present;rewrite Identity,At in Present;injection Present as Equal;subst actual.
   apply canonical_capacity_thread_matches. }
 destruct Valid as[Interleaved[Full Capabilities]].
 assert(Complete:block_completeb(settings_shape(collective_settings state))(block_of_thread thread)(collective_owners(collective_threads state))=true).
 { unfold full_blocksb in Full;rewrite forallb_forall in Full;apply Full;apply nodup_In.
   unfold collective_owners,pool_owners;rewrite map_map,map_map;apply in_map_iff;exists thread;split;[reflexivity|eapply nth_error_In;exact Selected]. }
 assert(Release:release_block(capacity_result_index selected)state=Returned(released_state state(block_of_thread thread)publication)).
 { unfold release_block;rewrite Selected,Wait,Capabilities,Complete,Matches;reflexivity. }
 eapply traced_release_construct;exact Release.
Qed.
