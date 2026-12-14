(** Source generations separate a released block's access from pending prefixes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding AccessEvents LaunchContext ThreadStep Interleaving Barrier Trace Progress
 OperationalCommutation Ordering PhaseAdmission.
From Kcert.Analyses Require Import collective.BlockPhaseExecution collective.CollectivePostReplay scheduling.PendingOwnerQueue.
From Kcert.Test.ir Require Import ReadonlyFusionRegression InferredReadWriteFramesRegression InferredPrefixCursorRegression
 PendingReleaseFrameRegression PrefixTrailQueueRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import collective.CollectiveGenerationFrame fusion.FusedPendingSourceHistory.
Import ListNotations.
Module F:=ReadonlyFusionRegression.
Module I:=InferredReadWriteFramesRegression.
Module C:=InferredPrefixCursorRegression.
Module R:=PendingReleaseFrameRegression.
Module Q:=PrefixTrailQueueRegression.
Module P:=CoarsenedPhaseProgramRegression.
Definition later_body:=RegionDo(LoadInstruction 80 0[2]%nat)(RegionEnd ReturnExit[]).
Definition ready_later:=phase_arrived P.planned_barrier later_body(R.release_context 1)C.cursor_origin 0.
Definition pending_source:=phase_barrier P.planned_barrier R.release_following(R.release_context 0)C.cursor_origin 0.
Definition before_release:barrier_state:={|collective_settings:=R.release_settings;
 collective_capabilities:=collective_capabilities R.release_source;collective_threads:=[ready_later;pending_source];
 collective_memory:=Q.single_publication_after;collective_publications:=[]|}.
Definition release_run:=traced_action(ReleaseBlock 0)before_release.
Definition after_release:=match release_run with Returned(state,_)=>state|_=>before_release end.
Definition release_events:=match release_run with Returned(_,events)=>events|_=>[]end.
Definition released_reader:=release_thread 1 ready_later.
Definition later_event:=access_event{|context_block:=1;context_thread:=0|}ReadAccess 0
 (F.fusion_allocation GlobalDomain 7)0 Store32(Bits(Integer W32)7)[7;0;0;0].
Lemma actual_release:release_run=Returned(after_release,release_events).
Proof.
 assert(Complete:match release_run with Returned _=>true|_=>false end=true)by(vm_compute;reflexivity).
 unfold after_release,release_events;destruct release_run as[[state events]|reason| |reason|reason];try discriminate;reflexivity.
Qed.
Lemma source_cut_generations:block_generations_uniform(collective_threads before_release).
Proof. eapply one_generation_pool_uniform with(generation:=0%N);repeat constructor. Qed.
Lemma source_cut_zero_heads:Forall zero_generation_barrier(collective_threads before_release).
Proof. repeat constructor. Qed.
Lemma actual_later_access:
 collective_access R.release_settings released_reader Q.single_publication_after=Returned(Some later_event).
Proof. vm_compute;reflexivity. Qed.
Example release_advances_one_block_and_keeps_the_other_at_the_source_cut:
 collective_generation released_reader=1%N/\collective_generation pending_source=0%N/\
 collective_threads after_release=[released_reader;pending_source].
Proof. repeat split;vm_compute;reflexivity. Qed.
Example actual_reachable_release_keeps_uniform_generations:
 block_generations_uniform(collective_threads after_release).
Proof.
 eapply reachable_generation_uniform;[exact source_cut_generations|eapply ReachAction;[constructor|exact actual_release]].
Qed.
Example actual_reachable_release_keeps_zero_generation_participants_at_the_barrier:
 Forall zero_generation_barrier(collective_threads after_release).
Proof.
 eapply reachable_zero_generation_barrier;[exact source_cut_zero_heads|eapply ReachAction;[constructor|exact actual_release]].
Qed.
Example actual_later_read_is_in_a_different_block_from_the_unfinished_source_prefix:
 block_of_thread pending_source<>block_of_thread released_reader.
Proof.
 eapply later_access_differs_from_initial_generation with(threads:=collective_threads after_release)
 (settings:=R.release_settings)(memory:=Q.single_publication_after)(event:=later_event).
 - exact actual_reachable_release_keeps_uniform_generations.
 - exact actual_reachable_release_keeps_zero_generation_participants_at_the_barrier.
 - rewrite(proj2(proj2 release_advances_one_block_and_keeps_the_other_at_the_source_cut));left;reflexivity.
 - rewrite(proj2(proj2 release_advances_one_block_and_keeps_the_other_at_the_source_cut));right;left;reflexivity.
 - reflexivity.
 - exact actual_later_access.
Qed.
Lemma actual_pending_origin:pending_source_generation_origin(collective_threads after_release)[Q.single_publication_event].
Proof.
 constructor;[|constructor];exists pending_source;split.
 - rewrite(proj2(proj2 release_advances_one_block_and_keeps_the_other_at_the_source_cut));right;left;reflexivity.
 - split;reflexivity.
Qed.
Example actual_pending_event_owner_differs_from_the_later_access_block:
 context_block(event_owner Q.single_publication_event)<>context_block(event_owner later_event).
Proof.
 eapply pending_source_generations_separate_later_access with(threads:=collective_threads after_release)
 (settings:=R.release_settings)(pending:=[Q.single_publication_event])(thread:=released_reader)(memory:=Q.single_publication_after).
 - exact actual_reachable_release_keeps_uniform_generations.
 - exact actual_reachable_release_keeps_zero_generation_participants_at_the_barrier.
 - exact actual_pending_origin.
 - rewrite(proj2(proj2 release_advances_one_block_and_keeps_the_other_at_the_source_cut));left;reflexivity.
 - exact actual_later_access.
 - left;reflexivity.
Qed.
Example removing_a_pending_event_keeps_its_source_origin:
 pending_source_generation_origin(collective_threads after_release)[].
Proof. eapply pending_source_generation_included;[exact actual_pending_origin|intros event[]]. Qed.
Example the_zero_generation_source_barrier_has_no_memory_event:
 collective_access R.release_settings pending_source Q.single_publication_after=Returned None.
Proof. reflexivity. Qed.
Definition wrong_generation_reader:=nonwaiting_thread(R.release_context 1)0
 (ThreadRunning ReturnExit[]later_body C.cursor_origin FinishThread).
Example a_post_phase_load_cannot_be_labelled_as_an_initial_cut:
 ~zero_generation_barrier wrong_generation_reader.
Proof. intro Head;specialize(Head eq_refl);discriminate. Qed.
Definition same_block_later:=nonwaiting_thread(R.release_context 0)1
 (ThreadRunning ReturnExit[]later_body C.cursor_origin FinishThread).
Example different_generations_in_one_block_fail_the_uniformity_invariant:
 ~block_generations_uniform[pending_source;same_block_later].
Proof.
 intro Uniform;pose proof(Uniform pending_source same_block_later(or_introl eq_refl)(or_intror(or_introl eq_refl))eq_refl)as Equal;discriminate.
Qed.
Definition source_prefix_thread:=nonwaiting_thread(R.release_context 0)0
 (ThreadRunning ReturnExit[](RegionDo(StoreInstruction 1 70[2]%nat)
 (RegionDo(BarrierInstruction P.planned_barrier[])R.release_following))C.cursor_origin FinishThread).
Definition before_prefix:=with_collective before_release[ready_later;source_prefix_thread]I.io_owned_memory[].
Lemma actual_source_prefix_history:
 run_trace[AdvanceThread 1]before_prefix=Returned(before_release,[MemoryEvent Q.single_publication_event]).
Proof. vm_compute;reflexivity. Qed.
Example source_history_and_admission_supply_the_pending_conflict_proof:
 forall(certificate:phase_source_certificate before_prefix),~byte_conflict Q.single_publication_event later_event.
Proof.
 intro certificate.
 assert(Enabled:exists next final,step_collective_thread(collective_settings after_release)(collective_capabilities after_release)
  released_reader(collective_memory after_release)=Returned(next,final)).
 { vm_compute;eexists;eexists;reflexivity. }
 destruct Enabled as[next[final Step]].
 eapply admitted_ready_step_pending_independent with(initial:=before_prefix)(state:=before_prefix)
 (prefix:=[AdvanceThread 1])(cut:=before_release)(first_events:=[MemoryEvent Q.single_publication_event])
 (suffix:=[ReleaseBlock 0])(current:=after_release)(later:=release_events)(pending:=[Q.single_publication_event])
 (index:=0%nat)(thread:=released_reader)(next:=next)(after:=final)(observation:=Some later_event).
 - exact certificate.
 - constructor.
 - exact actual_source_prefix_history.
 - change(bind_execution release_run(fun '(next,first)=>bind_execution(run_trace[]next)(fun '(last,later)=>Returned(last,first++later)))=
   Returned(after_release,release_events)).
   rewrite actual_release;cbn[run_trace bind_execution];rewrite app_nil_r;reflexivity.
 - intros event Member;exact Member.
 - exact actual_reachable_release_keeps_uniform_generations.
 - exact actual_reachable_release_keeps_zero_generation_participants_at_the_barrier.
 - exact actual_pending_origin.
 - rewrite(proj2(proj2 release_advances_one_block_and_keeps_the_other_at_the_source_cut));reflexivity.
 - exact Step.
 - vm_compute;reflexivity.
 - left;reflexivity.
 - reflexivity.
Qed.
