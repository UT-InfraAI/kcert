(** * A block release starts the next phase of every thread of the block.
    All participants wait at the same plan occurrence after completing their runs,
    so the completed event sequence is unchanged and the block generation grows. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding OperationalReplay OperationalCommutation ReferenceVisibility Progress.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant PhasePreservation.
Import ListNotations.

Lemma nth_error_map' : forall (A B:Type) (f:A->B) values index,
  nth_error (map f values) index=option_map f (nth_error values index).
Proof. intros;apply nth_error_map. Qed.

Section Release.
Variable settings:interleaving_settings.
Variable capabilities:barrier_capabilities.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).
Local Notation invariant:=(phase_invariant settings capabilities threads memory plan).
Local Notation tagged:=(trace_invariant threads plan).

Definition release_progress progress block := {|
  progress_generation:=fun other=>if N.eqb other block then S (progress_generation progress block) else progress_generation progress other;
  progress_done:=fun index=>match nth_error threads index with
    | Some thread=>if N.eqb (block_of_thread thread) block then 0%nat else progress_done progress index
    | None=>progress_done progress index end |}.

Lemma progress_transfer : forall progress other index initial actual,
  progress_generation other (block_of_thread initial)=progress_generation progress (block_of_thread initial) ->
  progress_done other index=progress_done progress index ->
  thread_progress settings threads memory plan progress index initial actual ->
  thread_progress settings threads memory plan other index initial actual.
Proof.
  intros progress other index initial actual Generation Done Progress;unfold thread_progress in *;cbv beta zeta in *.
  rewrite Generation,Done;exact Progress.
Qed.

Lemma actual_thread_exists : forall progress state index initial,
  invariant progress state -> nth_error threads index=Some initial -> exists actual,nth_error (collective_threads state) index=Some actual.
Proof.
  intros progress state index initial [_ [_ [Length _]]] Found;destruct (nth_error (collective_threads state) index) eqn:Actual;[eauto|].
  apply nth_error_None in Actual;assert (index<length threads)%nat by (apply nth_error_Some;rewrite Found;discriminate);lia.
Qed.
Lemma initial_thread_exists : forall progress state index actual,
  invariant progress state -> nth_error (collective_threads state) index=Some actual -> exists initial,nth_error threads index=Some initial.
Proof.
  intros progress state index actual [_ [_ [Length _]]] Actual;destruct (nth_error threads index) eqn:Found;[eauto|].
  apply nth_error_None in Found;assert (index<length (collective_threads state))%nat by (apply nth_error_Some;rewrite Actual;discriminate);lia.
Qed.

Theorem release_preserves : forall progress state events index next later,
  invariant progress state -> tagged progress events ->
  traced_action (ReleaseBlock index) state=Returned (next,later) ->
  exists progress',invariant progress' next /\ tagged progress' (events++later).
Proof.
  intros progress state events index next later Invariant Tagged Action.
  unfold traced_action in Action;cbn [collective_action] in Action.
  destruct (release_block index state) as [released|reason| |reason|reason] eqn:Release;cbn [bind_execution] in Action;try discriminate.
  unfold release_block in Release.
  destruct (nth_error (collective_threads state) index) as [leader|] eqn:Leader;[|discriminate].
  destruct (collective_wait leader) as [wait|] eqn:Leader_wait;[|discriminate].
  destruct (barrier_capabilities_check _ && block_completeb _ _ _);[|discriminate].
  destruct (forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread leader) (collective_threads state))) eqn:Ready;
    [|discriminate].
  injection Release as <-;cbn [action_events with_collective collective_publications] in Action;injection Action as <- <-.
  set (block:=block_of_thread leader) in *.
  destruct Invariant as [Settings [Capabilities [Length [Bounded [Threads Memory]]]]].
  set (current:=progress_generation progress block).
  (* Every actual thread of the released block waits after completing its run. *)
  assert (Waiting:forall other initial actual,nth_error threads other=Some initial -> nth_error (collective_threads state) other=Some actual ->
    block_of_thread initial=block ->
    progress_done progress other=length (plan_steps plan other current) /\ (current<plan_phases plan block)%nat /\
    collective_wait actual=Some {|wait_occurrence:={|occurrence_site:=plan_site plan block current;
      occurrence_loops:=plan_loops plan block current;occurrence_generation:=N.of_nat current|};
      wait_resume:=plan_start plan other (S current)|} /\
    collective_generation actual=N.of_nat current /\ thread_context (collective_thread actual)=thread_context (collective_thread initial)).
  { intros other initial actual Found Actual Same.
    destruct (Threads other initial actual Found Actual) as [Context [Generation [_ [_ Status]]]].
    rewrite Same in Generation,Status;fold current in Generation,Status.
    assert (Participant:In actual (block_participants block (collective_threads state))).
    { unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Actual|].
      unfold block_of_thread at 1;rewrite Context;fold (block_of_thread initial);rewrite Same;apply N.eqb_refl. }
    pose proof (proj1 (forallb_forall _ _) Ready actual Participant) as Matches.
    destruct Status as [Running|[Done [Less Wait]]].
    - unfold waiting_matches in Matches;rewrite Running in Matches;discriminate.
    - repeat split;assumption. }
  assert (Leader_initial:exists initial,nth_error threads index=Some initial).
  { eapply initial_thread_exists;[exact (conj Settings (conj Capabilities (conj Length (conj Bounded (conj Threads Memory)))))|exact Leader]. }
  destruct Leader_initial as [leader_initial Leader_found].
  assert (Leader_block:block_of_thread leader_initial=block).
  { destruct (Threads index leader_initial leader Leader_found Leader) as [Context _].
    unfold block,block_of_thread;rewrite Context;reflexivity. }
  destruct (Waiting index leader_initial leader Leader_found Leader Leader_block) as [_ [Less _]].
  assert (Bounded':progress_bounded threads plan (release_progress progress block)).
  { intros other initial Found;cbn [release_progress progress_generation].
    destruct (N.eqb_spec (block_of_thread initial) block) as [Same|Different];[rewrite Same;fold current;lia|exact (Bounded other initial Found)]. }
  assert (Sequence:progress_sequence threads plan (release_progress progress block)=progress_sequence threads plan progress).
  { unfold progress_sequence;apply flat_map_ext;intros phase.
    unfold progress_phase;apply pool_events_ext;intros other initial Found;cbn [Nat.add].
    unfold progress_slice;cbn [release_progress progress_generation progress_done];rewrite Found.
    destruct (N.eqb_spec (block_of_thread initial) block) as [Same|Different];[|reflexivity].
    rewrite Same;fold current.
    destruct (actual_thread_exists progress state other initial
      (conj Settings (conj Capabilities (conj Length (conj Bounded (conj Threads Memory))))) Found) as [actual Actual].
    destruct (Waiting other initial actual Found Actual Same) as [Done _].
    destruct (Nat.ltb_spec phase (S current));destruct (Nat.ltb_spec phase current);
      destruct (Nat.eqb_spec phase (S current));destruct (Nat.eqb_spec phase current);try lia;try reflexivity.
    all: first [subst phase;rewrite Done,firstn_all;reflexivity|cbn [firstn run_events flat_map];reflexivity]. }
  exists (release_progress progress block);split.
  - split;[exact Settings|];split;[exact Capabilities|];split;[cbn;rewrite length_map;exact Length|].
    split;[exact Bounded'|];split;[|cbn [with_collective collective_memory];rewrite Sequence;exact Memory].
    intros other initial actual Found Actual;cbn [with_collective collective_threads] in Actual.
    rewrite nth_error_map' in Actual;destruct (nth_error (collective_threads state) other) as [before|] eqn:Before;[|discriminate].
    injection Actual as <-.
    destruct (Threads other initial before Found Before) as [Context Rest].
    destruct (N.eqb_spec (block_of_thread initial) block) as [Same|Different].
    + destruct (Waiting other initial before Found Before Same) as [_ [Phase_less [Wait [Generation _]]]].
      unfold release_thread;unfold block_of_thread at 1;rewrite Context;fold (block_of_thread initial);rewrite Same,N.eqb_refl,Wait.
      unfold thread_progress;cbn [release_progress progress_generation progress_done collective_thread thread_context thread_state
        collective_generation collective_wait wait_resume];rewrite Same,N.eqb_refl,Found,Same,N.eqb_refl;fold current.
      split;[first [exact Context|reflexivity]|];split;[rewrite Generation,Nat2N.inj_succ;reflexivity|];split;[lia|];split;[|left;reflexivity].
      exists (frozen threads memory plan block (S current));constructor.
    + assert (Unchanged:release_thread block before=before).
      { apply release_thread_other_block;unfold block_of_thread;rewrite Context;exact Different. }
      rewrite Unchanged;apply (progress_transfer progress).
      * cbn [release_progress progress_generation];apply N.eqb_neq in Different;rewrite Different;reflexivity.
      * cbn [release_progress progress_done];rewrite Found;apply N.eqb_neq in Different;rewrite Different;reflexivity.
      * exact (Threads other initial before Found Before).
  - destruct Tagged as [Tags [Publications Counts]];split;[|split].
    + intros position event Event;destruct (Nat.lt_ge_cases position (length events)) as [Old|New].
      * rewrite nth_error_app1 in Event by exact Old.
        destruct (Tags position event Event) as [tag_index [tag_initial [tag_phase [tag_step Tag]]]].
        exists tag_index,tag_initial,tag_phase,tag_step;rewrite firstn_app;
          replace (position-length events)%nat with 0%nat by lia;rewrite app_nil_r;exact Tag.
      * rewrite nth_error_app2 in Event by exact New;destruct (position-length events)%nat as [|[|n]];discriminate.
    + intros position publication Event;destruct (Nat.lt_ge_cases position (length events)) as [Old|New].
      * rewrite nth_error_app1 in Event by exact Old;exact (Publications position publication Event).
      * rewrite nth_error_app2 in Event by exact New;destruct (position-length events)%nat as [|[|n]];try discriminate.
        injection Event as <-;intros initial Member Same;cbn [publication_participants publication_block] in Same |- *.
        destruct (In_nth_error _ _ Member) as [other Found].
        destruct (actual_thread_exists progress state other initial
          (conj Settings (conj Capabilities (conj Length (conj Bounded (conj Threads Memory))))) Found) as [actual Actual].
        destruct (Threads other initial actual Found Actual) as [Context _].
        unfold collective_owners,pool_owners;rewrite map_map;apply in_map_iff;exists actual;split;[rewrite Context;reflexivity|].
        unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Actual|].
        unfold block_of_thread at 1;rewrite Context;fold (block_of_thread initial);rewrite Same;apply N.eqb_refl.
    + intros other initial Found;rewrite publication_count_app,(Counts other initial Found);cbn [release_progress progress_generation].
      unfold publication_count;cbn [filter block_publication publication_block].
      destruct (N.eqb_spec (block_of_thread initial) block) as [Same|Different];
        [rewrite Same,N.eqb_refl;cbn;fold current;lia|].
      destruct (N.eqb_spec block (block_of_thread initial));[congruence|cbn;lia].
Qed.
End Release.
