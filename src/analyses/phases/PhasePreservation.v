(** * Actual collective actions preserve the phase invariant and its trace tags.
    A thread step advances its canonical run, an arrival waits at the plan's
    barrier occurrence, and a release starts the block's next phase. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding OperationalReplay OperationalCommutation ReferenceVisibility Progress.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant.
Import ListNotations.

Lemma replace_collective_length' : forall threads index thread,
  length (replace_collective index thread threads)=length threads.
Proof. induction threads as [|head threads IH];intros [|index] thread;cbn;auto. Qed.
Lemma replace_collective_selected : forall threads index old thread,
  nth_error threads index=Some old -> nth_error (replace_collective index thread threads) index=Some thread.
Proof.
  induction threads as [|head threads IH];intros [|index] old thread Found;cbn in *;try discriminate;[reflexivity|].
  eapply IH;exact Found.
Qed.

Lemma apply_writes_equiv : forall events first second,
  byte_memory_equiv first second -> byte_memory_equiv (apply_writes first events) (apply_writes second events).
Proof.
  induction events as [|event events IH];intros first second Equal;[exact Equal|].
  cbn [apply_writes fold_left];apply IH;unfold write_event;destruct (event_mode event);[exact Equal|].
  apply apply_event_write_equiv;exact Equal.
Qed.

Lemma waiting_step_blocked : forall settings capabilities thread memory result wait,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt ->
  collective_wait thread=Some wait -> step_collective_thread settings capabilities thread memory=Returned result -> False.
Proof.
  intros settings capabilities thread memory result wait Bound Waiting Step.
  unfold step_collective_thread in Step;rewrite Bound in Step;cbn [bind_execution] in Step;rewrite Waiting in Step;discriminate.
Qed.
Lemma finished_step_impossible : forall settings capabilities thread memory result,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt ->
  thread_state (collective_thread thread)=ThreadFinished -> step_collective_thread settings capabilities thread memory=Returned result -> False.
Proof.
  intros settings capabilities thread memory result Bound Finished Step.
  unfold step_collective_thread in Step;rewrite Bound in Step;cbn [bind_execution] in Step.
  destruct (collective_wait thread);[discriminate|];rewrite Finished in Step.
  destruct (step_thread _ _ _ _ _) as [[next next_memory]|reason| |reason|reason] eqn:Inner;cbn [bind_execution] in Step;try discriminate.
  exact (step_thread_not_finished _ _ _ _ _ Inner).
Qed.

Section Preservation.
Variable settings:interleaving_settings.
Variable capabilities:barrier_capabilities.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Hypothesis capable:barrier_capabilities_check capabilities=true.
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).
Local Notation invariant:=(phase_invariant settings capabilities threads memory plan).
Local Notation tagged:=(trace_invariant threads plan).
Local Notation progressed:=(thread_progress settings threads memory plan).

Lemma progress_same_thread : forall progress other index initial actual,
  progress_generation other=progress_generation progress -> progress_done other index=progress_done progress index ->
  progressed progress index initial actual -> progressed other index initial actual.
Proof. intros progress other index initial actual Generation Done Progress;unfold thread_progress in *;rewrite Generation,Done;exact Progress. Qed.

Lemma thread_at_stop : forall progress index initial actual,
  progress_bounded threads plan progress -> nth_error threads index=Some initial -> progressed progress index initial actual ->
  progress_done progress index=length (plan_steps plan index (progress_generation progress (block_of_thread initial))) ->
  thread_state (collective_thread actual)=plan_stop plan index (progress_generation progress (block_of_thread initial)).
Proof.
  intros progress index initial actual Bounded Found Progress Done.
  destruct (thread_remaining settings threads memory plan valid progress index initial actual Bounded Found Progress)
    as [control_memory [final [_ Rest]]].
  rewrite Done,skipn_all in Rest;symmetry;exact (proj1 (phase_run_nil_inv _ _ _ _ _ _ _ Rest)).
Qed.

(** ** Thread steps *)
Theorem advance_preserves : forall progress state events index next later,
  invariant progress state -> tagged progress events ->
  traced_action (AdvanceThread index) state=Returned (next,later) ->
  exists progress',invariant progress' next /\ tagged progress' (events++later).
Proof.
  intros progress state events index next later Invariant Tagged Action.
  destruct (traced_advance_origin _ _ _ _ Action) as [actual [after [after_memory [observation [Actual [Step [Access [Next Later]]]]]]]];subst next.
  destruct Invariant as [Settings [Capabilities [Length [Bounded [Threads Memory]]]]].
  assert (Initial:exists initial,nth_error threads index=Some initial).
  { destruct (nth_error threads index) eqn:Found;[eauto|].
    apply nth_error_None in Found;assert (index<length (collective_threads state))%nat by (apply nth_error_Some;rewrite Actual;discriminate);lia. }
  destruct Initial as [initial Found].
  pose proof (Threads index initial actual Found Actual) as Progress.
  assert (Bound:check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread actual))=Returned tt).
  { destruct Progress as [Context _];rewrite Context;apply (plan_bound_contexts _ _ _ _ valid);eapply nth_error_In;exact Found. }
  rewrite Settings,Capabilities in Step;unfold collective_access in Access;rewrite Settings in Access.
  set (current:=progress_generation progress (block_of_thread initial)) in *.
  set (finished:=progress_done progress index) in *.
  destruct Progress as [Context [Generation [Within [Prefix Waiting]]]].
  change (progress_generation progress (block_of_thread initial)) with current in Generation,Within,Prefix,Waiting.
  change (progress_done progress index) with finished in Within,Prefix,Waiting.
  destruct Waiting as [Running|[_ [_ Waiting]]];[|exfalso;eapply waiting_step_blocked;[exact Bound|exact Waiting|exact Step]].
  destruct (Nat.lt_ge_cases finished (length (plan_steps plan index current))) as [Less|More].
  - (* An ordinary step of the canonical run. *)
    destruct (nth_error (plan_steps plan index current) finished) as [canonical|] eqn:Nth;
      [|apply nth_error_None in Nth;lia].
    destruct (robust_step settings capabilities threads memory plan valid progress state index initial actual canonical
      (conj Settings (conj Capabilities (conj Length (conj Bounded (conj Threads Memory))))) Found Actual Running Nth)
      as [control [control_memory [canonical_memory [Run [Canonical_step [Canonical_access Effect]]]]]].
    unfold collective_access in Canonical_access.
    rewrite Step in Canonical_step;injection Canonical_step as Same_after Same_memory.
    rewrite Access in Canonical_access;injection Canonical_access as Same_observation;subst after canonical.
    exists (advance_progress progress index);split.
    + split;[exact Settings|];split;[exact Capabilities|];split;[cbn;rewrite replace_collective_length';exact Length|].
      split;[exact Bounded|];split.
      * intros other left thread Left Thread;cbn [with_collective collective_threads] in Thread.
        destruct (Nat.eq_dec other index) as [->|Different].
        -- rewrite Found in Left;injection Left as <-;rewrite (replace_collective_selected _ _ _ _ Actual) in Thread;injection Thread as <-.
           unfold thread_progress;cbn [advance_progress progress_generation progress_done collective_thread thread_context thread_state
             collective_generation collective_wait];fold current;rewrite Nat.eqb_refl.
           split;[exact Context|];split;[exact Generation|];split;[lia|];split;[exists canonical_memory;exact Run|left;reflexivity].
        -- rewrite (replace_collective_frame _ _ _ _ Different) in Thread.
           apply (progress_same_thread progress);[reflexivity|cbn;apply Nat.eqb_neq in Different;rewrite Different;reflexivity|].
           exact (Threads other left thread Left Thread).
      * cbn [with_collective collective_memory];rewrite Same_memory,Effect.
        eapply byte_memory_equiv_trans;[apply apply_writes_equiv;exact Memory|rewrite <-apply_writes_app].
        apply cells_byte_memory_equiv.
        { intros id;rewrite <-(apply_writes_headers _ memory id);apply apply_writes_headers. }
        intros id offset;apply apply_writes_same_cell_writes;symmetry.
        apply (advance_cell_writes threads plan progress index initial observation id offset Bounded Found Nth).
        destruct observation as [event|];[|left;reflexivity].
        cbn [observation_list cell_writes filter];destruct (writes_cell event id offset) eqn:Writes;[right|left;reflexivity].
        unfold writes_cell in Writes;apply Bool.andb_true_iff in Writes as [Mode Covers].
        exact (covering_excludes settings threads memory plan valid index initial current event id offset Found
          (Bounded index initial Found) (run_events_nth _ _ _ Nth) Covers (or_intror I)).
    + subst later;destruct Tagged as [Tags [Publications Counts]];split;[|split].
      * intros position event Event;destruct (Nat.lt_ge_cases position (length events)) as [Old|New].
        -- rewrite nth_error_app1 in Event by exact Old.
           destruct (Tags position event Event) as [tag_index [tag_initial [tag_phase [tag_step Tag]]]].
           exists tag_index,tag_initial,tag_phase,tag_step;rewrite firstn_app;
             replace (position-length events)%nat with 0%nat by lia;rewrite app_nil_r;exact Tag.
        -- rewrite nth_error_app2 in Event by exact New.
           destruct observation as [access|];cbn [observation_events] in Event;[|destruct (position-length events)%nat;discriminate].
           destruct (position-length events)%nat eqn:Offset;[|destruct n;discriminate].
           injection Event as <-;exists index,initial,current,finished;split;[exact Found|];split;[exact Nth|].
           split;[exact (Bounded index initial Found)|].
           replace position with (length events) by lia;rewrite firstn_app,Nat.sub_diag,firstn_all;cbn [firstn];rewrite app_nil_r.
           exact (Counts index initial Found).
      * intros position publication Event;destruct (Nat.lt_ge_cases position (length events)) as [Old|New].
        -- rewrite nth_error_app1 in Event by exact Old;exact (Publications position publication Event).
        -- rewrite nth_error_app2 in Event by exact New;
             destruct observation as [access|];cbn [observation_events] in Event;
             destruct (position-length events)%nat as [|[|n]];discriminate.
      * intros other left Left;rewrite publication_count_app,(Counts other left Left).
        destruct observation;cbn;lia.
  - (* The run is complete: arrive at the plan barrier, or the thread has finished. *)
    assert (Done:finished=length (plan_steps plan index current)) by lia.
    pose proof (thread_at_stop progress index initial actual Bounded Found
      (conj Context (conj Generation (conj Within (conj Prefix (or_introl Running))))) Done) as Stop.
    fold current in Stop.
    destruct (Nat.lt_ge_cases current (phases initial)) as [Barrier|Last].
    + destruct (plan_barrier _ _ _ _ valid index initial current Found Barrier)
        as [expected [types [operation [following [env [continuation [Stopped [Declared [Resume [Site Loops]]]]]]]]]].
      rewrite Stopped in Stop.
      pose proof (step_collective_arrival settings capabilities actual (collective_memory state) expected types operation following env continuation
        Bound Running Stop capable Declared) as Arrival.
      rewrite Step in Arrival;injection Arrival as Same_after Same_memory;subst after after_memory.
      unfold thread_access in Access;rewrite Stop in Access;injection Access as <-;subst later.
      exists progress;split.
      * split;[exact Settings|];split;[exact Capabilities|];split;[cbn;rewrite replace_collective_length';exact Length|].
        split;[exact Bounded|];split.
        -- intros other left thread Left Thread;cbn [with_collective collective_threads] in Thread.
           destruct (Nat.eq_dec other index) as [->|Different].
           ++ rewrite Found in Left;injection Left as <-;rewrite (replace_collective_selected _ _ _ _ Actual) in Thread;injection Thread as <-.
              unfold thread_progress;cbn [collective_thread thread_context thread_state collective_generation collective_wait].
              fold current finished;split;[exact Context|];split;[exact Generation|];split;[exact Within|];split;[exact Prefix|].
              right;split;[exact Done|];split;[exact Barrier|].
              rewrite Site,Loops,Generation,<-Resume;reflexivity.
           ++ rewrite (replace_collective_frame _ _ _ _ Different) in Thread;exact (Threads other left thread Left Thread).
        -- cbn [with_collective collective_memory];exact Memory.
      * rewrite app_nil_r;exact Tagged.
    + assert (Equal:current=phases initial) by (pose proof (Bounded index initial Found);fold current in H;lia).
      rewrite Equal,(plan_finish _ _ _ _ valid index initial Found) in Stop.
      exfalso;eapply finished_step_impossible;[exact Bound|exact Stop|exact Step].
Qed.
End Preservation.
