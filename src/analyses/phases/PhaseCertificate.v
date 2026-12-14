(** * A valid phase plan supplies the complete phase source certificate.
    Every reachable state follows the plan, so runnable threads can step,
    waiting threads see uniform peers and runnable frontiers do not conflict.
    Recorded conflicting events of different threads lie in different phases of
    one block, separated by its release. A finished execution holds the initial
    memory with every planned event applied in phase order. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding OperationalReplay OperationalCommutation ReferenceVisibility Progress CollectiveRank
  OperationalFork OperationalConfluence PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseInvariant PhasePreservation PhaseRelease.
Import ListNotations.

Section Certificate.
Variable initial:barrier_state.
Local Notation settings:=(collective_settings initial).
Local Notation capabilities:=(collective_capabilities initial).
Local Notation threads:=(collective_threads initial).
Local Notation memory:=(collective_memory initial).
Variable plan:phase_plan.
Hypothesis valid:phase_plan_valid settings threads memory plan.
Hypothesis capable:barrier_capabilities_check capabilities=true.
Hypothesis fresh:collective_publications initial=[].
Local Notation phases thread:=(plan_phases plan (block_of_thread thread)).
Local Notation invariant:=(phase_invariant settings capabilities threads memory plan).
Local Notation tagged:=(trace_invariant threads plan).
Local Notation progressed:=(thread_progress settings threads memory plan).
Local Notation iw:=(launch_index_width (settings_limits settings)).
Local Notation cfg:=(settings_memory settings).

Definition initial_progress:={|progress_generation:=fun _=>0%nat;progress_done:=fun _=>0%nat|}.

Theorem initial_invariant : invariant initial_progress initial /\ tagged initial_progress [].
Proof.
  split.
  - split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[intros index thread Found;cbn;lia|];split.
    + intros index thread actual Found Actual;rewrite Found in Actual;injection Actual as <-.
      destruct (plan_initial _ _ _ _ valid index thread Found) as [Start [Wait Generation]].
      unfold thread_progress;cbn [initial_progress progress_generation progress_done firstn].
      split;[reflexivity|];split;[exact Generation|];split;[lia|];split;[|left;exact Wait].
      exists memory;rewrite Start;constructor.
    + assert (Empty:progress_sequence threads plan initial_progress=[]).
      { unfold progress_sequence.
        induction (seq 0 (plan_bound threads plan)) as [|phase phases' IH];[reflexivity|].
        cbn [flat_map];rewrite IH,app_nil_r;unfold progress_phase;apply pool_events_nil.
        intros index thread Found;unfold progress_slice;cbn [initial_progress progress_generation progress_done].
        destruct (Nat.ltb_spec phase 0);[lia|];destruct (Nat.eqb phase 0);reflexivity. }
      rewrite Empty;apply byte_memory_equiv_refl.
  - split;[intros position event Event;destruct position;discriminate|];split;[intros position publication Event;destruct position;discriminate|].
    intros index thread Found;reflexivity.
Qed.

Theorem action_preserves : forall progress state events action next later,
  invariant progress state -> tagged progress events -> traced_action action state=Returned (next,later) ->
  exists progress',invariant progress' next /\ tagged progress' (events++later).
Proof.
  intros progress state events [index|index] next later Invariant Tagged Action.
  - exact (advance_preserves settings capabilities threads memory plan valid capable progress state events index next later Invariant Tagged Action).
  - exact (release_preserves settings capabilities threads memory plan progress state events index next later Invariant Tagged Action).
Qed.
Theorem run_preserves : forall schedule progress state events next later,
  invariant progress state -> tagged progress events -> run_trace schedule state=Returned (next,later) ->
  exists progress',invariant progress' next /\ tagged progress' (events++later).
Proof.
  induction schedule as [|action schedule IH];intros progress state events next later Invariant Tagged Run;cbn [run_trace] in Run.
  - injection Run as <- <-;exists progress;rewrite app_nil_r;auto.
  - destruct (traced_action action state) as [[middle first]|reason| |reason|reason] eqn:Action;cbn [bind_execution] in Run;try discriminate.
    destruct (run_trace schedule middle) as [[final rest]|reason| |reason|reason] eqn:Rest;cbn [bind_execution] in Run;try discriminate.
    injection Run as <- <-.
    destruct (action_preserves _ _ _ _ _ _ Invariant Tagged Action) as [progress' [Invariant' Tagged']].
    destruct (IH _ _ _ _ _ Invariant' Tagged' Rest) as [progress'' [Final Tagged'']].
    exists progress'';rewrite app_assoc;auto.
Qed.
Theorem reachable_invariant : forall state,reachable_collective initial state -> exists progress,invariant progress state.
Proof.
  intros state Reachable;destruct (reachable_collective_has_trace _ _ Reachable) as [schedule [events Run]].
  destruct initial_invariant as [Invariant Tagged].
  destruct (run_preserves _ _ _ _ _ _ Invariant Tagged Run) as [progress [Final _]];eauto.
Qed.

(** ** Local consequences of the invariant *)
Lemma thread_lookup : forall progress state index actual,
  invariant progress state -> nth_error (collective_threads state) index=Some actual ->
  exists thread,nth_error threads index=Some thread /\ progressed progress index thread actual.
Proof.
  intros progress state index actual Invariant Actual.
  destruct (initial_thread_exists settings capabilities threads memory plan progress state index actual Invariant Actual) as [thread Found].
  exists thread;split;[exact Found|exact ((proj1 (proj2 (proj2 (proj2 (proj2 Invariant))))) index thread actual Found Actual)].
Qed.

Lemma progressed_not_finished : forall progress index thread actual,
  progress_bounded threads plan progress -> nth_error threads index=Some thread -> progressed progress index thread actual ->
  (progress_generation progress (block_of_thread thread)<phases thread \/
   progress_done progress index<length (plan_steps plan index (progress_generation progress (block_of_thread thread))))%nat ->
  thread_state (collective_thread actual)<>ThreadFinished.
Proof.
  intros progress index thread actual Bounded Found Progress Cases Finished.
  destruct (thread_remaining settings threads memory plan valid progress index thread actual Bounded Found Progress)
    as [control_memory [final [_ Rest]]].
  destruct (Nat.lt_ge_cases (progress_done progress index)
    (length (plan_steps plan index (progress_generation progress (block_of_thread thread))))) as [Less|More].
  - destruct (nth_error (plan_steps plan index (progress_generation progress (block_of_thread thread))) (progress_done progress index))
      as [observation|] eqn:Nth;[|apply nth_error_None in Nth;lia].
    rewrite (skipn_nth_error_cons _ _ _ _ Nth) in Rest.
    destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Rest) as [next [next_memory [Step _]]].
    rewrite Finished in Step;exact (step_thread_not_finished _ _ _ _ _ Step).
  - destruct Cases as [Barrier|Less];[|lia].
    rewrite (skipn_all2 _ More) in Rest;destruct (phase_run_nil_inv _ _ _ _ _ _ _ Rest) as [Stop _].
    destruct (plan_barrier _ _ _ _ valid index thread _ Found Barrier) as [e [t [o [f [v [k [Stopped _]]]]]]].
    rewrite <-Stop,Stopped in Finished;discriminate.
Qed.

Theorem plan_local_safety : forall state,reachable_collective initial state -> collective_local_safety state.
Proof.
  intros state Reachable index actual Actual Running Unfinished.
  destruct (reachable_invariant state Reachable) as [progress Invariant].
  destruct (thread_lookup progress state index actual Invariant Actual) as [thread [Found Progress]].
  pose proof Invariant as [Settings [Capabilities [_ [Bounded _]]]].
  destruct (Nat.lt_ge_cases (progress_done progress index)
    (length (plan_steps plan index (progress_generation progress (block_of_thread thread))))) as [Less|More].
  - destruct (nth_error (plan_steps plan index (progress_generation progress (block_of_thread thread))) (progress_done progress index))
      as [observation|] eqn:Nth;[|apply nth_error_None in Nth;lia].
    destruct (robust_step settings capabilities threads memory plan valid progress state index thread actual observation
      Invariant Found Actual Running Nth) as [next [next_memory [_ [_ [Step _]]]]].
    rewrite Settings,Capabilities;eauto.
  - destruct Progress as [Context [Generation [Within [Prefix Waiting]]]].
    assert (Done:progress_done progress index=length (plan_steps plan index (progress_generation progress (block_of_thread thread)))) by lia.
    pose proof (thread_at_stop settings threads memory plan valid progress index thread actual Bounded Found
      (conj Context (conj Generation (conj Within (conj Prefix Waiting)))) Done) as Stop.
    destruct (Nat.lt_ge_cases (progress_generation progress (block_of_thread thread)) (phases thread)) as [Barrier|Last].
    + destruct (plan_barrier _ _ _ _ valid index thread _ Found Barrier)
        as [expected [types [operation [following [env [continuation [Stopped [Declared _]]]]]]]].
      rewrite Stopped in Stop.
      assert (Bound:check_bound_launch_context (settings_limits settings) (settings_shape settings)
        (thread_context (collective_thread actual))=Returned tt).
      { rewrite Context;apply (plan_bound_contexts _ _ _ _ valid);eapply nth_error_In;exact Found. }
      rewrite Settings,Capabilities;eexists _,_;exact (step_collective_arrival _ _ _ _ _ _ _ _ _ _ Bound Running Stop capable Declared).
    + assert (Equal:progress_generation progress (block_of_thread thread)=phases thread) by (pose proof (Bounded index thread Found);lia).
      rewrite Equal,(plan_finish _ _ _ _ valid index thread Found) in Stop;contradiction.
Qed.

Lemma block_of_progressed : forall progress index thread actual,
  progressed progress index thread actual -> block_of_thread actual=block_of_thread thread.
Proof. intros progress index thread actual [Context _];unfold block_of_thread;rewrite Context;reflexivity. Qed.

Theorem plan_uniform : forall state,reachable_collective initial state -> collective_uniform state.
Proof.
  intros state Reachable actual wait Member Waiting peer Peer.
  destruct (reachable_invariant state Reachable) as [progress Invariant].
  pose proof Invariant as [_ [_ [_ [Bounded _]]]].
  destruct (In_nth_error _ _ Member) as [index Actual].
  destruct (thread_lookup progress state index actual Invariant Actual) as [thread [Found Progress]].
  apply filter_In in Peer as [Peer_member Same_block];apply N.eqb_eq in Same_block.
  destruct (In_nth_error _ _ Peer_member) as [peer_index Peer_actual].
  destruct (thread_lookup progress state peer_index peer Invariant Peer_actual) as [peer_thread [Peer_found Peer_progress]].
  rewrite (block_of_progressed _ _ _ _ Peer_progress),(block_of_progressed _ _ _ _ Progress) in Same_block.
  pose proof Progress as [_ [_ [_ [_ [Running|[_ [Less Wait]]]]]]];[rewrite Running in Waiting;discriminate|].
  rewrite Wait in Waiting;injection Waiting as <-.
  pose proof Peer_progress as [_ [Peer_generation [_ [_ Peer_status]]]].
  rewrite Same_block in Peer_generation,Peer_status.
  destruct Peer_status as [Peer_running|[_ [_ Peer_wait]]].
  - right;split;[exact Peer_running|].
    apply (progressed_not_finished progress peer_index peer_thread peer Bounded Peer_found Peer_progress).
    left;rewrite Same_block;exact Less.
  - left;unfold waiting_matches;rewrite Peer_wait;cbn [wait_occurrence occurrence_generation].
    rewrite (proj2 (occurrence_eqb_spec _ _) eq_refl),Peer_generation,N.eqb_refl;reflexivity.
Qed.

Lemma advance_event : forall progress state index next events event,
  invariant progress state -> traced_action (AdvanceThread index) state=Returned (next,events) ->
  In (MemoryEvent event) events -> exists thread,nth_error threads index=Some thread /\
    In event (run_events (plan_steps plan index (progress_generation progress (block_of_thread thread)))).
Proof.
  intros progress state index next events event Invariant Action Member.
  destruct (traced_advance_origin _ _ _ _ Action) as [actual [after [after_memory [observation [Actual [Step [Access [_ Later]]]]]]]].
  subst events;destruct observation as [access|];cbn [observation_events] in Member;[|contradiction].
  destruct Member as [Same|[]];injection Same as ->.
  destruct (thread_lookup progress state index actual Invariant Actual) as [thread [Found Progress]].
  pose proof Invariant as [Settings [Capabilities [_ [Bounded _]]]].
  exists thread;split;[exact Found|].
  pose proof Progress as [Context [Generation [Within [Prefix Waiting]]]].
  assert (Bound:check_bound_launch_context (settings_limits settings) (settings_shape settings)
    (thread_context (collective_thread actual))=Returned tt).
  { rewrite Context;apply (plan_bound_contexts _ _ _ _ valid);eapply nth_error_In;exact Found. }
  rewrite Settings,Capabilities in Step;unfold collective_access in Access;rewrite Settings in Access.
  destruct Waiting as [Running|[_ [_ Wait]]];[|exfalso;eapply waiting_step_blocked;[exact Bound|exact Wait|exact Step]].
  destruct (Nat.lt_ge_cases (progress_done progress index)
    (length (plan_steps plan index (progress_generation progress (block_of_thread thread))))) as [Less|More].
  - destruct (nth_error (plan_steps plan index (progress_generation progress (block_of_thread thread))) (progress_done progress index))
      as [canonical|] eqn:Nth;[|apply nth_error_None in Nth;lia].
    destruct (robust_step settings capabilities threads memory plan valid progress state index thread actual canonical
      Invariant Found Actual Running Nth) as [n [nm [cm [_ [_ [Canonical _]]]]]].
    unfold collective_access in Canonical;rewrite Access in Canonical;injection Canonical as Same_canonical;subst canonical.
    eapply run_events_nth;exact Nth.
  - assert (Done:progress_done progress index=length (plan_steps plan index (progress_generation progress (block_of_thread thread)))) by lia.
    pose proof (thread_at_stop settings threads memory plan valid progress index thread actual Bounded Found
      (conj Context (conj Generation (conj Within (conj Prefix (or_introl Running))))) Done) as Stop.
    destruct (Nat.lt_ge_cases (progress_generation progress (block_of_thread thread)) (phases thread)) as [Barrier|Last].
    + destruct (plan_barrier _ _ _ _ valid index thread _ Found Barrier) as [e [t [o [f [v [k [Stopped _]]]]]]].
      rewrite Stopped in Stop;unfold thread_access in Access;rewrite Stop in Access;discriminate.
    + assert (Equal:progress_generation progress (block_of_thread thread)=phases thread) by (pose proof (Bounded index thread Found);lia).
      rewrite Equal,(plan_finish _ _ _ _ valid index thread Found) in Stop.
      exfalso;eapply finished_step_impossible;[exact Bound|exact Stop|exact Step].
Qed.

Theorem plan_frontier : forall state,reachable_collective initial state -> frontier_nonconflicting state.
Proof.
  intros state Reachable first second left right first_events second_events Different First Second a b A B.
  destruct (reachable_invariant state Reachable) as [progress Invariant].
  pose proof Invariant as [_ [_ [_ [Bounded _]]]].
  destruct (advance_event progress state first left first_events a Invariant First A) as [left_thread [Left Left_event]].
  destruct (advance_event progress state second right second_events b Invariant Second B) as [right_thread [Right Right_event]].
  destruct (N.eq_dec (block_of_thread left_thread) (block_of_thread right_thread)) as [Same|Other].
  - rewrite <-Same in Right_event.
    exact (plan_local _ _ _ _ valid first second left_thread right_thread _ a b Different Left Right Same (Bounded first left_thread Left)
      Left_event Right_event).
  - exact (plan_cross _ _ _ _ valid first second left_thread right_thread _ _ a b Left Right Other
      (Bounded first left_thread Left) (Bounded second right_thread Right) Left_event Right_event).
Qed.

Theorem plan_layouts_reachable : forall state,reachable_collective initial state -> state_layouts_valid state.
Proof.
  intros state Reachable;destruct (reachable_invariant state Reachable) as [progress Invariant].
  pose proof Invariant as [_ [_ [_ [Bounded _]]]].
  apply Forall_forall;intros actual Member;destruct (In_nth_error _ _ Member) as [index Actual].
  destruct (thread_lookup progress state index actual Invariant Actual) as [thread [Found [_ [_ [_ [[control_memory Prefix] _]]]]]].
  pose proof (plan_layouts _ _ _ _ valid index thread _ _ _ _ _ Found (Bounded index thread Found)
    (eq_sym (firstn_skipn (progress_done progress index) _)) Prefix) as Layouts.
  unfold thread_layouts_valid;destruct (thread_state (collective_thread actual));exact Layouts.
Qed.

(** ** Conflicting recorded events are ordered *)
Lemma publication_between : forall block events first second,
  (first<=second)%nat -> (publication_count block (firstn first events)<publication_count block (firstn second events))%nat ->
  exists position publication,(first<=position<second)%nat /\ nth_error events position=Some (PublicationEvent publication) /\
    publication_block publication=block.
Proof.
  intros block events first second Order;induction second as [|second IH];intros More.
  - replace first with 0%nat in More by lia;cbn in More;lia.
  - destruct (Nat.eq_dec first (S second)) as [->|Below];[lia|].
    destruct (nth_error events second) as [event|] eqn:Event.
    + rewrite (firstn_S_nth _ _ _ _ Event),publication_count_app in More.
      destruct event as [access|publication].
      * unfold publication_count at 2 in More;cbn in More;rewrite Nat.add_0_r in More.
        destruct (IH ltac:(lia) More) as [position [found [Range Rest]]];exists position,found;split;[lia|exact Rest].
      * destruct (N.eqb_spec (publication_block publication) block) as [Same|Different].
        -- exists second,publication;split;[lia|split;[exact Event|exact Same]].
        -- unfold publication_count at 2 in More;cbn in More;apply N.eqb_neq in Different;rewrite Different in More;cbn in More.
           rewrite Nat.add_0_r in More;destruct (IH ltac:(lia) More) as [position [found [Range Rest]]];exists position,found;split;[lia|exact Rest].
    + apply nth_error_None in Event;rewrite (firstn_all2 (n:=S second) events) in More by lia.
      assert (Fewer:(publication_count block (firstn first events)<publication_count block (firstn second events))%nat).
      { rewrite (firstn_all2 (n:=second) events) by lia;exact More. }
      destruct (IH ltac:(lia) Fewer) as [position [found [Range Rest]]];exists position,found;split;[lia|exact Rest].
Qed.
Lemma publication_count_monotone : forall block events first second,
  (first<=second)%nat -> (publication_count block (firstn first events)<=publication_count block (firstn second events))%nat.
Proof.
  intros block events first second Order;induction Order as [|second Order IH];[lia|].
  destruct (nth_error events second) as [event|] eqn:Event.
  - rewrite (firstn_S_nth _ _ _ _ Event),publication_count_app;lia.
  - apply nth_error_None in Event;rewrite (firstn_all2 (n:=S second) events) by lia.
    rewrite (firstn_all2 (n:=second) events) in IH by lia;exact IH.
Qed.

Theorem plan_order : forall schedule final events,
  run_trace schedule initial=Returned (final,events) -> phase_ordered_trace events.
Proof.
  intros schedule final events Run.
  destruct initial_invariant as [Invariant Tagged0].
  destruct (run_preserves _ _ _ _ _ _ Invariant Tagged0 Run) as [progress [_ [Tags [Publications _]]]].
  cbn [app] in Tags,Publications.
  intros i j a b Order A B Conflict.
  destruct (Tags i a A) as [p [left [g [k [Left [Left_step [Left_bound Left_count]]]]]]].
  destruct (Tags j b B) as [q [right [h [l [Right [Right_step [Right_bound Right_count]]]]]]].
  pose proof (run_events_nth _ _ _ Left_step) as Left_event;pose proof (run_events_nth _ _ _ Right_step) as Right_event.
  pose proof (plan_event_owner settings threads memory plan valid p left g a Left Left_bound Left_event) as Left_owner.
  pose proof (plan_event_owner settings threads memory plan valid q right h b Right Right_bound Right_event) as Right_owner.
  destruct (Nat.eq_dec p q) as [->|Distinct].
  - rewrite Left in Right;injection Right as <-;eapply ProgramOrder;[exact Order|exact A|exact B|congruence].
  - destruct (N.eq_dec (block_of_thread left) (block_of_thread right)) as [Same|Other];
      [|exfalso;exact (plan_cross _ _ _ _ valid p q left right g h a b Left Right Other Left_bound Right_bound Left_event Right_event Conflict)].
    destruct (Nat.lt_total g h) as [Earlier|[Equal|Later]].
    + rewrite <-Same in Right_count.
      destruct (publication_between (block_of_thread left) events (S i) j ltac:(lia)) as [position [publication [Range [Found Block]]]].
      { rewrite (firstn_S_nth _ _ _ _ A),publication_count_app,Left_count,Right_count;unfold publication_count;cbn;lia. }
      eapply BlockPublicationOrder with (k:=position);[lia|exact A|exact Found|exact B|].
      unfold publication_orders;rewrite Left_owner,Right_owner.
      split;[exact (eq_sym Block)|];split;[unfold block_of_thread in Same;rewrite <-Same;exact (eq_sym Block)|];split.
      * apply (Publications position publication Found left);[eapply nth_error_In;exact Left|exact (eq_sym Block)].
      * apply (Publications position publication Found right);[eapply nth_error_In;exact Right|rewrite <-Same;exact (eq_sym Block)].
    + exfalso;apply (plan_local _ _ _ _ valid p q left right g a b Distinct Left Right Same Left_bound Left_event);[rewrite Equal;exact Right_event|exact Conflict].
    + rewrite <-Same in Right_count;pose proof (publication_count_monotone (block_of_thread left) events i j ltac:(lia));lia.
Qed.

(** ** The certificate *)
Definition plan_phase_certificate (Positive:collective_positive initial) (Valid:collective_valid initial)
  : phase_source_certificate initial :=
  {|phase_operational:={|source_positive:=Positive;source_valid:=Valid;source_local_safety:=plan_local_safety;
     source_uniform:=plan_uniform;source_independent_frontier:=plan_frontier|};
    phase_source_layouts:=plan_layouts_reachable;phase_source_order:=plan_order|}.

(** ** Final memory *)
Definition plan_sequence := flat_map (fun phase=>pool_events (fun index thread=>
  if Nat.leb phase (phases thread) then run_events (plan_steps plan index phase) else []) 0 threads) (seq 0 (plan_bound threads plan)).

Theorem finished_memory : forall schedule final events,
  run_trace schedule initial=Returned (final,events) -> collective_finished final ->
  byte_memory_equiv (collective_memory final) (apply_writes memory plan_sequence).
Proof.
  intros schedule final events Run Finished.
  destruct initial_invariant as [Invariant0 Tagged0].
  destruct (run_preserves _ _ _ _ _ _ Invariant0 Tagged0 Run) as [progress [Invariant _]].
  pose proof Invariant as [_ [_ [_ [Bounded [_ Memory]]]]].
  assert (Complete:forall index thread,nth_error threads index=Some thread ->
    progress_generation progress (block_of_thread thread)=phases thread /\
    progress_done progress index=length (plan_steps plan index (phases thread))).
  { intros index thread Found.
    destruct (actual_thread_exists settings capabilities threads memory plan progress final index thread Invariant Found) as [actual Actual].
    pose proof ((proj1 (proj2 (proj2 (proj2 (proj2 Invariant))))) index thread actual Found Actual) as Progress.
    assert (Done:thread_state (collective_thread actual)=ThreadFinished).
    { exact (proj1 (proj1 (Forall_forall _ _) Finished actual (nth_error_In _ _ Actual))). }
    destruct (Nat.lt_ge_cases (progress_generation progress (block_of_thread thread)) (phases thread)) as [Less|More].
    - exfalso;exact (progressed_not_finished progress index thread actual Bounded Found Progress (or_introl Less) Done).
    - assert (Equal:progress_generation progress (block_of_thread thread)=phases thread) by (pose proof (Bounded index thread Found);lia).
      split;[exact Equal|].
      pose proof Progress as [_ [_ [Within _]]].
      destruct (Nat.lt_ge_cases (progress_done progress index)
        (length (plan_steps plan index (progress_generation progress (block_of_thread thread))))) as [Short|Long].
      + exfalso;exact (progressed_not_finished progress index thread actual Bounded Found Progress (or_intror Short) Done).
      + rewrite <-Equal;lia. }
  assert (Same:progress_sequence threads plan progress=plan_sequence).
  { unfold progress_sequence,plan_sequence;apply flat_map_ext;intros phase.
    unfold progress_phase;apply pool_events_ext;intros index thread Found;cbn [Nat.add].
    destruct (Complete index thread Found) as [Generation Done].
    unfold progress_slice;rewrite Generation,Done.
    destruct (Nat.ltb_spec phase (phases thread));destruct (Nat.eqb_spec phase (phases thread));
      destruct (Nat.leb_spec phase (phases thread));try lia;try reflexivity.
    subst phase;rewrite firstn_all;reflexivity. }
  rewrite <-Same;exact Memory.
Qed.

Theorem finished_block_cell : forall schedule final events block id offset,
  run_trace schedule initial=Returned (final,events) -> collective_finished final ->
  (forall index thread phase,nth_error threads index=Some thread -> block_of_thread thread<>block -> (phase<=phases thread)%nat ->
    cell_writes id offset (run_events (plan_steps plan index phase))=[]) ->
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block -> (plan_phases plan block<phases thread+1)%nat) ->
  (forall index thread,nth_error threads index=Some thread -> block_of_thread thread=block) \/ True ->
  phase_cell (collective_memory final) id offset=
  phase_cell (apply_writes memory (flat_map (fun phase=>pool_events (fun index thread=>
    if N.eqb (block_of_thread thread) block then
      (if Nat.leb phase (phases thread) then run_events (plan_steps plan index phase) else []) else []) 0 threads)
    (seq 0 (plan_bound threads plan)))) id offset.
Proof.
  intros schedule final events block id offset Run Finished Others _ _.
  rewrite (byte_memory_equiv_cells _ _ _ _ (finished_memory schedule final events Run Finished)).
  apply apply_writes_same_cell_writes;unfold plan_sequence.
  apply flat_map_cell_writes_ext;intros phase _;rewrite !pool_events_cell_writes;apply pool_events_ext;intros index thread Found.
  cbn [Nat.add];destruct (N.eqb_spec (block_of_thread thread) block) as [Same|Different];[reflexivity|].
  destruct (Nat.leb_spec phase (phases thread));[|reflexivity].
  exact (Others index thread phase Found Different ltac:(lia)).
Qed.
End Certificate.
