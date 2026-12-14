(** * Every interleaving of a valid phase plan follows its canonical runs.
    The invariant gives each block one generation. Every thread of the block has
    completed a prefix of its run for that phase, or waits at the phase barrier.
    Memory equals the initial memory with the completed events applied in phase
    order. Recorded memory events carry their thread, phase and step, and the
    number of earlier releases of their block equals that phase. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering
  MemoryEquivalence AddressBinding OperationalReplay OperationalCommutation ReferenceVisibility Progress.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan.
Import ListNotations.

Definition block_publication block event := match event with
  | PublicationEvent publication=>N.eqb (publication_block publication) block | MemoryEvent _=>false end.
Definition publication_count block events := length (filter (block_publication block) events).
Lemma publication_count_app : forall block first second,
  publication_count block (first++second)=(publication_count block first+publication_count block second)%nat.
Proof. intros;unfold publication_count;rewrite filter_app,length_app;reflexivity. Qed.

Lemma step_thread_not_barrier : forall iw cfg context expected types operation operands following env continuation memory result,
  step_thread iw cfg context (ThreadRunning expected types (RegionDo (BarrierInstruction operation operands) following) env continuation) memory=
    Returned result -> False.
Proof.
  intros iw cfg context expected types operation operands following env continuation memory result Step.
  unfold step_thread in Step;destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in Step;try discriminate.
  unfold eval_instruction_in_context in Step;destruct (check_execution_context _ _) as [[]|reason| |reason|reason];
    cbn [bind_execution] in Step;discriminate.
Qed.
Lemma step_thread_not_finished : forall iw cfg context memory result,
  step_thread iw cfg context ThreadFinished memory=Returned result -> False.
Proof.
  intros iw cfg context memory result Step;unfold step_thread in Step;
    destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in Step;discriminate.
Qed.
Lemma collective_step_of_thread : forall settings capabilities thread memory next next_memory,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread thread))=Returned tt ->
  collective_wait thread=None ->
  step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) (thread_context (collective_thread thread))) (thread_state (collective_thread thread)) memory=
    Returned (next,next_memory) ->
  step_collective_thread settings capabilities thread memory=
    Returned ({|collective_thread:={|thread_context:=thread_context (collective_thread thread);thread_state:=next|};
      collective_generation:=collective_generation thread;collective_wait:=None|},next_memory).
Proof.
  intros settings capabilities thread memory next next_memory Bound Running Step.
  unfold step_collective_thread;rewrite Bound;cbn [bind_execution];rewrite Running.
  destruct (thread_state (collective_thread thread)) as [expected types region env continuation|] eqn:State;
    [|exfalso;eapply step_thread_not_finished;exact Step].
  destruct region as [kind ids|instruction following];[rewrite Step;reflexivity|].
  destruct instruction;try (rewrite Step;reflexivity).
  exfalso;eapply step_thread_not_barrier;exact Step.
Qed.

Lemma skipn_nth_error_cons : forall (A:Type) (values:list A) count value,
  nth_error values count=Some value -> skipn count values=value::skipn (S count) values.
Proof.
  intros A values;induction values as [|head values IH];intros [|count] value Found;cbn in Found;try discriminate.
  - injection Found as <-;reflexivity.
  - cbn [skipn];exact (IH count value Found).
Qed.
Lemma firstn_S_nth : forall (A:Type) (values:list A) count value,
  nth_error values count=Some value -> firstn (S count) values=firstn count values++[value].
Proof.
  intros A values;induction values as [|head values IH];intros [|count] value Found;cbn in Found;try discriminate.
  - injection Found as <-;reflexivity.
  - cbn [firstn app];f_equal;exact (IH count value Found).
Qed.
Lemma run_events_nth : forall steps step event,
  nth_error steps step=Some (Some event) -> In event (run_events steps).
Proof.
  induction steps as [|observation steps IH];intros [|step] event Found;cbn in Found;try discriminate.
  - injection Found as ->;cbn;left;reflexivity.
  - cbn [run_events flat_map];apply in_or_app;right;exact (IH step event Found).
Qed.
Lemma cell_writes_nil_iff : forall id offset events,
  cell_writes id offset events=[] <-> forall event,In event events -> writes_cell event id offset=false.
Proof.
  intros id offset events;unfold cell_writes;split.
  - intros Empty event Member;destruct (writes_cell event id offset) eqn:Writes;[|reflexivity].
    assert (Inside:In event (filter (fun event=>writes_cell event id offset) events)) by (apply filter_In;auto).
    rewrite Empty in Inside;contradiction.
  - intros None;induction events as [|event events IH];[reflexivity|].
    cbn [filter];rewrite (None event (or_introl eq_refl));apply IH;intros other Member;apply None;right;exact Member.
Qed.

Section Invariant.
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
Local Notation frozen_memory:=(frozen threads memory plan).
Local Notation context:=(plan_context settings).

Definition thread_progress progress index initial actual : Prop :=
  let block:=block_of_thread initial in let current:=progress_generation progress block in
  let finished:=progress_done progress index in
  thread_context (collective_thread actual)=thread_context (collective_thread initial) /\
  collective_generation actual=N.of_nat current /\
  (finished<=length (plan_steps plan index current))%nat /\
  (exists control_memory,phase_run iw cfg (context initial) (plan_start plan index current) (frozen_memory block current)
    (firstn finished (plan_steps plan index current)) (thread_state (collective_thread actual)) control_memory) /\
  (collective_wait actual=None \/
   (finished=length (plan_steps plan index current) /\ (current<phases initial)%nat /\
    collective_wait actual=Some {|wait_occurrence:={|occurrence_site:=plan_site plan block current;
      occurrence_loops:=plan_loops plan block current;occurrence_generation:=N.of_nat current|};
      wait_resume:=plan_start plan index (S current)|})).

Definition phase_invariant progress state : Prop :=
  collective_settings state=settings /\ collective_capabilities state=capabilities /\
  length (collective_threads state)=length threads /\ progress_bounded threads plan progress /\
  (forall index initial actual,nth_error threads index=Some initial -> nth_error (collective_threads state) index=Some actual ->
    thread_progress progress index initial actual) /\
  byte_memory_equiv (collective_memory state) (apply_writes memory (progress_sequence threads plan progress)).

Definition trace_invariant progress events : Prop :=
  (forall position event,nth_error events position=Some (MemoryEvent event) -> exists index initial phase step,
    nth_error threads index=Some initial /\ nth_error (plan_steps plan index phase) step=Some (Some event) /\
    (phase<=phases initial)%nat /\ publication_count (block_of_thread initial) (firstn position events)=phase) /\
  (forall position publication,nth_error events position=Some (PublicationEvent publication) ->
    forall initial,In initial threads -> block_of_thread initial=publication_block publication ->
    In (physical_access_context (thread_context (collective_thread initial))) (publication_participants publication)) /\
  (forall index initial,nth_error threads index=Some initial ->
    publication_count (block_of_thread initial) events=progress_generation progress (block_of_thread initial)).

(** ** Facts about plan events *)
Lemma plan_event_valid : forall index initial phase event,nth_error threads index=Some initial -> (phase<=phases initial)%nat ->
  In event (run_events (plan_steps plan index phase)) -> event_valid iw cfg memory event.
Proof.
  intros index initial phase event Found Bound Member.
  destruct (plan_run _ _ _ _ valid index initial phase Found Bound) as [final Run].
  eapply event_valid_headers_equal;[|exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member)].
  rewrite frozen_writes;intros id;symmetry;apply apply_writes_headers.
Qed.
Lemma plan_event_owner : forall index initial phase event,nth_error threads index=Some initial -> (phase<=phases initial)%nat ->
  In event (run_events (plan_steps plan index phase)) ->
  event_owner event=physical_access_context (thread_context (collective_thread initial)).
Proof.
  intros index initial phase event Found Bound Member.
  destruct (plan_run _ _ _ _ valid index initial phase Found Bound) as [final Run].
  exact (phase_run_owner _ _ _ _ _ _ _ _ _ Run Member).
Qed.

(** An event that covers a cell excludes covering writes by every competing thread. *)
Lemma covering_excludes : forall index initial phase event id offset,
  nth_error threads index=Some initial -> (phase<=phases initial)%nat ->
  In event (run_events (plan_steps plan index phase)) -> covers_cell event id offset=true ->
  (event_mode event=WriteAccess \/ True) ->
  (forall other right other_phase,nth_error threads other=Some right -> block_of_thread right<>block_of_thread initial ->
    (other_phase<=phases right)%nat -> cell_writes id offset (run_events (plan_steps plan other other_phase))=[]) /\
  (forall other right,nth_error threads other=Some right -> other<>index -> block_of_thread right=block_of_thread initial ->
    cell_writes id offset (run_events (plan_steps plan other phase))=[]).
Proof.
  intros index initial phase event id offset Found Bound Member Covers _.
  assert (Excluded:forall other right other_phase,nth_error threads other=Some right -> (other_phase<=phases right)%nat ->
    (forall competitor,In competitor (run_events (plan_steps plan other other_phase)) -> ~byte_conflict competitor event) ->
    cell_writes id offset (run_events (plan_steps plan other other_phase))=[]).
  { intros other right other_phase Right Other_bound Free;apply cell_writes_nil_iff;intros competitor Inside.
    destruct (writes_cell competitor id offset) eqn:Writes;[|reflexivity].
    exfalso;apply (Free competitor Inside);unfold writes_cell in Writes;apply Bool.andb_true_iff in Writes as [Mode Cover].
    eapply covering_events_conflict with (memory:=memory);
      [exact (plan_event_valid other right other_phase competitor Right Other_bound Inside)|
       exact (plan_event_valid index initial phase event Found Bound Member)|exact Cover|exact Covers|
       left;apply access_writes_spec;exact Mode]. }
  split.
  - intros other right other_phase Right Different Other_bound;apply (Excluded other right other_phase Right Other_bound).
    intros competitor Inside;exact (plan_cross _ _ _ _ valid other index right initial other_phase phase competitor event
      Right Found Different Other_bound Bound Inside Member).
  - intros other right Right Different Same;apply (Excluded other right phase Right ltac:(rewrite Same;exact Bound)).
    intros competitor Inside;exact (plan_local _ _ _ _ valid other index right initial phase competitor event
      Different Right Found Same ltac:(rewrite Same;exact Bound) Inside Member).
Qed.

Lemma covers_event_bytes : forall event offset,
  event_valid iw cfg memory event ->
  (event_offset event<=offset<event_offset event+Z.of_nat (storage_bytes (event_width event)))%Z ->
  covers_cell event (event_allocation event) offset=true.
Proof.
  intros event offset [a [_ [_ [_ [_ [_ [_ [_ [Length _]]]]]]]]] Range.
  unfold covers_cell;rewrite Nat.eqb_refl,Length;cbn [andb];apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
Qed.

(** ** The remaining canonical run of a thread *)
Lemma thread_remaining : forall progress index initial actual,
  progress_bounded threads plan progress -> nth_error threads index=Some initial -> thread_progress progress index initial actual ->
  exists control_memory final_memory,
    phase_run iw cfg (context initial) (plan_start plan index (progress_generation progress (block_of_thread initial)))
      (frozen_memory (block_of_thread initial) (progress_generation progress (block_of_thread initial)))
      (firstn (progress_done progress index) (plan_steps plan index (progress_generation progress (block_of_thread initial))))
      (thread_state (collective_thread actual)) control_memory /\
    phase_run iw cfg (context initial) (thread_state (collective_thread actual)) control_memory
      (skipn (progress_done progress index) (plan_steps plan index (progress_generation progress (block_of_thread initial))))
      (plan_stop plan index (progress_generation progress (block_of_thread initial))) final_memory.
Proof.
  intros progress index initial actual Bounded Found [_ [_ [_ [[control_memory Prefix] _]]]].
  destruct (plan_run _ _ _ _ valid index initial _ Found (Bounded index initial Found)) as [final Run].
  rewrite <-(firstn_skipn (progress_done progress index) (plan_steps plan index (progress_generation progress (block_of_thread initial)))) in Run.
  destruct (proj1 (phase_run_app _ _ _ _ _ _ _ _ _) Run) as [middle [middle_memory [Left Right]]].
  destruct (phase_run_deterministic _ _ _ _ _ _ _ _ _ _ Left Prefix) as [-> ->].
  exists control_memory,final;split;assumption.
Qed.

(** ** The canonical next step is the actual next step *)
Theorem robust_step : forall progress state index initial actual observation,
  phase_invariant progress state -> nth_error threads index=Some initial -> nth_error (collective_threads state) index=Some actual ->
  collective_wait actual=None ->
  nth_error (plan_steps plan index (progress_generation progress (block_of_thread initial))) (progress_done progress index)=Some observation ->
  exists next next_memory control_memory,
    phase_run iw cfg (context initial) (plan_start plan index (progress_generation progress (block_of_thread initial)))
      (frozen_memory (block_of_thread initial) (progress_generation progress (block_of_thread initial)))
      (firstn (S (progress_done progress index)) (plan_steps plan index (progress_generation progress (block_of_thread initial))))
      next control_memory /\
    step_collective_thread settings capabilities actual (collective_memory state)=
      Returned ({|collective_thread:={|thread_context:=thread_context (collective_thread actual);thread_state:=next|};
        collective_generation:=collective_generation actual;collective_wait:=None|},next_memory) /\
    collective_access settings actual (collective_memory state)=Returned observation /\
    next_memory=apply_writes (collective_memory state) (observation_list observation).
Proof.
  intros progress state index initial actual observation [Settings [_ [_ [Bounded [Threads Memory]]]]] Found Actual Running Next.
  pose proof (Threads index initial actual Found Actual) as Progress.
  destruct (thread_remaining progress index initial actual Bounded Found Progress) as [control_memory [final [Prefix Rest]]].
  set (current:=progress_generation progress (block_of_thread initial)) in *.
  set (finished:=progress_done progress index) in *.
  rewrite (skipn_nth_error_cons _ _ _ _ Next) in Rest.
  destruct (phase_run_cons_inv _ _ _ _ _ _ _ _ _ Rest) as [next [next_memory [Step [Access Tail]]]].
  destruct Progress as [Context [_ [_ _]]].
  assert (Canonical:control_memory=apply_writes memory (flat_map (block_events threads plan (block_of_thread initial)) (seq 0 current)++
    run_events (firstn finished (plan_steps plan index current)))).
  { rewrite (phase_run_memory _ _ _ _ _ _ _ _ Prefix),frozen_writes,apply_writes_app;reflexivity. }
  assert (Headers:memory_headers_equal control_memory (collective_memory state)).
  { intros id;rewrite Canonical,<-(apply_writes_headers _ memory id).
    symmetry;rewrite (byte_memory_equiv_headers _ _ Memory id);symmetry;apply apply_writes_headers. }
  assert (Read:read_observation_holds iw cfg (collective_memory state) observation).
  { destruct observation as [event|];[intros Mode|exact I].
    assert (Member:In event (run_events (plan_steps plan index current))) by (eapply run_events_nth;exact Next).
    assert (Bound:(current<=phases initial)%nat) by exact (Bounded index initial Found).
    destruct (thread_access_effect _ _ _ _ _ _ _ _ Step Access) as [[_ Effect]|[Write _]];[|rewrite Mode in Write;discriminate].
    eapply read_event_cells;[exact Headers| |exact Effect].
    intros offset Range.
    assert (Covers:=covers_event_bytes event offset (plan_event_valid index initial current event Found Bound Member) Range).
    destruct (covering_excludes index initial current event (event_allocation event) offset Found Bound Member Covers (or_intror I))
      as [Others Peers].
    rewrite (byte_memory_equiv_cells _ _ _ _ Memory),Canonical.
    apply apply_writes_same_cell_writes.
    symmetry;exact (progress_cell_writes_current threads plan progress index initial (event_allocation event) offset Bounded Found Others Peers). }
  destruct (step_thread_replay _ _ _ _ _ _ _ _ _ Headers Step Access Read) as [actual_memory [Actual_step Actual_access]].
  unfold plan_context in Actual_step,Actual_access;rewrite <-Context in Actual_step,Actual_access.
  exists next,actual_memory,next_memory;split.
  - rewrite (firstn_S_nth _ _ _ _ Next);apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));exists (thread_state (collective_thread actual)),control_memory.
    split;[exact Prefix|econstructor;[exact Step|exact Access|constructor]].
  - split;[|split].
    + apply collective_step_of_thread;[|exact Running|exact Actual_step].
      rewrite Context;apply (plan_bound_contexts _ _ _ _ valid);eapply nth_error_In;exact Found.
    + unfold collective_access;exact Actual_access.
    + exact (step_memory_writes _ _ _ _ _ _ _ _ Actual_step Actual_access).
Qed.
End Invariant.
