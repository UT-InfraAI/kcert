(** * Collective safety and phase admission for the fixed-shape ReLU family. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext
  ThreadStep ThreadRank ThreadCorrespondence FixedViews SingleThread Interleaving Barrier AccessEvents Trace Ordering
  Progress CollectiveRank OperationalCommutation BlockCommutation OwnershipFrontier OperationalFork
  OperationalConfluence PhaseAdmission PhaseSchedule.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier MemoryLayout.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans Model Initialization
  ScalarExecution Execution Control.
Import ListNotations.
Open Scope Z_scope.

Definition relu_thread_invariant program raw thread : Prop := exists block lane stage,
  Z.of_nat block<relu_grid program /\ Z.of_nat lane<relu_threads program /\
  (stage<=relu_stage_limit program)%nat /\
  thread=single_thread (relu_context program block lane) (relu_stage_control program raw block lane stage).
Definition relu_state_invariant program storage raw state : Prop :=
  collective_settings state=relu_settings program /\
  collective_capabilities state=a100_barrier_capabilities /\ collective_publications state=[] /\
  relu_model_state storage raw (collective_memory state) /\
  Forall (relu_thread_invariant program raw) (collective_threads state).
Definition relu_trace_invariant program storage events : Prop := Forall (fun event=>match event with
  | MemoryEvent access=>exists block lane,
      Z.of_nat block<relu_grid program /\ Z.of_nat lane<relu_threads program /\
      relu_access_shape program storage block lane access
  | PublicationEvent _=>False end) events.

Lemma relu_initial_invariant : forall program storage raw,
  relu_state_invariant program storage raw (relu_initial program storage raw).
Proof.
  intros;split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;
    [apply relu_initial_memory_state|].
  unfold relu_initial;cbn [collective_threads];apply Forall_forall.
  intros thread Hin;apply in_map_iff in Hin as [context [<- Hin]].
  destruct (relu_contexts_member program context Hin) as [block [lane [-> [Hb Ht]]]].
  exists block,lane,0%nat;split;[exact Hb|];split;[exact Ht|];split;[lia|].
  rewrite relu_stage_initial;reflexivity.
Qed.
Lemma relu_item_index_injective : forall program block lane item other_block other_lane other_item,
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program -> (item<relu_items_nat program)%nat ->
  Z.of_nat other_block<relu_grid program -> Z.of_nat other_lane<relu_threads program ->
  (other_item<relu_items_nat program)%nat ->
  relu_item_index program block lane item=relu_item_index program other_block other_lane other_item ->
  block=other_block /\ lane=other_lane /\ item=other_item.
Proof.
  intros program block lane item other_block other_lane other_item Hb Ht Hj Hu Hv Hk E.
  rewrite !relu_item_index_plan in E.
  assert (Hleft:relu_coordinates_valid (relu_threads program) (relu_items_count program)
      (Z.of_nat block) (Z.of_nat lane) (Z.of_nat item)).
  { unfold relu_coordinates_valid;pose proof (relu_threads_positive program);pose proof (relu_items_positive program).
    assert (Z.of_nat item<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hj).
    repeat split;lia. }
  assert (Hright:relu_coordinates_valid (relu_threads program) (relu_items_count program)
      (Z.of_nat other_block) (Z.of_nat other_lane) (Z.of_nat other_item)).
  { unfold relu_coordinates_valid;pose proof (relu_threads_positive program);pose proof (relu_items_positive program).
    assert (Z.of_nat other_item<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hk).
    repeat split;lia. }
  destruct (relu_index_unique _ _ _ _ _ _ _ _ Hleft Hright E) as [Eb [Et Ei]];
    repeat split;apply Nat2Z.inj;assumption.
Qed.
Lemma relu_conflict_same_owner : forall program storage block lane other_block other_lane first second,
  relu_storage_header_valid storage ->
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program ->
  Z.of_nat other_block<relu_grid program -> Z.of_nat other_lane<relu_threads program ->
  relu_access_shape program storage block lane first ->
  relu_access_shape program storage other_block other_lane second ->
  byte_conflict first second -> block=other_block /\ lane=other_lane.
Proof.
  intros program storage block lane other_block other_lane first second Hstorage Hb Ht Hu Hv
    [item [Hitem [Howner [Hwidth [Hoffset [Hdomain Haccess]]]]]]
    [other_item [Hother [Howner' [Hwidth' [Hoffset' [Hdomain' Haccess']]]]]] Hconflict.
  pose proof (relu_item_index_bounds program block lane item Hb Ht Hitem) as Hindex.
  pose proof (relu_item_index_bounds program other_block other_lane other_item Hu Hv Hother) as Hindex'.
  assert (Hdisjoint:relu_input_base storage+4*relu_count<=relu_output_base storage \/
    relu_output_base storage+relu_output_size storage<=relu_input_base storage).
  { unfold relu_storage_header_valid in Hstorage;tauto. }
  assert (Hsize:4*relu_count<=relu_output_size storage) by (unfold relu_storage_header_valid in Hstorage;tauto).
  unfold byte_conflict,intervals_overlap,event_end,event_address in Hconflict;
    rewrite Hwidth,Hwidth',Hoffset,Hoffset' in Hconflict;cbn [storage_bytes] in Hconflict.
  destruct Hconflict as [_ [[Hover Hreverse] Hwrite]].
  destruct Haccess as [[Hm [Hid Hbase]]|[Hm [Hid Hbase]]],
    Haccess' as [[Hm' [Hid' Hbase']]|[Hm' [Hid' Hbase']]];
    rewrite Hbase,Hbase' in Hover,Hreverse.
  - destruct Hwrite;congruence.
  - destruct Hdisjoint;lia.
  - destruct Hdisjoint;lia.
  - assert (Eindex:relu_item_index program block lane item=relu_item_index program other_block other_lane other_item) by lia.
    destruct (relu_item_index_injective _ _ _ _ _ _ _ Hb Ht Hitem Hu Hv Hother Eindex) as [Eb [Et Ei]];auto.
Qed.
Lemma relu_replace_invariant : forall P threads index next,
  Forall P threads -> P next -> Forall P (replace_collective index next threads).
Proof.
  intros P threads;induction threads as [|thread rest IH];intros [|index] next H Hnext;
    cbn [replace_collective];inversion H;subst;constructor;auto.
Qed.

Lemma relu_collective_step : forall program storage raw block lane stage memory,
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program ->
  relu_storage_header_valid storage -> relu_raw_input_valid raw -> relu_model_state storage raw memory ->
  (stage<relu_stage_limit program)%nat ->
  step_collective_thread (relu_settings program) a100_barrier_capabilities
    (single_thread (relu_context program block lane) (relu_stage_control program raw block lane stage)) memory=
  Returned (single_thread (relu_context program block lane)
    (relu_stage_control program raw block lane (S stage)),
    relu_stage_memory program raw block lane stage memory).
Proof.
  intros;rewrite (fixed_views_collective_step descriptor_injective (relu_settings program) a100_barrier_capabilities
    (relu_context program block lane) (relu_stage_control program raw block lane stage) memory
    (relu_context_checked program block lane H H0) (relu_stage_control_views _ _ _ _ _)).
  cbn [relu_settings settings_limits settings_memory a100_launch_limits launch_index_width].
  rewrite relu_control_step with (storage:=storage) by (try assumption;lia);reflexivity.
Qed.
Lemma relu_finished_step_impossible : forall program raw block lane stage memory after next_memory,
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program ->
  stage=relu_stage_limit program ->
  step_collective_thread (relu_settings program) a100_barrier_capabilities
    (single_thread (relu_context program block lane) (relu_stage_control program raw block lane stage)) memory<>
  Returned (after,next_memory).
Proof.
  intros;subst stage;rewrite (fixed_views_collective_step descriptor_injective (relu_settings program) a100_barrier_capabilities
    (relu_context program block lane) (relu_stage_control program raw block lane (relu_stage_limit program)) memory
    (relu_context_checked program block lane H H0) (relu_stage_control_views _ _ _ _ _)).
  rewrite (proj2 (relu_stage_finished program raw block lane (relu_stage_limit program) (Nat.le_refl _)) eq_refl).
  cbn [relu_settings settings_limits settings_memory a100_launch_limits launch_index_width].
  unfold step_thread;rewrite relu_execution_context by lia;discriminate.
Qed.

Theorem relu_invariant_step : forall program storage raw state action next events,
  relu_storage_header_valid storage -> relu_raw_input_valid raw -> relu_state_invariant program storage raw state ->
  traced_action action state=Returned (next,events) ->
  relu_state_invariant program storage raw next /\ relu_trace_invariant program storage events.
Proof.
  intros program storage raw state [index|index] next events Hv Hr
    [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]] E.
  - destruct (traced_advance_origin _ _ _ _ E) as
      [thread [after [after_memory [observation [Et [Es [Eo [En Ee]]]]]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
      [block [lane [stage [Hb [Ht [Hstage Ethread]]]]]];subst thread.
    rewrite Hsettings,Hcaps in Es;rewrite Hsettings in Eo.
    assert (Hactive:(stage<relu_stage_limit program)%nat).
    { assert (Hnot:stage<>relu_stage_limit program) by
        (intro Ef;eapply relu_finished_step_impossible;[exact Hb|exact Ht|exact Ef|exact Es]);lia. }
    rewrite relu_collective_step with (storage:=storage) in Es by assumption;
      inversion Es;subst after after_memory.
    split.
    + rewrite En;split;[exact Hsettings|];split;[exact Hcaps|];split;[exact Hpubs|];split.
      * apply relu_stage_memory_state;exact Hmemory.
      * apply relu_replace_invariant;[exact Hthreads|].
        exists block,lane,(S stage);repeat split;try assumption;try lia;reflexivity.
    + rewrite Ee;destruct observation as [event|];[|constructor].
      constructor;[|constructor];exists block,lane;split;[exact Hb|];split;[exact Ht|].
      eapply relu_control_access;try exact Hv;try exact Hr;try exact Hmemory;try exact Eo;lia.
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ew Hrest]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
      [block [lane [stage [Hb [Ht [Hstage Ethread]]]]]];subst thread;discriminate.
Qed.
Theorem relu_reachable_invariant : forall program storage raw state,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  reachable_collective (relu_initial program storage raw) state -> relu_state_invariant program storage raw state.
Proof.
  intros program storage raw state Hv Hr Hreach;induction Hreach;
    [apply relu_initial_invariant|exact (proj1 (relu_invariant_step _ _ _ _ _ _ _ Hv Hr IHHreach H))].
Qed.
Theorem relu_actual_trace_invariant : forall schedule program storage raw state final events,
  relu_storage_header_valid storage -> relu_raw_input_valid raw -> relu_state_invariant program storage raw state ->
  run_trace schedule state=Returned (final,events) -> relu_trace_invariant program storage events.
Proof.
  induction schedule as [|action rest IH];intros program storage raw state final events Hv Hr Hstate E;
    cbn [run_trace] in E.
  - inversion E;constructor.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:Et;cbn [bind_execution] in E;try discriminate.
    destruct (run_trace rest middle) as [[after later]|r| |r|r] eqn:Er;cbn [bind_execution] in E;try discriminate.
    inversion E;subst final events;apply Forall_app.
    destruct (relu_invariant_step _ _ _ _ _ _ _ Hv Hr Hstate Et) as [Hm Hfirst];split;
      [exact Hfirst|eapply IH;eassumption].
Qed.
Lemma relu_trace_phase_order : forall program storage events,
  relu_storage_header_valid storage -> relu_trace_invariant program storage events -> phase_ordered_trace events.
Proof.
  intros program storage events Hv Htrace i j first second Hlt Ef Es Hconf.
  destruct (proj1 (Forall_forall _ _) Htrace _ (nth_error_In _ _ Ef)) as [block [lane [Hb [Ht Hfirst]]]].
  destruct (proj1 (Forall_forall _ _) Htrace _ (nth_error_In _ _ Es)) as [other_block [other_lane [Hu [Hw Hsecond]]]].
  destruct (relu_conflict_same_owner _ _ _ _ _ _ _ _ Hv Hb Ht Hu Hw Hfirst Hsecond Hconf) as [Eb Et];
    subst other_block other_lane.
  eapply ProgramOrder;[exact Hlt|exact Ef|exact Es|].
  destruct Hfirst as [item [Hitem [Ho Hrest]]],Hsecond as [other_item [Hother [Ho' Hrest']]];congruence.
Qed.
Theorem relu_reachable_frontier : forall program storage raw state,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  reachable_collective (relu_initial program storage raw) state -> frontier_nonconflicting state.
Proof.
  intros program storage raw state Hv Hr Hreach first second left right first_events second_events
    Hneq Ef Es aevent bevent Ha Hb Hconf.
  pose proof (relu_reachable_invariant _ _ _ _ Hv Hr Hreach) as Hstate.
  destruct (relu_invariant_step _ _ _ _ _ _ _ Hv Hr Hstate Ef) as [Hleft Hfirst].
  destruct (relu_invariant_step _ _ _ _ _ _ _ Hv Hr Hstate Es) as [Hright Hsecond].
  destruct (proj1 (Forall_forall _ _) Hfirst _ Ha) as [block [lane [Hblock [Hlane Hshape]]]].
  destruct (proj1 (Forall_forall _ _) Hsecond _ Hb) as [other_block [other_lane [Hother [Hother_lane Hshape']]]].
  destruct (relu_conflict_same_owner _ _ _ _ _ _ _ _ Hv Hblock Hlane Hother Hother_lane Hshape Hshape' Hconf)
    as [Eb Et];subst other_block other_lane.
  pose proof (reachable_collective_valid _ _ (relu_initial_valid program storage raw) Hreach) as Hvalid.
  destruct (traced_advance_origin _ _ _ _ Ef) as [tf [af [mf [of [Etf [Stepf [Accessf [Nextf Eventsf]]]]]]]].
  destruct (traced_advance_origin _ _ _ _ Es) as [ts [as_ [ms [os [Ets [Steps [Accesss [Nexts Eventss]]]]]]]].
  rewrite Eventsf in Ha;rewrite Eventss in Hb;destruct of as [fe|],os as [se|];
    cbn [observation_events] in Ha,Hb;try contradiction.
  destruct Ha as [Ea|[]],Hb as [Eb|[]];inversion Ea;inversion Eb;subst fe se.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Accessf)) as Hof.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Accesss)) as Hos.
  destruct Hshape as [item [Hitem [Howner Hrest]]],Hshape' as [other_item [Hitem' [Howner' Hrest']]].
  eapply collective_index_owners_distinct;[exact Hvalid|exact Etf|exact Ets|exact Hneq|];
    cbn [execution_access_context] in Hof,Hos;congruence.
Qed.
Definition relu_source_certificate program storage raw
  (Hv:relu_storage_header_valid storage) (Hr:relu_raw_input_valid raw)
  : phase_source_certificate (relu_initial program storage raw).
Proof.
  refine {|phase_operational:={|source_positive:=_;source_valid:=_;source_local_safety:=_;source_uniform:=_;
    source_independent_frontier:=_|};phase_source_layouts:=_;phase_source_order:=_|}.
  - unfold collective_positive,relu_initial;cbn [collective_threads];apply Forall_forall.
    intros thread Hin;apply in_map_iff in Hin as [context [<- Hin]];apply initial_thread_positive.
  - apply relu_initial_valid.
  - intros state Hreach index thread Et Hw Hf.
    destruct (relu_reachable_invariant _ _ _ _ Hv Hr Hreach) as [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
      [block [lane [stage [Hb [Ht [Hstage Ethread]]]]]];subst thread.
    rewrite Hsettings,Hcaps.
    assert (Hactive:(stage<relu_stage_limit program)%nat).
    { assert (Hnot:stage<>relu_stage_limit program).
      { intro E;subst stage;apply Hf;cbn [single_thread collective_thread thread_state];
        apply (proj2 (relu_stage_finished _ _ _ _ _ (Nat.le_refl _)));reflexivity. }
      lia. }
    eexists;eexists;eapply relu_collective_step;eassumption.
  - intros state Hreach thread wait Hin Hw.
    destruct (relu_reachable_invariant _ _ _ _ Hv Hr Hreach) as [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ Hin) as
      [block [lane [stage [Hb [Ht [Hstage Ethread]]]]]];subst thread;discriminate.
  - intros state Hreach;eapply relu_reachable_frontier;eassumption.
  - intros state Hreach.
    destruct (relu_reachable_invariant _ _ _ _ Hv Hr Hreach) as [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]].
    apply Forall_forall;intros thread Hin.
    destruct (proj1 (Forall_forall _ _) Hthreads _ Hin) as
      [block [lane [stage [Hb [Ht [Hstage Ethread]]]]]];subst thread.
    pose proof (relu_stage_control_views program raw block lane stage) as Hviews.
    destruct (relu_stage_control program raw block lane stage) as [expected types region env k|];[|exact I].
    destruct Hviews as [Hregion [Henv Hk]];intros id descriptor Ed;exact (Henv id (MemrefBinding descriptor) Ed).
  - intros schedule final events E;apply (relu_trace_phase_order program storage events);[exact Hv|].
    eapply relu_actual_trace_invariant;[exact Hv|exact Hr|apply relu_initial_invariant|exact E].
Defined.
