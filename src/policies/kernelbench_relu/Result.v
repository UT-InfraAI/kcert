(** * Coverage and persistent output bytes for the ReLU collective execution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.Nnat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence LaunchContext ThreadStep SingleThread
  Interleaving Barrier Trace LaunchCoverage FiniteMemory Progress OperationalCommutation BlockCommutation.
From Kcert.Policies.kernelbench_relu Require Import Program Specification Plans Model Initialization Execution Control Observation Collective.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Lemma relu_item_index_unique : forall program block thread item block' thread' item',
  Z.of_nat block<relu_grid program -> Z.of_nat thread<relu_threads program -> (item<relu_items_nat program)%nat ->
  Z.of_nat block'<relu_grid program -> Z.of_nat thread'<relu_threads program -> (item'<relu_items_nat program)%nat ->
  relu_item_index program block thread item=relu_item_index program block' thread' item' ->
  block=block' /\ thread=thread' /\ item=item'.
Proof.
  intros program block thread item block' thread' item' Hb Ht Hi Hb' Ht' Hi' E.
  rewrite !relu_item_index_plan in E.
  pose proof (relu_threads_positive program) as HB;pose proof (relu_items_positive program) as HE.
  assert (Hj:Z.of_nat item<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hi).
  assert (Hj':Z.of_nat item'<relu_items_count program) by (unfold relu_items_count;apply Nat2Z.inj_lt;exact Hi').
  assert (Hc:relu_coordinates_valid (relu_threads program) (relu_items_count program)
    (Z.of_nat block) (Z.of_nat thread) (Z.of_nat item)) by (unfold relu_coordinates_valid;repeat split;lia).
  assert (Hc':relu_coordinates_valid (relu_threads program) (relu_items_count program)
    (Z.of_nat block') (Z.of_nat thread') (Z.of_nat item')) by (unfold relu_coordinates_valid;repeat split;lia).
  destruct (relu_index_unique _ _ _ _ _ _ _ _ Hc Hc' E) as [Eb [Et Ei]].
  repeat split;apply Nat2Z.inj;assumption.
Qed.
Lemma relu_item_index_coverage : forall program index,0<=index<relu_count -> exists block thread item,
  Z.of_nat block<relu_grid program /\ Z.of_nat thread<relu_threads program /\
  (item<relu_items_nat program)%nat /\ relu_item_index program block thread item=index.
Proof.
  intros program index Hi.
  destruct (relu_index_coverage (relu_threads program) (relu_items_count program) index
    (relu_threads_positive program) (relu_items_positive program) ltac:(lia))
    as [block [thread [item [Hc E]]]].
  pose proof (relu_index_bounds _ _ _ _ _ Hc) as Hb.
  destruct Hc as [HB [HE [Hblock [Hthread Hitem]]]].
  pose proof (relu_grid_exact program) as Hcount;unfold relu_tile_width in Hb.
  assert (Hgrid:block<relu_grid program) by nia.
  exists (Z.to_nat block),(Z.to_nat thread),(Z.to_nat item).
  rewrite !Z2Nat.id by lia;repeat split;try lia.
  - apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;exact (proj2 Hitem).
  - rewrite relu_item_index_plan,!Z2Nat.id by lia;exact E.
Qed.
Definition relu_slot_correct raw cells index := forall byte,(byte<4)%nat ->
  cells (4*index+Z.of_nat byte)=nth_error (encode_integer LittleEndian Store32 (relu_raw (raw index))) byte.
Lemma relu_write_preserves_correct_slot : forall raw cells index written,
  relu_slot_correct raw cells index -> relu_slot_correct raw
    (write_bytes cells (4*written) (encode_integer LittleEndian Store32 (relu_raw (raw written)))) index.
Proof.
  intros raw cells index written H byte Hb;destruct (Z.eq_dec index written) as [E|E].
  - subst;apply relu_encoded_write_at;exact Hb.
  - rewrite relu_store_bytes_frame;[apply H;exact Hb|];lia.
Qed.
Lemma relu_write_establishes_slot : forall raw cells index,
  relu_slot_correct raw (write_bytes cells (4*index) (encode_integer LittleEndian Store32 (relu_raw (raw index)))) index.
Proof. intros raw cells index byte Hb;apply relu_encoded_write_at;exact Hb. Qed.
Lemma relu_write_preserves_framing : forall storage raw cells index,
  0<=index<relu_count -> relu_output_framed storage cells ->
  relu_output_framed storage (write_bytes cells (4*index) (encode_integer LittleEndian Store32 (relu_raw (raw index)))).
Proof.
  intros storage raw cells index Hi Hframe address Houtside.
  rewrite relu_store_bytes_frame;[apply Hframe;exact Houtside|];destruct Houtside;lia.
Qed.
Definition relu_result_thread program raw cells thread : Prop := exists block lane stage,
  Z.of_nat block<relu_grid program /\ Z.of_nat lane<relu_threads program /\
  (stage<=relu_stage_limit program)%nat /\
  thread=single_thread (relu_context program block lane) (relu_stage_control program raw block lane stage) /\
  forall item,(item<relu_items_nat program)%nat -> (12+6*item<=stage)%nat ->
    relu_slot_correct raw cells (relu_item_index program block lane item).
Definition relu_result_state program storage raw state : Prop := exists cells,
  collective_memory state 1%nat=Some (with_cells (relu_output_allocation storage) cells) /\
  relu_output_framed storage cells /\
  Forall (relu_result_thread program raw cells) (collective_threads state).
Lemma relu_initial_result_state : forall program storage raw,
  relu_result_state program storage raw (relu_initial program storage raw).
Proof.
  intros;exists (relu_output_initial_cells storage);split;[reflexivity|];split;[intros address H;reflexivity|].
  unfold relu_initial;cbn [collective_threads];apply Forall_forall;intros thread Hin.
  apply in_map_iff in Hin as [context [E Hin]];subst thread.
  destruct (relu_contexts_member _ _ Hin) as [block [lane [E [Hb Ht]]]];subst context.
  exists block,lane,0%nat;repeat split;try assumption;try lia.
Qed.
Lemma relu_stage_store_instruction : forall program item,
  (item<relu_items_nat program)%nat ->
  nth_error (relu_instructions program) (11+6*item)%nat=
    Some (StoreInstruction 1 (relu_item_id item 4) [relu_item_id item 1]).
Proof.
  intros [block items] item Hitem;destruct block,items;
    do 8 (try (destruct item as [|item]));cbn [relu_items_nat relu_item_count program_items] in Hitem;
    try lia;reflexivity.
Qed.
Lemma relu_result_thread_write : forall program raw cells written thread,
  relu_result_thread program raw cells thread ->
  relu_result_thread program raw (write_bytes cells (4*written)
    (encode_integer LittleEndian Store32 (relu_raw (raw written)))) thread.
Proof.
  intros program raw cells written thread [block [lane [stage [Hb [Ht [Hs [Et Hresult]]]]]]].
  exists block,lane,stage;split;[exact Hb|];split;[exact Ht|];split;[exact Hs|];split;[exact Et|].
  intros item Hi Hstage;apply relu_write_preserves_correct_slot;apply Hresult;assumption.
Qed.
Lemma relu_result_thread_advance_same : forall program raw cells block lane stage,
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program -> (stage<relu_stage_limit program)%nat ->
  (forall item,(item<relu_items_nat program)%nat -> (12+6*item<=stage)%nat ->
    relu_slot_correct raw cells (relu_item_index program block lane item)) ->
  (forall item,(item<relu_items_nat program)%nat -> stage<>(11+6*item)%nat) ->
  relu_result_thread program raw cells (single_thread (relu_context program block lane)
    (relu_stage_control program raw block lane (S stage))).
Proof.
  intros program raw cells block lane stage Hb Ht Hs Hresult Hnon.
  exists block,lane,(S stage);split;[exact Hb|];split;[exact Ht|];split;[lia|];split;[reflexivity|].
  intros item Hi Hstage;apply Hresult;[exact Hi|].
  pose proof (Hnon item Hi);lia.
Qed.
Lemma relu_result_thread_advance_store : forall program raw cells block lane stage written,
  Z.of_nat block<relu_grid program -> Z.of_nat lane<relu_threads program -> (stage<relu_stage_limit program)%nat ->
  (forall item,(item<relu_items_nat program)%nat -> (12+6*item<=stage)%nat ->
    relu_slot_correct raw cells (relu_item_index program block lane item)) ->
  (written<relu_items_nat program)%nat -> stage=(11+6*written)%nat ->
  relu_result_thread program raw
    (write_bytes cells (4*relu_item_index program block lane written)
      (encode_integer LittleEndian Store32 (relu_raw (raw (relu_item_index program block lane written)))))
    (single_thread (relu_context program block lane) (relu_stage_control program raw block lane (S stage))).
Proof.
  intros program raw cells block lane stage written Hb Ht Hs Hresult Hw Estage.
  exists block,lane,(S stage);split;[exact Hb|];split;[exact Ht|];split;[lia|];split;[reflexivity|].
  intros item Hi Hstage;destruct (Nat.eq_dec item written) as [E|E].
  - subst item;apply relu_write_establishes_slot.
  - apply relu_write_preserves_correct_slot;apply Hresult;[exact Hi|];lia.
Qed.
Lemma relu_context_owner_injective : forall program block lane other_block other_lane,
  physical_access_context (relu_context program block lane)=physical_access_context (relu_context program other_block other_lane) ->
  block=other_block /\ lane=other_lane.
Proof.
  intros program block lane other_block other_lane E;rewrite !relu_context_owner in E.
  injection E;intros Et Eb;split;apply Nat2N.inj;assumption.
Qed.
Theorem relu_finished_result : forall program storage raw state,
  relu_model_state storage raw (collective_memory state) -> relu_result_state program storage raw state ->
  full_grid (relu_shape program) (collective_owners (collective_threads state)) -> collective_finished state ->
  relu_observed_result storage raw (collective_memory state).
Proof.
  intros program storage raw state Hmemory [cells [Eoutput [Hframe Hthreads]]] Hgrid Hfinished.
  apply relu_memory_complete_observed with cells;try assumption.
  intros index byte Hi Hbyte.
  destruct (relu_item_index_coverage program index Hi) as [block [lane [item [Hb [Ht [Hitem Eindex]]]]]].
  assert (Howner:In (physical_access_context (relu_context program block lane))
    (collective_owners (collective_threads state))).
  { rewrite relu_context_owner;apply (full_grid_owner_coverage (relu_shape program) (collective_owners (collective_threads state)) block lane Hgrid);
    unfold dimensions_volume;cbn [relu_shape launch_grid launch_block dim_x dim_y dim_z];rewrite !Z.mul_1_r;assumption. }
  unfold collective_owners,pool_owners in Howner;rewrite map_map in Howner.
  apply in_map_iff in Howner as [thread [Eowner Hin]].
  destruct (proj1 (Forall_forall _ _) Hthreads _ Hin) as [other_block [other_lane [stage [Hb' [Ht' [Hstage [Ethread Hresult]]]]]]].
  subst thread;cbn [single_thread collective_thread thread_context] in Eowner.
  destruct (relu_context_owner_injective _ _ _ _ _ Eowner) as [Eb Et];subst other_block other_lane.
  pose proof (proj1 (Forall_forall _ _) Hfinished _ Hin) as Hthreadfinished.
  cbn [single_thread collective_thread thread_state] in Hthreadfinished.
  destruct Hthreadfinished as [Hfinish Hwait].
  apply (proj1 (relu_stage_finished program raw block lane stage Hstage)) in Hfinish;subst stage.
  rewrite <- Eindex;apply Hresult;[exact Hitem| |exact Hbyte].
  unfold relu_stage_limit;rewrite relu_instructions_length;lia.
Qed.
Lemma relu_result_step : forall program storage raw state action next events,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  relu_state_invariant program storage raw state -> relu_result_state program storage raw state ->
  traced_action action state=Returned (next,events) -> relu_result_state program storage raw next.
Proof.
  intros program storage raw state [index|index] next events Hv Hr
    [Hsettings [Hcaps [Hpubs [Hmemory Hweak]]]] [cells [Eoutput [Hframe Hthreads]]] E.
  - destruct (traced_advance_origin _ _ _ _ E) as
      [thread [after [after_memory [observation [Et [Es [Eo [En Ee]]]]]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
      [block [lane [stage [Hb [Ht [Hstage [Ethread Hresult]]]]]]];subst thread.
    rewrite Hsettings,Hcaps in Es.
    assert (Hactive:(stage<relu_stage_limit program)%nat).
    { assert (Hnot:stage<>relu_stage_limit program) by
        (intro Ef;eapply relu_finished_step_impossible;[exact Hb|exact Ht|exact Ef|exact Es]);lia. }
    rewrite relu_collective_step with (storage:=storage) in Es by assumption;
      inversion Es;subst after after_memory.
    destruct (nth_error (relu_instructions program) stage) as [instruction|] eqn:Einstruction.
    + destruct instruction;try (
        assert (Hnon:forall item,(item<relu_items_nat program)%nat -> stage<>(11+6*item)%nat) by
          (intros item Hi Estore;subst stage;rewrite relu_stage_store_instruction in Einstruction by exact Hi;discriminate);
        rewrite (relu_stage_nonstore_memory program raw block lane stage (collective_memory state) Hnon) in En;
        rewrite En;exists cells;split;[exact Eoutput|];split;[exact Hframe|];
        apply relu_replace_invariant;[exact Hthreads|];
        apply relu_result_thread_advance_same;assumption).
      destruct (relu_stage_store_classification _ _ _ _ _ Einstruction) as [written [Hw Estage]].
      rewrite (relu_stage_store_memory program raw block lane stage (collective_memory state) written Hw Estage) in En.
      rewrite En;exists (write_bytes cells (4*relu_item_index program block lane written)
        (encode_integer LittleEndian Store32 (relu_raw (raw (relu_item_index program block lane written))))).
      split.
      * apply relu_store_cells;exact Eoutput.
      * split;[apply relu_write_preserves_framing;[eapply relu_item_index_bounds;eassumption|exact Hframe]|].
        apply relu_replace_invariant.
        -- eapply Forall_impl;[|exact Hthreads];intros old Hold;apply relu_result_thread_write;exact Hold.
        -- apply relu_result_thread_advance_store;assumption.
    + assert (Hnon:forall item,(item<relu_items_nat program)%nat -> stage<>(11+6*item)%nat).
      { intros item Hi Estore;subst stage;rewrite relu_stage_store_instruction in Einstruction by exact Hi;discriminate. }
      rewrite (relu_stage_nonstore_memory program raw block lane stage (collective_memory state) Hnon) in En.
      rewrite En;exists cells;split;[exact Eoutput|];split;[exact Hframe|].
      apply relu_replace_invariant;[exact Hthreads|];apply relu_result_thread_advance_same;assumption.
  - destruct (traced_release_origin _ _ _ _ E) as [thread [wait [Et [Ew Hrest]]]].
    destruct (proj1 (Forall_forall _ _) Hthreads _ (nth_error_In _ _ Et)) as
      [block [lane [stage [Hb [Ht [Hstage [Ethread Hresult]]]]]]];subst thread;discriminate.
Qed.
Theorem relu_reachable_result_state : forall program storage raw state,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  reachable_collective (relu_initial program storage raw) state -> relu_result_state program storage raw state.
Proof.
  intros program storage raw state Hv Hr Hreach;induction Hreach.
  - apply relu_initial_result_state.
  - eapply relu_result_step;[exact Hv|exact Hr| |exact IHHreach|exact H].
    eapply relu_reachable_invariant;eassumption.
Qed.
Theorem relu_reachable_finished_result : forall program storage raw state,
  relu_storage_header_valid storage -> relu_raw_input_valid raw ->
  reachable_collective (relu_initial program storage raw) state -> collective_finished state ->
  relu_observed_result storage raw (collective_memory state).
Proof.
  intros program storage raw state Hv Hr Hreach Hfinished.
  pose proof (relu_reachable_invariant _ _ _ _ Hv Hr Hreach) as Hstate.
  destruct Hstate as [Hsettings [Hcaps [Hpubs [Hmemory Hthreads]]]].
  eapply relu_finished_result;[exact Hmemory|eapply relu_reachable_result_state;eassumption| |exact Hfinished].
  pose proof (reachable_preserves_full_launch _ _ (relu_initial_complete program storage raw) Hreach) as Hcomplete.
  destruct Hcomplete as [Hvalid Hgrid];rewrite Hsettings in Hgrid;exact Hgrid.
Qed.
