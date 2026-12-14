(** Whole-caller byte equivalence of the three canonical serial kernels outside the pooled workspace. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Sorting.Permutation ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding RuntimeMemory
  RuntimeTypes Scalar StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref MemoryEquivalence.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileRuns.
From Kcert.Analyses.samefusion Require Import OrderedPoolConsumerTransport OrderedPoolSourceFold
  OrderedPoolTapTrace OrderedPoolTapValues SameIndexMemory OrderedPoolCallerAddresses
  OrderedPoolCanonical65 OrderedPoolWindowExecution65 OrderedPoolChannelExecution65.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldKernelBytes WarpFoldSourceEvents WarpFoldWrites
  WarpFoldSyntax.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradTemplate.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixCorrespondence.
Import ListNotations.
Open Scope nat_scope.

Lemma opc65_finish_word_memory cfg context first second accumulation :
  opc65_finish_word cfg context first accumulation = opc65_finish_word cfg context second accumulation.
Proof.
  assert (ReadFree : forall code,
    Forall (fun instruction => match instruction with WbLoad _ _ => False | _ => True end) code ->
    forall inputs values, wb_eval_from cfg context first inputs values code =
      wb_eval_from cfg context second inputs values code).
  { intros code Reads; induction Reads as [|instruction rest Read Next IH]; intros inputs values;
      [reflexivity|].
    destruct instruction; [apply IH|apply IH|contradiction]. }
  unfold opc65_finish_word, wb_eval.
  now rewrite (ReadFree opc_average_sigmoid_program ltac:(repeat constructor)).
Qed.

Lemma opc65_pool_word_frame cfg context first second input bias row position :
  (0 <= row < 8192)%Z -> (0 <= position < 9025)%Z ->
  allocation_agree first second (view_allocation input) ->
  allocation_agree first second (view_allocation bias) ->
  opc65_pool_word cfg context first input bias row position =
    opc65_pool_word cfg context second input bias row position.
Proof.
  intros Row Position Input Bias.
  unfold opc65_pool_word.
  rewrite (opc65_finish_word_memory cfg context first second).
  assert (SameBias : wb_load_total cfg context first (FloatingMemrefBinding Binary32 bias)
    (opc_index_word (row mod 64)%Z) =
    wb_load_total cfg context second (FloatingMemrefBinding Binary32 bias) (opc_index_word (row mod 64)%Z)).
  { cbn [wb_load_total opc_index_word]; unfold tc_load_word.
    now rewrite (runtime_load_agree Index64 cfg (execution_access_context context) first second
      (FloatingMemrefBinding Binary32 bias) bias _ eq_refl Bias). }
  rewrite SameBias.
  rewrite (opc65_serial_accumulation_frame cfg context first second input) by (try exact Input; lia).
  reflexivity.
Qed.

Definition opc65_pool_address (row position : Z) := [Bits Index (row*9025+position)%Z].

Definition opc65_pool_store cfg context input bias original event :=
  (opc65_pool_address (wf_event_row event) (wf_event_column event),
   opc65_pool_word cfg context original input bias (wf_event_row event) (wf_event_column event)).

Theorem opc65_pool_event_trace cfg context root input bias pooled original current final events :
  check_execution_context Index64 context = Returned tt ->
  root 0 = Some (FloatingMemrefBinding Binary32 input) ->
  root 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  root 2 = Some (FloatingMemrefBinding Binary32 pooled) ->
  opc65_source_literals opc65_pool_syntax root ->
  view_allocation input <> view_allocation pooled ->
  view_allocation bias <> view_allocation pooled ->
  byte_memory_equiv_outside (view_allocation pooled) current original ->
  wf_chain opc65_pool_syntax cfg context current events final ->
  Forall (wf_event_capture opc65_pool_syntax context root) events ->
  Forall (fun event => (0 <= wf_event_row event < 8192)%Z /\ (0 <= wf_event_column event < 9025)%Z) events ->
  (Forall (fun event => eval_runtime_memref_store Index64 cfg (execution_access_context context)
    (wf_event_before event) (FloatingMemrefBinding Binary32 pooled)
    (fst (opc65_pool_store cfg context input bias original event))
    (snd (opc65_pool_store cfg context input bias original event)) = Returned (wf_event_after event)) events) /\
  byte_memory_equiv_outside (view_allocation pooled) final original.
Proof.
  intros Context Input Bias Pool Literals InputApart BiasApart Frame Chain.
  induction Chain as [memory|event rest last Run Chain IH]; intros Captures Bounds.
  - split; [constructor|exact Frame].
  - inversion Captures as [|? ? Capture FollowingCapture]; subst.
    inversion Bounds as [|? ? [Row Position] FollowingBounds]; subst.
    pose proof (opc65_materialized_event_publication cfg context root event input bias pooled
      Context Row Position Input Bias Pool Literals Capture Run) as Store.
    rewrite (opc65_pool_word_frame cfg context (wf_event_before event) original input bias
       (wf_event_row event) (wf_event_column event) Row Position (Frame _ InputApart) (Frame _ BiasApart)) in Store.
    assert (After : byte_memory_equiv_outside (view_allocation pooled) (wf_event_after event) original).
    { intros id Apart.
      unfold allocation_agree.
      rewrite (runtime_store_other Index64 cfg (execution_access_context context) (wf_event_before event)
        (FloatingMemrefBinding Binary32 pooled) pooled _ _ (wf_event_after event) id eq_refl Store Apart).
      exact (Frame id Apart). }
    destruct (IH After FollowingCapture FollowingBounds) as [Tail End].
    split; [constructor; [exact Store|exact Tail]|exact End].
Qed.

Theorem opc_compact_pool_publication cfg context view binding stores original final active word :
  runtime_view_layout binding = Some view ->
  view_element view = Store32 -> view_offset view = 0%Z -> view_strides view = [1%Z] ->
  opc_writes Index64 cfg (execution_access_context context) binding stores original = Returned final ->
  map fst stores = map (fun index => [Bits Index (Z.of_nat index)]) (seq 0 active) ->
  Forall (fun store => exists offset, resolve_memref_access Index64 view (fst store) = Returned offset) stores ->
  Forall (fun store => exists index, fst store = [Bits Index index] /\ snd store = word index) stores ->
  opc_pool_publication Index64 cfg (execution_access_context context) final view binding
    (fun index => [Bits Index index]) (fun index =>
      if ((0 <=? index) && (index <? Z.of_nat active))%Z then Returned (word index) else Exhausted).
Proof.
  intros View Element Offset Stride Run Indices Locations Values.
  eapply opc_pool_trace_publishes; [exact View|exact Run|].
  intros index stored Word.
  destruct ((0 <=? index) && (index <? Z.of_nat active))%Z eqn:Range; try discriminate.
  injection Word as <-.
  apply Bool.andb_true_iff in Range as [Low High]; apply Z.leb_le in Low; apply Z.ltb_lt in High.
  assert (Member : In [Bits Index index] (map fst stores)).
  { rewrite Indices; apply in_map_iff; exists (Z.to_nat index).
    split; [now rewrite Z2Nat.id|apply in_seq; lia]. }
  apply in_map_iff in Member as [[address selected] [Address Member]]; cbn [fst] in Address; subst address.
  pose proof (proj1 (Forall_forall _ _) Values _ Member) as [key [Key Value]].
  cbn [fst snd] in Key,Value; injection Key as <-; subst selected.
  pose proof (proj1 (Forall_forall _ _) Locations _ Member) as [offset Resolved].
  apply in_split in Member as [prefix [later Split]].
  exists prefix,later; split; [exact Split|].
  assert (Unique : NoDup (map fst stores)).
  { rewrite Indices; apply gt_nodup_map_injective.
    - intros a b Eq; injection Eq as Eq; lia.
    - apply seq_NoDup. }
  rewrite Split,map_app in Unique; cbn [map] in Unique.
  apply NoDup_remove_2 in Unique.
  apply Forall_forall; intros store Later.
  assert (AddressDifferent : fst store <> [Bits Index index]).
  { intros Same; apply Unique, in_or_app; right; rewrite <- Same; exact (in_map fst later store Later). }
  assert (Source : In store stores) by (rewrite Split; apply in_or_app; right; now right).
  destruct (proj1 (Forall_forall _ _) Locations _ Source) as [other ResolvedOther].
  destruct (proj1 (Forall_forall _ _) Values _ Source) as [other_index [OtherAddr _]].
  rewrite OtherAddr in ResolvedOther |- *.
  eapply opc_compact_distinct_cell; try eassumption.
  intros ->; contradiction.
Qed.

Theorem opc_kernel_events cfg context syntax env fuel initial values final rows :
  check_execution_context Index64 context = Returned tt ->
  tc_root_constantsb (wf_root syntax) = true ->
  forallb pure_prefix_instruction (wf_root syntax) = true ->
  forallb pure_prefix_instruction (wf_row_prefix syntax) = true ->
  tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0 = true ->
  tc_constant_is (wf_root syntax) (wf_one syntax) Index 1 = true ->
  tc_constant_is (wf_root syntax) (wf_columns syntax) Index 9025 = true ->
  env (wf_rows syntax) = Some (opc_index_word rows) -> (0 <= rows <= 8192)%Z ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env initial
    = Returned (values,final) ->
  values=[] /\ exists root events,
  (forall id word, env id = Some word -> root id = Some word) /\
  opc65_source_literals syntax root /\
  wf_chain syntax cfg context initial events final /\
  Forall (wf_event_capture syntax context root) events /\
  Forall (fun event => (0 <= wf_event_row event < rows)%Z /\ (0 <= wf_event_column event < 9025)%Z) events /\
  map (wf_event_output 9025) events = seq 0 (Z.to_nat rows*9025).
Proof.
  intros Context Constants RootPure RowPure Zero One Columns Rows Bound Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context RootPure Run)
    as (remaining & root & Root & Tail).
  assert (Literals : opc65_source_literals syntax root).
  { split.
    - intros id word Known Range; eapply opc_checked_index_literal; eassumption.
    - intros id word Known; eapply opc_checked_float_literal; eassumption. }
  pose proof (pure_prefix_preserves_existing _ _ _ _ _ Root) as Keep.
  destruct Literals as [Int Float].
  destruct (wf_kernel_tail_events syntax cfg context root remaining initial values final rows 9025
    Context RowPure
    ltac:(apply Int;[exact Zero|lia]) ltac:(apply Int;[exact One|lia])
    (Keep _ _ Rows) ltac:(change (0 <= rows < 9223372036854775808)%Z;lia)
    ltac:(apply Int;[exact Columns|lia]) ltac:(vm_compute;split;congruence)
    Tail) as [Returned [events [Chain [Capture Coordinates]]]].
  split; [exact Returned|]; exists root,events.
  split; [exact Keep|]; split; [now split|]; split; [exact Chain|]; split; [exact Capture|]; split.
  - eapply wf_event_bounds; [lia|lia|exact Coordinates].
  - exact (wf_coordinates_complete events rows 9025 ltac:(lia) ltac:(lia) Coordinates).
Qed.

Definition opc_event_cell columns event := (wf_event_row event*columns+wf_event_column event)%Z.

Lemma opc_compact_coordinates row position :
  (0 <= position < 9025)%Z ->
  ((row*9025+position)/9025= row /\ (row*9025+position) mod 9025=position)%Z.
Proof.
  intros Position; split.
  - symmetry; apply Z.div_unique with (r:=position); lia.
  - symmetry; apply Z.mod_unique with (q:=row); lia.
Qed.

Theorem opc_compact_kernel_writes cfg context syntax root output view initial canonical final events rows reference :
  runtime_view_layout output = Some view -> view_element view=Store32 -> view_offset view=0%Z ->
  view_strides view=[1%Z] ->
  byte_memory_equiv_outside (view_allocation view) initial canonical ->
  wf_chain syntax cfg context initial events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event => (0 <= wf_event_row event < rows)%Z /\ (0 <= wf_event_column event < 9025)%Z) events ->
  (forall event,
    wf_event_capture syntax context root event -> wf_event_exec syntax cfg context event ->
    (0 <= wf_event_row event < rows)%Z -> (0 <= wf_event_column event < 9025)%Z ->
    byte_memory_equiv_outside (view_allocation view) (wf_event_before event) canonical ->
    eval_runtime_memref_store Index64 cfg (execution_access_context context)
      (wf_event_before event) output [Bits Index (opc_event_cell 9025 event)]
      (reference (wf_event_row event) (wf_event_column event))
      = Returned (wf_event_after event)) ->
  Forall (wf_event_write (view_allocation view) 9025
    (fun index => let i:=Z.of_nat index in
      opc_store_payload cfg output (reference (i/9025)%Z (i mod 9025)%Z))) events.
Proof.
  intros Layout Width Offset Strides Frame Chain.
  revert Frame.
  induction Chain as [memory|event rest last Execute Following IH];
    intros Frame Capture Bounds Publish; [constructor|].
  inversion Capture as [|? ? Cap RestCaptures]; subst.
  inversion Bounds as [|? ? [Row Position] RestBounds]; subst.
  pose proof (Publish event Cap Execute Row Position Frame) as Store.
  assert (After : byte_memory_equiv_outside (view_allocation view) (wf_event_after event) canonical).
  { intros id Other; unfold allocation_agree.
    rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Layout Store Other).
    exact (Frame id Other). }
  constructor; [|exact (IH After RestCaptures RestBounds Publish)].
  eapply opc_compact_event_publication with (binding:=output) (word:=reference (wf_event_row event) (wf_event_column event));
    try eassumption; [lia|].
  unfold wf_event_output; rewrite Z2Nat.id by lia.
  destruct (opc_compact_coordinates (wf_event_row event) (wf_event_column event) Position) as [R C].
  now rewrite R,C.
Qed.

Definition opc65_dense_view view :=
  view_element view=Store32 /\ view_offset view=0%Z /\ view_strides view=[1%Z].

Definition opc65_dense_pool_word cfg context original input bias index :=
  opc65_pool_word cfg context original input bias (index/9025)%Z (index mod 9025)%Z.

Definition opc65_pool_word_at cfg context original input bias images index :=
  if ((0 <=? index) && (index <? Z.of_nat (Z.to_nat (64*images) * 9025)))%Z
  then Returned (opc65_dense_pool_word cfg context original input bias index)
  else Exhausted.

Theorem opc65_producer_publication cfg context env initial final values fuel input bias pooled images :
  check_execution_context Index64 context = Returned tt ->
  (0 <= images <= 128)%Z -> opc65_dense_view pooled ->
  view_allocation input <> view_allocation pooled -> view_allocation bias <> view_allocation pooled ->
  env 0 = Some (FloatingMemrefBinding Binary32 input) -> env 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  env 2 = Some (FloatingMemrefBinding Binary32 pooled) -> env 3 = Some (opc_index_word (64*images)%Z) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit []
    (wf_kernel opc65_pool_syntax) env initial = Returned (values,final) ->
  opc_pool_publication Index64 cfg (execution_access_context context) final pooled
    (FloatingMemrefBinding Binary32 pooled) (fun index=>[Bits Index index])
    (opc65_pool_word_at cfg context initial input bias images) /\
  byte_memory_equiv_outside (view_allocation pooled) final initial.
Proof.
  intros Context Images [Width [Offset Stride]] InputApart BiasApart Input Bias Pool Rows Run.
  destruct (opc_kernel_events cfg context opc65_pool_syntax env fuel initial values final (64*images)%Z Context
    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Rows ltac:(lia) Run)
    as (_ & root & events & RootKeep & Literals & Chain & Captures & Coordinates & Cover).
  assert (Bounds : Forall (fun event => (0 <= wf_event_row event < 8192)%Z /\ (0 <= wf_event_column event < 9025)%Z) events).
  { apply Forall_forall; intros event Member.
    destruct (proj1 (Forall_forall _ _) Coordinates _ Member); lia. }
  destruct (opc65_pool_event_trace cfg context root input bias pooled initial initial final events Context
    (RootKeep _ _ Input) (RootKeep _ _ Bias) (RootKeep _ _ Pool) Literals InputApart BiasApart
    ltac:(intros id _;apply allocation_agree_refl) Chain Captures Bounds) as [Stores Frame].
  split; [|exact Frame].
  unfold opc65_pool_word_at.
  let f := constr:(opc65_pool_store cfg context input bias initial) in
  eapply (opc_compact_pool_publication cfg context pooled (FloatingMemrefBinding Binary32 pooled)
    (map f events) initial final (Z.to_nat (64*images)*9025) (opc65_dense_pool_word cfg context initial input bias));
    try eassumption; [reflexivity| | | |].
  - eapply opc_actual_pool_store_trace; [exact Chain|].
    apply Forall_forall; intros event Member.
    exists (fst (opc65_pool_store cfg context input bias initial event)),(snd (opc65_pool_store cfg context input bias initial event)).
    split; [destruct (opc65_pool_store cfg context input bias initial event);reflexivity|].
    exact (proj1 (Forall_forall _ _) Stores _ Member).
  - rewrite <- Cover,!map_map.
    apply map_ext_in; intros event Member.
    destruct (proj1 (Forall_forall _ _) Bounds _ Member) as [Row Position].
    unfold opc65_pool_store,opc65_pool_address,wf_event_output; cbn [fst]; now rewrite Z2Nat.id by lia.
  - apply Forall_forall; intros pair Member.
    apply in_map_iff in Member as [event [<- Member]].
    pose proof (proj1 (Forall_forall _ _) Stores event Member) as Store.
    destruct (runtime_store_effect Index64 cfg (execution_access_context context) (wf_event_before event) (FloatingMemrefBinding Binary32 pooled) pooled _ _ _ eq_refl Store)
      as (offset & buffer & ty & bits & Location & _).
    now exists offset.
  - apply Forall_forall; intros pair Member.
    apply in_map_iff in Member as [event [<- Member]].
    destruct (proj1 (Forall_forall _ _) Bounds _ Member) as [Row Position].
    exists (opc_event_cell 9025 event); split; [reflexivity|].
    destruct (opc_compact_coordinates (wf_event_row event) (wf_event_column event) Position) as [R C].
    unfold opc65_pool_store,opc_event_cell,opc65_dense_pool_word; cbn [snd]; now rewrite R,C.
Qed.

Lemma opc65_channel_fold_frame cfg context first second input bias image position count :
  (0 <= image < 128)%Z -> (0 <= position < 9025)%Z -> count <= 64 ->
  allocation_agree first second (view_allocation input) -> allocation_agree first second (view_allocation bias) ->
  opc65_channel_fold cfg context first input bias image position count =
  opc65_channel_fold cfg context second input bias image position count.
Proof.
  intros Image Position Bound Input Bias; induction count as [|c IH]; [reflexivity|].
  cbn [opc65_channel_fold]; rewrite IH by lia.
  rewrite (opc65_pool_word_frame cfg context first second input bias) by (assumption || lia).
  reflexivity.
Qed.

Theorem opc65_canonical_kernel_pair cfg context input bias pooled out
    envA envB envF fuelA fuelB fuelF initial completed_pool after_pool finalB finalF images out_allocation :
  check_execution_context Index64 context = Returned tt ->
  (0 <= images <= 128)%Z ->
  opc65_dense_view pooled -> opc65_dense_view out ->
  view_allocation input <> view_allocation pooled ->
  view_allocation bias <> view_allocation pooled ->
  view_allocation out <> view_allocation pooled ->
  view_allocation input <> view_allocation out ->
  view_allocation bias <> view_allocation out ->
  initial (view_allocation out) = Some out_allocation ->
  envA 0 = Some (FloatingMemrefBinding Binary32 input) ->
  envA 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  envA 2 = Some (FloatingMemrefBinding Binary32 pooled) ->
  envA 3 = Some (opc_index_word (64*images)%Z) ->
  envB 0 = Some (FloatingMemrefBinding Binary32 pooled) ->
  envB 1 = Some (FloatingMemrefBinding Binary32 out) -> envB 2 = Some (opc_index_word images) ->
  envF 0 = Some (FloatingMemrefBinding Binary32 input) -> envF 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  envF 3 = Some (FloatingMemrefBinding Binary32 out) -> envF 4 = Some (opc_index_word images) ->
  eval_region_in_context fuelA Index64 cfg context ReturnExit [] (wf_kernel opc65_pool_syntax) envA initial
    = Returned ([],completed_pool) ->
  byte_memory_equiv after_pool completed_pool ->
  eval_region_in_context fuelB Index64 cfg context ReturnExit [] (wf_kernel opc65_channels_syntax) envB after_pool
    = Returned ([],finalB) ->
  eval_region_in_context fuelF Index64 cfg context ReturnExit [] (wf_kernel opc65_fused_syntax) envF initial
    = Returned ([],finalF) ->
  byte_memory_equiv_outside (view_allocation pooled) finalB finalF.
Proof.
  intros Context Images DensePool [Width [Offset Stride]] InputPool BiasPool OutPool InputOut BiasOut Present
    InputA BiasA PoolA RowsA PoolB OutB RowsB InputF BiasF OutF RowsF RunA Refresh RunB RunF.
  destruct (opc65_producer_publication cfg context envA initial completed_pool [] fuelA input bias pooled images
    Context Images DensePool InputPool BiasPool InputA BiasA PoolA RowsA RunA) as [Published FramePool].
  destruct (opc_kernel_events cfg context opc65_channels_syntax envB fuelB after_pool [] finalB images
    Context eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl RowsB ltac:(lia) RunB)
    as (_ & rootB & eventsB & KeepB & LiteralsB & ChainB & CaptureB & BoundsB & CoverB).
  destruct (opc_kernel_events cfg context opc65_fused_syntax envF fuelF initial [] finalF images
    Context eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl RowsF ltac:(lia) RunF)
    as (_ & rootF & eventsF & KeepF & LiteralsF & ChainF & CaptureF & BoundsF & CoverF).
  set (reference := fun image position => opc65_channel_fold cfg context initial input bias image position 64).
  assert (FrameStart : byte_memory_equiv_outside (view_allocation pooled) after_pool initial).
  { intros id Other; eapply allocation_agree_trans; [exact (Refresh id)|now apply FramePool]. }
  assert (WritesB : Forall (wf_event_write (view_allocation out) 9025
    (fun index => let i:=Z.of_nat index in opc_store_payload cfg (FloatingMemrefBinding Binary32 out)
      (reference (i/9025)%Z (i mod 9025)%Z))) eventsB).
  { eapply (opc_compact_kernel_writes cfg context opc65_channels_syntax rootB (FloatingMemrefBinding Binary32 out)
      out after_pool after_pool finalB eventsB images reference); try eassumption; try reflexivity.
    - intros id _; apply allocation_agree_refl.
    - intros event Capture Run Row Position EventFrame.
      unfold opc_event_cell,reference.
      refine (opc65_channels_event_publication cfg context rootB event pooled out initial input bias
        Context ltac:(lia) Position (KeepB _ _ PoolB) (KeepB _ _ OutB) LiteralsB Capture Run _).
      intros channel observed Channel Load.
      set (index := ((wf_event_row event*64+channel)*9025+wf_event_column event)%Z) in *.
      assert (Agree : allocation_agree (wf_event_before event) completed_pool (view_allocation pooled)).
      { eapply allocation_agree_trans; [apply EventFrame;congruence|exact (Refresh _)]. }
      rewrite (runtime_load_agree Index64 cfg (execution_access_context context) (wf_event_before event) completed_pool
        (FloatingMemrefBinding Binary32 pooled) pooled _ eq_refl Agree) in Load.
      eapply (opc_publication_load_word _ _ _ _ _ _ _ _ index); try eassumption.
      unfold opc65_pool_word_at.
      assert (Range : ((0 <=? index) && (index <? Z.of_nat (Z.to_nat (64*images)*9025)))%Z = true).
      { apply andb_true_iff; split.
        - apply Z.leb_le; unfold index; lia.
        - apply Z.ltb_lt; unfold index; rewrite Nat2Z.inj_mul,Z2Nat.id by lia.
          change ((wf_event_row event*64+channel)*9025+wf_event_column event < (64*images)*9025)%Z.
          lia. }
      rewrite Range; unfold opc65_dense_pool_word,index.
      destruct (opc_compact_coordinates (wf_event_row event*64+channel)%Z (wf_event_column event) Position) as [R C].
      now rewrite R,C. }
  assert (WritesF : Forall (wf_event_write (view_allocation out) 9025
    (fun index => let i:=Z.of_nat index in opc_store_payload cfg (FloatingMemrefBinding Binary32 out)
      (reference (i/9025)%Z (i mod 9025)%Z))) eventsF).
  { eapply (opc_compact_kernel_writes cfg context opc65_fused_syntax rootF (FloatingMemrefBinding Binary32 out)
      out initial initial finalF eventsF images reference); try eassumption; try reflexivity.
    - intros id _; apply allocation_agree_refl.
    - intros event Capture Run Row Position EventFrame.
      unfold reference.
      rewrite <- (opc65_channel_fold_frame cfg context (wf_event_before event) initial input bias (wf_event_row event) (wf_event_column event) 64
        ltac:(lia) Position (Nat.le_refl 64) (EventFrame _ InputOut) (EventFrame _ BiasOut)).
      exact (opc65_fused_event_publication cfg context rootF event input bias out Context ltac:(lia) Position
        (KeepF _ _ InputF) (KeepF _ _ BiasF) (KeepF _ _ OutF) LiteralsF Capture Run). }
  assert (OutStart : exists allocation, after_pool (view_allocation out) = Some allocation).
  { pose proof (FrameStart _ OutPool) as Agree; unfold allocation_agree in Agree.
    rewrite Present in Agree. destruct (after_pool (view_allocation out)); [eauto|contradiction]. }
  destruct OutStart as [staged_out Staged].
  eapply opc_paired_kernel_frame with
    (source_syntax:=opc65_channels_syntax) (fused_syntax:=opc65_fused_syntax)
    (columns:=9025%Z) (active:=Z.to_nat images * 9025)
    (source_allocation:=staged_out) (fused_allocation:=out_allocation);
    try eassumption; try now rewrite CoverB || now rewrite CoverF.
  intros; apply opc_store_payload_length.
Qed.
