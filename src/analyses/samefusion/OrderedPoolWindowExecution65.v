(** The serial and inlined sixteen-tap window execute the same ordered FP32 operations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding RuntimeMemory
  RuntimeTypes RuntimeStructured Scalar ScalarSemantics StructuredIR ScalarOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref ByteEncoding.
From Kcert.Analyses.execution Require Import StructuredBindingFrame IterationFootprints.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue
  SubgroupSourceCaptures.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.samefusion Require Import OrderedPoolTapTrace OrderedPoolTapValues
  OrderedPoolSourceFold SameIndexTransport OrderedPoolConsumerTransport OrderedPoolCallerAddresses
  SameIndexMemory OrderedPoolCanonical65.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourcePrefix.
From Kcert.Analyses.warpfold Require Import WarpFoldBindings WarpFoldSyntax WarpFoldSourceEvents
  WarpFoldWrites.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradKernel WinogradTemplate.
Import ListNotations.
Open Scope nat_scope.

Lemma opc_checked_index_literal context root incoming local id word :
  check_execution_context Index64 context = Returned tt ->
  tc_root_constantsb root = true ->
  eval_pure_prefix Index64 context root incoming = Returned local ->
  tc_constant_is root id Index word = true -> (0 <= word < 2^63)%Z ->
  local id = Some (opc_index_word word).
Proof.
  intros Context Constants Root Literal Bounds; unfold tc_constant_is in Literal.
  destruct (tc_root_constant root id Index) as [found|] eqn:Found; try discriminate.
  apply Z.eqb_eq in Literal; subst found.
  destruct (tc_root_constant_member _ _ _ _ Constants Found) as [instruction [Member Binding]].
  rewrite opc_index64_small in Binding by exact Bounds.
  exact (tc_root_prefix context root incoming local Context Constants Root instruction id _ Member Binding).
Qed.

Lemma opc_checked_float_literal context root incoming local id word :
  check_execution_context Index64 context = Returned tt ->
  tc_root_constantsb root = true ->
  eval_pure_prefix Index64 context root incoming = Returned local ->
  wg_root_float root id word = true ->
  local id = Some (FloatingBinding (FloatBits Binary32 word)).
Proof.
  intros Context Constants Root Literal.
  destruct (wg_root_float_member _ _ _ Literal) as [instruction [Member Binding]].
  exact (tc_root_prefix context root incoming local Context Constants Root instruction id _ Member Binding).
Qed.

Theorem opc65_materialized_window_instruction root cfg context fuel parent memory local final
    zero one count induction carry seed_id sum_id position_id pool_width window_width height_step width_step plane_width
    row_id view_id bias_id results body position row view bias seed :
  let ids := [position_id;pool_width;induction;window_width;height_step;width_step;plane_width;row_id;view_id;bias_id;carry] in
  check_execution_context Index64 context = Returned tt ->
  opc_tap_trace_check root 382 false ids results body = true ->
  parent zero = Some (opc_index_word 0) -> parent one = Some (opc_index_word 1) ->
  parent count = Some (opc_index_word 16) -> parent seed_id = Some seed ->
  parent position_id = Some (opc_index_word position) -> parent pool_width = Some (opc_index_word 95) ->
  parent window_width = Some (opc_index_word 4) -> parent height_step = Some (opc_index_word 4) ->
  parent width_step = Some (opc_index_word 4) -> parent plane_width = Some (opc_index_word 382) ->
  parent row_id = Some (opc_index_word row) -> parent view_id = Some view -> parent bias_id = Some bias ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction zero count one induction [carry] [seed_id] [sum_id] [FloatingType Binary32]
       (fold_right RegionDo (RegionEnd YieldExit [nth 13 results 0]) body)) parent memory = Returned (local,final) ->
  local sum_id = Some (opc65_serial_accumulation cfg context memory view bias seed row position 16) /\ final = memory.
Proof.
  intros ids Context Check Zero One Count Seed Position PoolWidth WindowWidth HeightStep WidthStep Width Row View Bias Run.
  set (body_region := fold_right RegionDo (RegionEnd YieldExit [nth 13 results 0]) body).
  assert (Bounds : subgroup_source_bounds Index64 parent zero count one = Returned (0%Z,16%Z)).
  { apply subgroup_source_bounds_known; [exact Zero|exact Count|exact One|].
    change (0 <= 16 < 9223372036854775808)%Z; lia. }
  assert (Start : lookup_bindings parent [seed_id] = Returned [seed])
    by (cbn [lookup_bindings]; now rewrite Seed).
  destruct (subgroup_source_unit_for_run Index64 cfg context fuel parent memory zero count one
    induction [carry] [seed_id] [sum_id] [FloatingType Binary32] [seed] body_region 0%Z 16%Z local final
    Bounds Start Run) as [out [Loop Bind]].
  unfold run_runtime_for in Loop.
  assert (Step : forall lane word initial values after, lane < 16 ->
    bind_execution (bind_runtime_values parent [induction;carry]
      [ScalarBinding (make_bits Index64 Index (Z.of_nat lane));word])
      (fun environment => eval_region_in_context fuel Index64 cfg context YieldExit
        [FloatingType Binary32] body_region environment initial) = Returned (values,after) ->
    values = [opc65_ordered_bias_add word
      (wb_load_total cfg context initial view (opc65_serial_index cfg context initial row position lane)) bias] /\ after = initial).
  { intros lane word initial values after Lane Execute.
    rewrite opc_index64_small in Execute by lia.
    change (bind_execution (bind_runtime_values parent [induction;carry]
      [opc_index_word (Z.of_nat lane);word])
      (fun environment => eval_region_in_context fuel Index64 cfg context YieldExit
        [FloatingType Binary32] body_region environment initial) = Returned (values,after)) in Execute.
    destruct (bind_runtime_values parent [induction;carry] [opc_index_word (Z.of_nat lane);word])
      as [entered| | | |] eqn:Enter; cbn [bind_execution] in Execute; try discriminate.
    assert (Keep : forall id value, parent id = Some value -> entered id = Some value).
    { intros id value Known; eapply bind_runtime_values_preserves_existing; [exact Enter|exact Known]. }
    assert (Induction : entered induction = Some (opc_index_word (Z.of_nat lane)))
      by (eapply (warp_fold_bind_lookup _ _ _ _ Enter 0); reflexivity).
    assert (Carry : entered carry = Some word)
      by (eapply (warp_fold_bind_lookup _ _ _ _ Enter 1); reflexivity).
    eapply (opc65_serial_region_carry root ids results body cfg context fuel entered initial after
      position lane row view bias word values); [exact Context|exact Check| |exact Execute].
    unfold ids; intros k K; cbn [length] in K.
    do 11 (destruct k as [|k]; [cbn [opc65_serial_tap_inputs opc65_serial_address_inputs map app nth]; first [assumption|apply Keep; assumption]|]); lia. }
  destruct (opc65_serial_loop_carry cfg context position row view bias seed _ fuel 0 out memory final
    (Nat.le_0_l 16) Step Loop) as [-> ->].
  split; [eapply (warp_fold_bind_lookup _ _ _ _ Bind 0); reflexivity|reflexivity].
Qed.

Definition opc65_finish_word cfg context memory accumulation :=
  nth 7 (wb_eval cfg context memory
    (accumulation::map (fun raw => FloatingBinding (FloatBits Binary32 raw)) opc_pool_constants)
    opc_average_sigmoid_program) wb_default.

Lemma opc65_finish_scope cfg context memory fuel env body results remaining local final
    sum divisor zero one minus_one accumulation :
  check_execution_context Index64 context = Returned tt ->
  opc_finish_check [sum;divisor;zero;one;minus_one] results body = true ->
  env sum = Some accumulation ->
  env divisor = Some (FloatingBinding (FloatBits Binary32 1098907648)) ->
  env zero = Some (FloatingBinding (FloatBits Binary32 0)) ->
  env one = Some (FloatingBinding (FloatBits Binary32 1065353216)) ->
  env minus_one = Some (FloatingBinding (FloatBits Binary32 3212836864)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory = Returned (remaining,(local,final)) ->
  local (nth 7 results 0) = Some (opc65_finish_word cfg context memory accumulation) /\ final = memory.
Proof.
  intros Context Check Sum Divisor Zero One Minus Run.
  unfold opc65_finish_word.
  destruct (opc_finish_semantics cfg context [sum;divisor;zero;one;minus_one]
    (accumulation::map (fun raw => FloatingBinding (FloatBits Binary32 raw)) opc_pool_constants)
    results body fuel env memory memory local remaining final Context eq_refl Check
    ltac:(intros k Bound; cbn [length] in Bound;
      do 5 (destruct k as [|k]; [cbn [nth map opc_pool_constants]; assumption|]); lia) Run)
    as [Frame Value].
  split; assumption.
Qed.

Theorem opc65_inline_window_prefix root cfg context fuel env memory remaining local final
    tap_ids tap_results taps finish_results finish divisor zero one minus_one position row view bias seed :
  check_execution_context Index64 context = Returned tt ->
  (0 <= position < 9025)%Z -> (0 <= row < 1195409408)%Z ->
  opc_tap_trace_check root 382 true tap_ids tap_results taps = true ->
  opc_finish_check [nth 63 tap_results 0;divisor;zero;one;minus_one] finish_results finish = true ->
  (forall k, k < length tap_ids -> env (nth k tap_ids 0) =
    Some (nth k (opc65_inline_address_inputs view bias seed row position) wb_default)) ->
  env divisor = Some (FloatingBinding (FloatBits Binary32 1098907648)) ->
  env zero = Some (FloatingBinding (FloatBits Binary32 0)) ->
  env one = Some (FloatingBinding (FloatBits Binary32 1065353216)) ->
  env minus_one = Some (FloatingBinding (FloatBits Binary32 3212836864)) ->
  eval_instruction_prefix fuel Index64 cfg context (taps++finish) env memory = Returned (remaining,(local,final)) ->
  local (nth 7 finish_results 0) = Some (opc65_finish_word cfg context memory
    (opc65_serial_accumulation cfg context memory view bias seed row position 16)) /\ final = memory.
Proof.
  intros Context Position Row Taps Finish Scope Divisor Zero One Minus Run.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ Run)
    as [finish_fuel [after_taps [tap_memory [TapRun FinishRun]]]].
  destruct (opc65_inline_region_carry root tap_ids tap_results taps cfg context fuel env memory
    finish_fuel after_taps tap_memory position row view bias seed Context Position Row Taps Scope TapRun) as [Carry ->].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ TapRun) as Keep.
  eapply opc65_finish_scope; [exact Context|exact Finish|exact Carry|apply Keep,Divisor|apply Keep,Zero|apply Keep,One|apply Keep,Minus|exact FinishRun].
Qed.

Theorem opc_column_execution syntax cfg context event :
  wf_event_exec syntax cfg context event ->
  exists fold_fuel parent parent_memory next_fuel folded fold_memory tail_fuel tail_env tail_memory descriptor value indices,
    eval_instruction_prefix (wf_event_fuel event) Index64 cfg context (wf_column_prefix syntax)
      (wf_event_env event) (wf_event_before event) = Returned (fold_fuel,(parent,parent_memory)) /\
    eval_instruction_in_context Index64 cfg context next_fuel (eval_region_in_context next_fuel Index64 cfg context)
      (wf_fold_instruction syntax) parent parent_memory = Returned (folded,fold_memory) /\
    eval_instruction_prefix next_fuel Index64 cfg context (wf_tail syntax) folded fold_memory = Returned (tail_fuel,(tail_env,tail_memory)) /\
    lookup_runtime_view tail_env (wf_view syntax) = Returned descriptor /\
    tail_env (wf_value syntax) = Some value /\
    lookup_scalars tail_env [wf_index syntax] = Returned indices /\
    eval_runtime_memref_store Index64 cfg (execution_access_context context) tail_memory descriptor indices value = Returned (wf_event_after event).
Proof.
  intros Run; unfold wf_event_exec,wf_event_exec_with,wf_column_region in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)
    as [fold_fuel [parent [parent_memory [Prefix Rest]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Rest)
    as [next_fuel [folded [fold_memory [_ [Fold Tail]]]]].
  unfold wf_after_fold in Tail.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Tail)
    as [tail_fuel [tail_env [tail_memory [TailPrefix TailEnd]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ TailEnd)
    as [store_fuel [store_env [store_memory [_ [Store Yield]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield) as [_ ->].
  unfold wf_store in Store.
  destruct (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Store)
    as [_ [descriptor [value [indices [View [Value [Indices Write]]]]]]].
  exists fold_fuel,parent,parent_memory,next_fuel,folded,fold_memory,tail_fuel,tail_env,tail_memory,descriptor,value,indices.
  repeat split; assumption.
Qed.

Theorem opc_captured_row_values syntax cfg context root event inputs result_ids program values :
  check_execution_context Index64 context = Returned tt ->
  (0 <= wf_event_row event < 2^63)%Z -> (0 <= wf_event_column event < 2^63)%Z ->
  forallb pure_prefix_instruction (wf_row_prefix syntax) = true ->
  opc_positional_check inputs result_ids program (wf_row_prefix syntax) = true ->
  length values = length inputs ->
  (forall k, k < length inputs ->
    let id := nth k inputs 0 in
    let value := nth k values wb_default in
    (id = wf_row syntax /\ value = opc_index_word (wf_event_row event)) \/ root id = Some value) ->
  wf_event_capture syntax context root event ->
  (forall id value, root id = Some value -> wf_event_env event id = Some value) /\
  wf_event_env event (wf_column syntax) = Some (opc_index_word (wf_event_column event)) /\
  forall k, k < length result_ids -> wf_event_env event (nth k result_ids 0) =
    Some (nth k (wb_eval cfg context (wf_event_before event) values program) wb_default).
Proof.
  intros Context Row Column Pure Code Len Bound Capture.
  unfold wf_event_capture,wf_column_capture in Capture.
  rewrite !opc_index64_small in Capture by assumption.
  destruct (bind_fresh root (wf_row syntax) (ScalarBinding (Bits Index (wf_event_row event))))
    as [entered| | | |] eqn:Entered; cbn [bind_execution] in Capture; try discriminate.
  destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered)
    as [row_env| | | |] eqn:RowEnv; cbn [bind_execution] in Capture; try discriminate.
  pose proof (subgroup_pure_prefix_run _ _ cfg _ _ _ (wf_event_before event) Context Pure RowEnv) as Prefix.
  assert (Inputs : forall k, k < length inputs -> entered (nth k inputs 0) = Some (nth k values wb_default)).
  { intros k K; destruct (Bound k K) as [[E ->]|Known].
    - rewrite E; eapply bind_fresh_lookup; exact Entered.
    - eapply bind_fresh_preserves_existing; [exact Entered|exact Known]. }
  destruct (opc_positional_execution cfg context inputs values result_ids program (wf_row_prefix syntax)
    (length (wf_row_prefix syntax)) entered (wf_event_before event) 0 row_env (wf_event_before event)
    Context Len Code Inputs Prefix) as [_ [Kept [Results _]]].
  split.
  - intros id value V; eapply bind_fresh_preserves_existing; [exact Capture|apply Kept].
    eapply bind_fresh_preserves_existing; [exact Entered|exact V].
  - split.
    + eapply bind_fresh_lookup; exact Capture.
    + intros k K; eapply bind_fresh_preserves_existing; [exact Capture|apply Results,K].
Qed.

Definition opc_store_payload cfg binding word : list Z :=
  match runtime_store_value binding word with
  | Returned (Bits _ raw) => encode_integer (config_byte_order cfg) Store32 raw
  | _ => repeat 0%Z 4
  end.

Lemma opc_store_payload_length cfg binding word : length (opc_store_payload cfg binding word) = 4.
Proof.
  unfold opc_store_payload; destruct (runtime_store_value binding word) as [[ty raw|ty]| | | |];
    try reflexivity; apply encode_integer_length.
Qed.

Theorem opc_compact_event_publication cfg context event binding view columns payload word :
  runtime_view_layout binding = Some view -> view_element view = Store32 ->
  view_offset view = 0%Z -> view_strides view = [1%Z] ->
  (0 <= wf_event_row event * columns + wf_event_column event)%Z ->
  opc_store_payload cfg binding word = payload (wf_event_output columns event) ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) (wf_event_before event) binding
    [Bits Index (wf_event_row event * columns + wf_event_column event)%Z] word = Returned (wf_event_after event) ->
  wf_event_write (view_allocation view) columns payload event.
Proof.
  intros Layout Width Offset Stride Nonnegative Payload Store.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store)
    as [offset [allocation [ty [bits [Location [Present [Word [Typed [Valid Final]]]]]]]]].
  pose proof (successful_direct_iteration_offset _ _ _ _ Offset Stride Location) as Exact.
  rewrite Width in Exact,Final; cbn [storage_bytes] in Exact.
  exists allocation; split; [exact Present|].
  unfold subgroup_output_memory,wf_event_output in *.
  rewrite Z2Nat.id by exact Nonnegative.
  rewrite Final, <- Payload; unfold opc_store_payload; rewrite Word; now rewrite Exact.
Qed.

Theorem opc_actual_pool_store_trace syntax cfg context input events final binding stores :
  wf_chain syntax cfg context input events final ->
  Forall (fun event => exists indices word,
    (indices,word) = stores event /\
    eval_runtime_memref_store Index64 cfg (execution_access_context context)
      (wf_event_before event) binding indices word = Returned (wf_event_after event)) events ->
  opc_writes Index64 cfg (execution_access_context context) binding (map stores events) input = Returned final.
Proof.
  intros Chain; induction Chain as [memory|event following final Execute Chain IH]; intros Stores.
  - reflexivity.
  - inversion Stores as [|? ? Head Rest]; subst.
    destruct Head as [indices [word [Value Store]]].
    cbn [map opc_writes]; rewrite <- Value,Store; cbn [bind_execution].
    now apply IH.
Qed.

Definition opc65_source_literals (syntax : warp_fold_syntax) (root : runtime_environment) :=
  (forall id raw, tc_constant_is (wf_root syntax) id Index raw = true -> (0 <= raw < 2^63)%Z ->
     root id = Some (opc_index_word raw)) /\
  (forall id raw, wg_root_float (wf_root syntax) id raw = true ->
     root id = Some (FloatingBinding (FloatBits Binary32 raw))).

Definition opc65_pool_word cfg context memory input bias row position :=
  let bias_word := wb_load_total cfg context memory (FloatingMemrefBinding Binary32 bias) (opc_index_word (row mod 64)%Z) in
  let seed := FloatingBinding (FloatBits Binary32 0) in
  opc65_finish_word cfg context memory
    (opc65_serial_accumulation cfg context memory (FloatingMemrefBinding Binary32 input) bias_word seed (row*145924)%Z position 16).

Definition opc_compact_index_program := [WbScalar (tc_index_op Add) [WbIn 0;WbIn 1]].

Lemma opc_compact_index_value cfg context memory base position :
  (0 <= base + position < 2^63)%Z ->
  wb_eval cfg context memory (map opc_index_word [base;position]) opc_compact_index_program = [opc_index_word (base+position)%Z].
Proof.
  intros Bound; unfold opc_compact_index_program;
  cbn [map wb_eval wb_eval_from wb_total wb_get wb_scalar_total wb_scalars wb_binary_supportedb wb_binary tc_index_op tc_op
    scalar_instruction scalar_result opc_index_word nth app].
  now rewrite opc_index64_small by exact Bound.
Qed.

Theorem opc65_materialized_event_publication cfg context root event input bias pooled :
  let syntax := opc65_pool_syntax in
  let row := wf_event_row event in let position := wf_event_column event in
  check_execution_context Index64 context = Returned tt -> (0 <= row < 8192)%Z -> (0 <= position < 9025)%Z ->
  root 0 = Some (FloatingMemrefBinding Binary32 input) ->
  root 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  root 2 = Some (FloatingMemrefBinding Binary32 pooled) ->
  opc65_source_literals syntax root ->
  wf_event_capture syntax context root event -> wf_event_exec syntax cfg context event ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) (wf_event_before event)
     (FloatingMemrefBinding Binary32 pooled) [Bits Index (row*9025+position)%Z]
     (opc65_pool_word cfg context (wf_event_before event) input bias row position) = Returned (wf_event_after event).
Proof.
  intros syntax row position Context Row Position Input Bias Pool [IndexLiteral FloatLiteral] Capture Execute.
  set (entry := wf_event_env event) in *; set (memory := wf_event_before event) in *.
  assert (Bindings : forall k, k < length [20;6;7;8] ->
      (nth k [20;6;7;8] 0 = wf_row syntax /\
         nth k (map opc_index_word [row;64;145924;9025]%Z) wb_default = opc_index_word (wf_event_row event)) \/
      root (nth k [20;6;7;8] 0) = Some (nth k (map opc_index_word [row;64;145924;9025]%Z) wb_default)).
  { intros k Bound; cbn [length] in Bound.
    destruct k as [|[|[|[|k]]]]; cbn [nth map].
    - now left.
    - right; apply IndexLiteral; [reflexivity|lia].
    - right; apply IndexLiteral; [reflexivity|lia].
    - right; apply IndexLiteral; [reflexivity|lia].
    - lia. }
  destruct (opc_captured_row_values syntax cfg context root event [20;6;7;8] [21;22;23] opc65_pool_row_program
    (map opc_index_word [row;64;145924;9025]%Z) Context ltac:(change (0 <= row < 9223372036854775808)%Z; lia)
    ltac:(change (0 <= position < 9223372036854775808)%Z; lia) eq_refl eq_refl eq_refl Bindings Capture)
    as [RootKeep [Column RowValues]].
  assert (Coordinates : (row / 64 * 64 + row mod 64 = row)%Z) by (pose proof (Z.div_mod row 64 ltac:(lia)); lia).
  assert (Values : wb_eval cfg context memory (map opc_index_word [row;64;145924;9025]%Z) opc65_pool_row_program =
    map opc_index_word [row mod 64;row*145924;row*9025]%Z).
  { pose proof (opc65_pool_row_values cfg context memory (row / 64)%Z (row mod 64)%Z
      ltac:(split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia)
      ltac:(apply Z.mod_pos_bound; lia)) as Exact.
    now rewrite Coordinates in Exact. }
  fold row memory in RowValues.
  rewrite Values in RowValues.
  assert (Channel : entry 21 = Some (opc_index_word (row mod 64)%Z)) by (apply (RowValues 0); cbn; lia).
  assert (PlaneBase : entry 22 = Some (opc_index_word (row*145924)%Z)) by (apply (RowValues 1); cbn; lia).
  assert (PoolBase : entry 23 = Some (opc_index_word (row*9025)%Z)) by (apply (RowValues 2); cbn; lia).
  destruct (opc_column_execution syntax cfg context event Execute)
    as (prefix_fuel & parent & after_prefix & fold_fuel & folded & after_fold & tail_fuel & tail_env &
      after_tail & descriptor & word & indices & Prefix & Fold & Tail & View & Output & Address & Store).
  cbn [syntax opc65_pool_syntax wf_column_prefix] in Prefix.
  set (bias_binding := FloatingMemrefBinding Binary32 bias).
  assert (BiasInputs : forall k, k < length [1;21] -> entry (nth k [1;21] 0) =
    Some (nth k [bias_binding;opc_index_word (row mod 64)%Z] wb_default)).
  { intros [|[|k]] Bound; cbn [length nth] in *; try lia; [apply RootKeep,Bias|exact Channel]. }
  destruct (opc_positional_execution cfg context [1;21] [bias_binding;opc_index_word (row mod 64)%Z]
    [25] [WbLoad 0 (WbIn 1)] [LoadInstruction 25 1 [21]] (wf_event_fuel event) entry memory
    prefix_fuel parent after_prefix Context eq_refl eq_refl BiasInputs Prefix)
    as [-> [Parent [BiasWord _]]].
  pose proof (BiasWord 0 ltac:(cbn;lia)) as BiasAt; clear BiasWord.
  cbn [wb_eval wb_eval_from wb_total wb_get nth app] in BiasAt.
  set (materialized_bias := wb_load_total cfg context memory bias_binding (opc_index_word (row mod 64)%Z)).
  set (seed := FloatingBinding (FloatBits Binary32 0)).
  cbn [syntax opc65_pool_syntax wf_fold_instruction wf_fold_region] in Fold.
  destruct (opc65_materialized_window_instruction (wf_root syntax) cfg context fold_fuel parent memory folded after_fold
    4 5 9 26 27 18 42 24 10 11 13 14 12 22 0 25 (seq 28 14)
    (opc65_decoded_program [24;10;26;11;13;14;12;22;0;25;27] (seq 28 14) opc_serial_tap_program)
    position (row*145924)%Z (FloatingMemrefBinding Binary32 input) materialized_bias seed
    Context eq_refl ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,FloatLiteral;reflexivity) ltac:(apply Parent,Column)
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    ltac:(apply Parent,RootKeep,IndexLiteral;[reflexivity|lia])
    (Parent _ _ PlaneBase) ltac:(apply Parent,RootKeep,Input) BiasAt Fold)
    as [SumAt ->].
  assert (FoldKept : forall id value, parent id = Some value -> folded id = Some value).
  { intros id value Known; eapply structured_instruction_preserves_existing; eassumption. }
  cbn [syntax opc65_pool_syntax wf_tail] in Tail.
  destruct (prefix_app_returned _ _ _ _ _ _ _ _ _ _ _ Tail)
    as [index_fuel [finish_env [finish_memory [Finish IndexRun]]]].
  destruct (opc65_finish_scope cfg context memory fold_fuel folded (opc65_decoded_program [42;19;15;16;17] (seq 43 8) opc_average_sigmoid_program) (seq 43 8) index_fuel finish_env finish_memory
    42 19 15 16 17 _ Context eq_refl SumAt
    ltac:(apply FoldKept,Parent,RootKeep,FloatLiteral;reflexivity)
    ltac:(apply FoldKept,Parent,RootKeep,FloatLiteral;reflexivity)
    ltac:(apply FoldKept,Parent,RootKeep,FloatLiteral;reflexivity)
    ltac:(apply FoldKept,Parent,RootKeep,FloatLiteral;reflexivity) Finish) as [FinishWord ->].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Finish) as FinishKept.
  assert (IndexInputs : forall k, k < length [23;24] -> finish_env (nth k [23;24] 0) =
    Some (nth k (map opc_index_word [row*9025;position]%Z) wb_default)).
  { intros [|[|k]] Bound; cbn [length nth map] in *; try lia;
    apply FinishKept,FoldKept,Parent; [exact PoolBase|exact Column]. }
  destruct (opc_positional_execution cfg context [23;24] (map opc_index_word [row*9025;position]%Z) [51]
    opc_compact_index_program [opc65_decoded_instruction (ScalarInstruction 51 (tc_index_op Add) [23;24])] index_fuel finish_env memory
    tail_fuel tail_env after_tail Context eq_refl eq_refl IndexInputs IndexRun) as [-> [IndexKept [IndexValue _]]].
  rewrite opc_compact_index_value in IndexValue by (change (0 <= row*9025+position < 9223372036854775808)%Z; lia).
  pose proof (IndexValue 0 ltac:(cbn;lia)) as AtIndex; clear IndexValue.
  cbn [syntax opc65_pool_syntax wf_value wf_view wf_index] in View,Output,Address.
  unfold lookup_runtime_view in View; rewrite (IndexKept _ _ (FinishKept _ _ (FoldKept _ _ (Parent _ _ (RootKeep _ _ Pool))))) in View.
  injection View as <-.
  cbn [seq nth] in FinishWord,AtIndex.
  rewrite (IndexKept _ _ FinishWord) in Output; injection Output as <-.
  cbn [lookup_scalars nth] in Address; rewrite AtIndex in Address; cbn [opc_index_word bind_execution] in Address; injection Address as <-.
  exact Store.
Qed.
