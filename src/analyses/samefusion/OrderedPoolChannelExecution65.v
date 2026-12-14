(** The original channel loop and its inlined form publish the same FP32 carry. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingOps FloatingValue RuntimeBinding
  RuntimeMemory RuntimeTypes RuntimeStructured Scalar ScalarSemantics StructuredIR ScalarOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import OrderedPoolCallerAddresses OrderedPoolSourceFold
  OrderedPoolTapTrace OrderedPoolTapValues SameIndexMemory OrderedPoolCanonical65
  OrderedPoolWindowExecution65.
From Kcert.Analyses.warpfold Require Import WarpFoldBindings WarpFoldSyntax WarpFoldSourceEvents.
From Kcert.Analyses.winograd Require Import WinogradBlock.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.

Lemma opc_add_combine_is_strict cfg carry word values :
  opc_add_combine cfg Index64 [carry] word = Returned values ->
  values = [wb_float_total Index64 opc_add32 [carry;word]].
Proof.
  unfold opc_add_combine; cbn [app].
  destruct (eval_floating_in (config_hardware cfg) Index64 opc_add32 [carry;word])
    as [result| | | |] eqn:Eval; cbn [bind_execution]; try discriminate.
  intros E; injection E as <-.
  f_equal; eapply wb_float_inversion; [reflexivity|exact Eval].
Qed.

Theorem opc_single_carry_instruction cfg context fuel parent memory local final
    zero one count_id induction carry seed result body count (expected : nat -> runtime_binding) :
  (0 <= Z.of_nat count < scalar_half Index64 Index)%Z ->
  parent zero = Some (opc_index_word 0) -> parent one = Some (opc_index_word 1) ->
  parent count_id = Some (opc_index_word (Z.of_nat count)) -> parent seed = Some (expected 0) ->
  (forall index env values after, index < count ->
    bind_runtime_values parent [induction;carry] [opc_index_word (Z.of_nat index);expected index] = Returned env ->
    eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32] body env memory = Returned (values,after) ->
    values = [expected (S index)] /\ after = memory) ->
  eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction zero count_id one induction [carry] [seed] [result] [FloatingType Binary32] body)
    parent memory = Returned (local,final) ->
  local result = Some (expected count) /\ final = memory.
Proof.
  intros Bound Zero One Count Seed Step Run.
  pose proof (subgroup_source_bounds_known _ _ _ _ _ Zero Count One Bound) as Bounds.
  assert (Initial : lookup_bindings parent [seed] = Returned [expected 0]) by (cbn [lookup_bindings]; now rewrite Seed).
  destruct (subgroup_source_unit_for_run Index64 cfg context fuel parent memory zero count_id one
    induction [carry] [seed] [result] [FloatingType Binary32] [expected 0] body 0%Z (Z.of_nat count) local final
    Bounds Initial Run) as [out [Loop Bind]].
  unfold run_runtime_for in Loop.
  set (callback := fun index carried state => bind_execution
      (bind_runtime_values parent (induction::[carry]) (ScalarBinding (make_bits Index64 Index index)::carried))
      (fun env => eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32] body env state)) in Loop.
  assert (Iteration : forall lane values after, lane < count ->
    callback (Z.of_nat lane) [expected lane] memory = Returned (values,after) -> values = [expected (S lane)] /\ after = memory).
  { intros lane values after Lane Execute.
    unfold callback in Execute.
    rewrite opc_index64_small in Execute by (change (0 <= Z.of_nat count < 9223372036854775808)%Z in Bound; lia).
    change (bind_execution (bind_runtime_values parent [induction;carry] [opc_index_word (Z.of_nat lane);expected lane])
      (fun env => eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32] body env memory) =
      Returned (values,after)) in Execute.
    destruct (bind_runtime_values parent [induction;carry] [opc_index_word (Z.of_nat lane);expected lane])
      as [env| | | |] eqn:Enter; cbn [bind_execution] in Execute; try discriminate.
    exact (Step lane env values after Lane Enter Execute). }
  destruct (opc_single_carry_loop runtime_binding (runtime_arguments_check Index64 [FloatingType Binary32])
    callback fuel count 0 expected out memory final (Nat.le_0_l count) Iteration Loop) as [-> ->].
  split; [eapply (warp_fold_bind_lookup _ _ _ _ Bind 0); reflexivity|reflexivity].
Qed.

Definition opc65_channel_load_prefix :=
  opc65_decoded_program [14;7;11;13;0] (seq 16 4) opc65_consumer_load_program.

Theorem opc65_materialized_channel_step cfg context env memory final fuel values image channel position pooled carry reference :
  check_execution_context Index64 context = Returned tt ->
  (0 <= image < 128)%Z -> (0 <= channel < 64)%Z -> (0 <= position < 9025)%Z ->
  env 14 = Some (opc_index_word channel) -> env 7 = Some (opc_index_word 9025) ->
  env 11 = Some (opc_index_word (image*577600)%Z) -> env 13 = Some (opc_index_word position) ->
  env 0 = Some pooled -> env 15 = Some carry ->
  (forall observed, eval_runtime_memref_load Index64 cfg (execution_access_context context) memory pooled
    [Bits Index ((image*64+channel)*9025+position)%Z] = Returned observed -> observed = reference) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32]
    (wf_fold_region opc65_channels_syntax) env memory = Returned (values,final) ->
  values = [wb_float_total Index64 opc_add32 [carry;reference]] /\ final = memory.
Proof.
  intros Context Image Channel Position AtChannel Pitch Base AtPosition View Carry Published Run.
  change (eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo (opc_update_tail 15 19 20) opc65_channel_load_prefix) env memory = Returned (values,final)) in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [left [local [after [Prefix Tail]]]].
  let ins := constr:(map opc_index_word [channel;9025;image*577600;position]%Z ++ [pooled]) in
  assert (Inputs : forall k, k < length [14;7;11;13;0] -> env (nth k [14;7;11;13;0] 0) = Some (nth k ins wb_default))
    by (intros k K; cbn [length] in K; do 5 (destruct k as [|k]; [cbn [nth map app]; assumption|]); lia).
  destruct (opc_positional_execution cfg context [14;7;11;13;0]
    (map opc_index_word [channel;9025;image*577600;position]%Z ++ [pooled]) (seq 16 4)
    opc65_consumer_load_program opc65_channel_load_prefix fuel env memory left local after
    Context eq_refl eq_refl Inputs Prefix) as [-> [Keep [Outputs Loads]]].
  pose proof (opc65_consumer_load_values cfg context memory image channel position pooled Image Channel Position) as Eval.
  rewrite Eval in Outputs,Loads.
  destruct (Loads 3 ltac:(cbn;lia)) as [index [Index Load]].
  cbn [wb_get nth firstn opc65_consumer_load_program app map opc_index_word] in Index,Load.
  injection Index as <-.
  pose proof (Published _ Load) as Same.
  pose proof (Outputs 3 ltac:(cbn;lia)) as Known.
  cbn [nth map app] in Known; rewrite Same in Known.
  destruct (opc_checked_update_result Index64 cfg context 15 19 20 (opc_update_tail 15 19 20)
    local memory final left carry reference values Context eq_refl (Keep _ _ Carry) Known Tail) as [Combine Frame].
  split; [now apply opc_add_combine_is_strict in Combine|exact Frame].
Qed.

Definition opc65_fused_header_prefix :=
  opc65_decoded_program [32;40;10;39;1] (seq 42 4) opc65_fused_window_header.
Definition opc65_fused_taps :=
  opc65_decoded_program opc65_fused_tap_ids (seq 46 64) opc_inline_window_program.
Definition opc65_fused_finish :=
  opc65_decoded_program [109;28;27;29;30] (seq 110 8) opc_average_sigmoid_program.
Definition opc65_fused_window := opc65_fused_taps ++ opc65_fused_finish.

Theorem opc65_inlined_channel_step cfg context root env memory final fuel values image channel position input bias carry :
  check_execution_context Index64 context = Returned tt ->
  (0 <= image < 128)%Z -> (0 <= channel < 64)%Z -> (0 <= position < 9025)%Z ->
  env 32 = Some (opc_index_word (image*64)%Z) -> env 40 = Some (opc_index_word channel) ->
  env 39 = Some (opc_index_word (position/95*1528+position mod 95*4)%Z) ->
  root 0 = Some (FloatingMemrefBinding Binary32 input) -> root 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  (forall id value, root id = Some value -> env id = Some value) ->
  opc65_source_literals opc65_fused_syntax root ->
  env 41 = Some carry ->
  eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32]
    (wf_fold_region opc65_fused_syntax) env memory = Returned (values,final) ->
  values = [wb_float_total Index64 opc_add32 [carry;opc65_pool_word cfg context memory input bias (image*64+channel)%Z position]] /\
  final = memory.
Proof.
  intros Context Image Channel Position RowAt ChannelAt PositionAt Input Bias KeepRoot [Int Float] Carry Run.
  change (eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo (opc_update_tail 41 117 118) (opc65_fused_header_prefix++opc65_fused_window))
    env memory = Returned (values,final)) in Run.
  rewrite fold_right_app in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as (left & local & after & Header & Body).
  set (bias_binding := FloatingMemrefBinding Binary32 bias).
  let ins := constr:(map opc_index_word [image*64;channel;145924;position/95*1528+position mod 95*4]%Z ++ [bias_binding]) in
  assert (Inputs : forall k, k < length [32;40;10;39;1] ->
    env (nth k [32;40;10;39;1] 0) = Some (nth k ins wb_default)).
  { intros [|[|[|[|[|k]]]]] Bound; cbn [length nth map app] in *; try lia; try assumption.
    - apply KeepRoot,Int; [reflexivity|lia].
    - now apply KeepRoot. }
  destruct (opc_positional_execution cfg context [32;40;10;39;1]
    (map opc_index_word [image*64;channel;145924;position/95*1528+position mod 95*4]%Z ++ [bias_binding])
    (seq 42 4) opc65_fused_window_header opc65_fused_header_prefix fuel env memory left local after
    Context eq_refl eq_refl Inputs Header) as [-> [Keep [Outputs _]]].
  pose proof (opc65_fused_header_values cfg context memory image channel position bias_binding Image Channel Position) as Eval.
  rewrite Eval in Outputs; clear Eval.
  set (row := ((image*64+channel)*145924)%Z).
  set (bias_word := wb_load_total cfg context memory bias_binding (opc_index_word channel)).
  set (seed := FloatingBinding (FloatBits Binary32 0)).
  assert (Base : local 44 = Some (opc_index_word (opc65_inline_base row position)))
    by (apply (Outputs 2); cbn [seq length]; lia).
  assert (BiasAt : local 45 = Some bias_word) by (apply (Outputs 3); cbn [seq length]; lia).
  assert (TapInputs : forall k, k < length opc65_fused_tap_ids ->
    local (nth k opc65_fused_tap_ids 0) =
      Some (nth k (opc65_inline_address_inputs (FloatingMemrefBinding Binary32 input) bias_word seed row position) wb_default)).
  { intros k Bound; cbn [opc65_fused_tap_ids opc65_inline_address_inputs app seq length map] in Bound |- *.
    destruct k as [|[|[|[|k]]]]; cbn [nth].
    - exact (Keep _ _ (KeepRoot _ _ Input)).
    - exact BiasAt.
    - exact Base.
    - apply Keep,KeepRoot,Float; reflexivity.
    - do 16 (destruct k as [|k];
        [cbn [nth]; apply Keep,KeepRoot,Int; [reflexivity|vm_compute; split; congruence]|]); cbn [length] in Bound; lia. }
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body)
    as (add_fuel & finish_env & finish_memory & Window & Tail).
  destruct (opc65_inline_window_prefix (wf_root opc65_fused_syntax) cfg context left local memory
    add_fuel finish_env finish_memory opc65_fused_tap_ids (seq 46 64) opc65_fused_taps (seq 110 8) opc65_fused_finish
    28 27 29 30 position row (FloatingMemrefBinding Binary32 input) bias_word seed Context Position
    ltac:(unfold row; lia) eq_refl eq_refl TapInputs
    ltac:(apply Keep,KeepRoot,Float; reflexivity) ltac:(apply Keep,KeepRoot,Float; reflexivity)
    ltac:(apply Keep,KeepRoot,Float; reflexivity) ltac:(apply Keep,KeepRoot,Float; reflexivity) Window)
    as [Word ->].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Window) as KeepsWindow.
  assert (Canonical : ((image*64+channel) mod 64 = channel)%Z)
    by (symmetry; apply Z.mod_unique with (q:=image); lia).
  assert (WordAt : finish_env 117 = Some (opc65_pool_word cfg context memory input bias (image*64+channel)%Z position)).
  { unfold opc65_pool_word; rewrite Canonical; exact Word. }
  destruct (opc_checked_update_result Index64 cfg context 41 117 118 (opc_update_tail 41 117 118)
    finish_env memory final add_fuel carry (opc65_pool_word cfg context memory input bias (image*64+channel)%Z position)
    values Context eq_refl (KeepsWindow _ _ (Keep _ _ Carry)) WordAt Tail) as [Combine Frame].
  split; [now apply opc_add_combine_is_strict in Combine|exact Frame].
Qed.

Definition opc65_seed := FloatingBinding (FloatBits Binary32 0).

Fixpoint opc65_channel_fold cfg context original input bias image position channels :=
  match channels with
  | O => opc65_seed
  | S channel => wb_float_total Index64 opc_add32
      [opc65_channel_fold cfg context original input bias image position channel;
       opc65_pool_word cfg context original input bias (image*64+Z.of_nat channel)%Z position]
  end.

Lemma opc_compact_reduction_store cfg context event syntax result output index base column
    folded tail_env memory after fuel left descriptor word indices view value :
  wf_view syntax = output -> wf_value syntax = result -> wf_index syntax = index ->
  wf_tail syntax = [opc65_decoded_instruction (ScalarInstruction index (tc_index_op Add) [base;column])] ->
  opc_positional_check [base;column] [index] opc_compact_index_program
    [opc65_decoded_instruction (ScalarInstruction index (tc_index_op Add) [base;column])] = true ->
  (0 <= wf_event_row event < 128)%Z -> (0 <= wf_event_column event < 9025)%Z ->
  folded base = Some (opc_index_word (wf_event_row event*9025)%Z) ->
  folded column = Some (opc_index_word (wf_event_column event)) ->
  folded output = Some (FloatingMemrefBinding Binary32 view) -> folded result = Some value ->
  eval_instruction_prefix fuel Index64 cfg context (wf_tail syntax) folded memory = Returned (left,(tail_env,after)) ->
  check_execution_context Index64 context = Returned tt ->
  lookup_runtime_view tail_env (wf_view syntax) = Returned descriptor ->
  tail_env (wf_value syntax) = Some word -> lookup_scalars tail_env [wf_index syntax] = Returned indices ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) after descriptor indices word = Returned (wf_event_after event) ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) memory
    (FloatingMemrefBinding Binary32 view) [Bits Index (wf_event_row event*9025+wf_event_column event)%Z] value =
    Returned (wf_event_after event).
Proof.
  intros Output Value Index Tail Code Row Position Base Column Bound Result Execute Context View Word Address Store.
  rewrite Tail in Execute.
  assert (Inputs : forall k, k < length [base;column] -> folded (nth k [base;column] 0) =
    Some (nth k (map opc_index_word [wf_event_row event*9025;wf_event_column event]%Z) wb_default)).
  { intros [|[|k]] Range; cbn [nth length map] in *; try lia; assumption. }
  destruct (opc_positional_execution cfg context [base;column]
    (map opc_index_word [wf_event_row event*9025;wf_event_column event]%Z) [index] opc_compact_index_program
    [opc65_decoded_instruction (ScalarInstruction index (tc_index_op Add) [base;column])]
    fuel folded memory left tail_env after Context eq_refl Code Inputs Execute) as [-> [Keep [Values _]]].
  rewrite opc_compact_index_value in Values by (change (0 <= wf_event_row event*9025+wf_event_column event < 9223372036854775808)%Z; lia).
  pose proof (Values 0 ltac:(cbn;lia)) as AddressValue.
  cbn [nth] in AddressValue.
  unfold lookup_runtime_view in View; rewrite Output,(Keep _ _ Bound) in View; injection View as <-.
  rewrite Value,(Keep _ _ Result) in Word; injection Word as <-.
  rewrite Index in Address; cbn [lookup_scalars] in Address; rewrite AddressValue in Address.
  cbn [opc_index_word bind_execution] in Address; injection Address as <-.
  exact Store.
Qed.

Lemma opc65_channels_row_bindings (cfg : byte_memory_config) context root event :
  check_execution_context Index64 context = Returned tt ->
  (0 <= wf_event_row event < 128)%Z -> (0 <= wf_event_column event < 9025)%Z ->
  opc65_source_literals opc65_channels_syntax root ->
  wf_event_capture opc65_channels_syntax context root event ->
  (forall id value, root id = Some value -> wf_event_env event id = Some value) /\
  wf_event_env event 13 = Some (opc_index_word (wf_event_column event)) /\
  wf_event_env event 11 = Some (opc_index_word (wf_event_row event*577600)%Z) /\
  wf_event_env event 12 = Some (opc_index_word (wf_event_row event*9025)%Z).
Proof.
  intros Context Row Position [Int Float] Capture.
  assert (Bindings : forall k, k < length [10;8;5] ->
    let id := nth k [10;8;5] 0 in
    let word := nth k (map opc_index_word [wf_event_row event;577600;9025]%Z) wb_default in
    (id = wf_row opc65_channels_syntax /\ word = opc_index_word (wf_event_row event)) \/ root id = Some word).
  { intros [|[|[|k]]] Range; cbn [nth map length] in *; try lia.
    - now left.
    - right; apply Int; [reflexivity|lia].
    - right; apply Int; [reflexivity|lia]. }
  destruct (opc_captured_row_values opc65_channels_syntax cfg context root event [10;8;5] [11;12]
    opc65_separate_row_program (map opc_index_word [wf_event_row event;577600;9025]%Z)
    Context ltac:(change (0 <= wf_event_row event < 9223372036854775808)%Z;lia)
    ltac:(change (0 <= wf_event_column event < 9223372036854775808)%Z;lia)
    eq_refl eq_refl eq_refl Bindings Capture) as [Keep [Column RowValues]].
  rewrite opc65_separate_row_values in RowValues by exact Row.
  repeat split; try assumption.
  - apply (RowValues 0); cbn; lia.
  - apply (RowValues 1); cbn; lia.
Qed.

Theorem opc65_channels_event_publication cfg context root event pooled out
    original input bias :
  let image := wf_event_row event in let position := wf_event_column event in
  check_execution_context Index64 context = Returned tt -> (0 <= image < 128)%Z -> (0 <= position < 9025)%Z ->
  root 0 = Some (FloatingMemrefBinding Binary32 pooled) -> root 1 = Some (FloatingMemrefBinding Binary32 out) ->
  opc65_source_literals opc65_channels_syntax root ->
  wf_event_capture opc65_channels_syntax context root event ->
  wf_event_exec opc65_channels_syntax cfg context event ->
  (forall channel observed, (0 <= channel < 64)%Z ->
    eval_runtime_memref_load Index64 cfg (execution_access_context context) (wf_event_before event)
      (FloatingMemrefBinding Binary32 pooled) [Bits Index ((image*64+channel)*9025+position)%Z] = Returned observed ->
    observed = opc65_pool_word cfg context original input bias (image*64+channel)%Z position) ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) (wf_event_before event)
    (FloatingMemrefBinding Binary32 out) [Bits Index (image*9025+position)%Z]
    (opc65_channel_fold cfg context original input bias image position 64) = Returned (wf_event_after event).
Proof.
  intros image position Context Image Position Pool Output Literals Capture Execute Published.
  destruct (opc65_channels_row_bindings cfg context root event Context Image Position Literals Capture)
    as (RootKeep & Column & PoolBase & OutputBase).
  destruct Literals as [Int Float].
  destruct (opc_column_execution _ _ _ _ Execute)
    as (prefix_fuel & parent & parent_memory & fold_fuel & folded & after_fold & tail_fuel & tail_env & after_tail
      & descriptor & word & indices & Prefix & Loop & Tail & View & AtWord & AtIndices & Store).
  cbn [opc65_channels_syntax wf_column_prefix eval_instruction_prefix] in Prefix.
  injection Prefix as <- <- <-.
  set (parent := wf_event_env event) in *.
  set (parent_memory := wf_event_before event) in *.
  set (expected := opc65_channel_fold cfg context original input bias image position).
  assert (ForStep : forall channel env values final, channel < 64 ->
    bind_runtime_values parent [14;15] [opc_index_word (Z.of_nat channel);expected channel] = Returned env ->
    eval_region_in_context fold_fuel Index64 cfg context YieldExit [FloatingType Binary32]
      (wf_fold_region opc65_channels_syntax) env parent_memory = Returned (values,final) ->
    values = [expected (S channel)] /\ final = parent_memory).
  { intros channel env values final Lane Bind Step.
    pose proof (warp_fold_bind_lookup _ _ _ _ Bind 0 _ _ eq_refl eq_refl) as AtChannel.
    pose proof (warp_fold_bind_lookup _ _ _ _ Bind 1 _ _ eq_refl eq_refl) as AtCarry.
    assert (Keep : forall id value, parent id = Some value -> env id = Some value).
    { intros id value Known; eapply bind_runtime_values_preserves_existing; eassumption. }
    exact (opc65_materialized_channel_step cfg context env parent_memory final fold_fuel values
      image (Z.of_nat channel) position (FloatingMemrefBinding Binary32 pooled) (expected channel)
      (opc65_pool_word cfg context original input bias (image*64+Z.of_nat channel)%Z position)
      Context Image ltac:(lia) Position AtChannel
      ltac:(apply Keep,RootKeep,Int; [reflexivity|lia]) (Keep _ _ PoolBase) (Keep _ _ Column)
      ltac:(apply Keep,RootKeep,Pool) AtCarry (fun observed Reading => Published (Z.of_nat channel) observed ltac:(lia) Reading) Step). }
  cbn [opc65_channels_syntax wf_fold_instruction] in Loop.
  destruct (opc_single_carry_instruction cfg context fold_fuel parent parent_memory folded after_fold
    3 4 6 14 15 9 21 (wf_fold_region opc65_channels_syntax) 64 expected ltac:(vm_compute;split;congruence)
    ltac:(apply RootKeep,Int;[reflexivity|lia]) ltac:(apply RootKeep,Int;[reflexivity|lia])
    ltac:(apply RootKeep,Int;[reflexivity|lia]) ltac:(apply RootKeep,Float;reflexivity)
    ForStep Loop) as [Result ->].
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Loop) as Kept.
  exact (opc_compact_reduction_store cfg context event opc65_channels_syntax
    21 1 22 12 13 folded tail_env parent_memory after_tail fold_fuel tail_fuel descriptor word indices out (expected 64)
    eq_refl eq_refl eq_refl eq_refl eq_refl Image Position (Kept _ _ OutputBase) (Kept _ _ Column)
    (Kept _ _ (RootKeep _ _ Output)) Result Tail Context View AtWord AtIndices Store).
Qed.

Lemma opc65_fused_row_bindings (cfg : byte_memory_config) context root event :
  check_execution_context Index64 context = Returned tt ->
  (0 <= wf_event_row event < 128)%Z -> (0 <= wf_event_column event < 9025)%Z ->
  opc65_source_literals opc65_fused_syntax root ->
  wf_event_capture opc65_fused_syntax context root event ->
  (forall id value, root id = Some value -> wf_event_env event id = Some value) /\
  wf_event_env event 34 = Some (opc_index_word (wf_event_column event)) /\
  wf_event_env event 32 = Some (opc_index_word (wf_event_row event*64)%Z) /\
  wf_event_env event 33 = Some (opc_index_word (wf_event_row event*9025)%Z).
Proof.
  intros Context Row Position [Int Float] Capture.
  assert (Bindings : forall k, k < length [31;8;7] ->
    let id := nth k [31;8;7] 0 in
    let value := nth k (map opc_index_word [wf_event_row event;64;9025]%Z) wb_default in
    (id = wf_row opc65_fused_syntax /\ value = opc_index_word (wf_event_row event)) \/ root id = Some value).
  { intros [|[|[|k]]] Range; cbn [nth map length] in *; try lia.
    - now left.
    - right; apply Int; [reflexivity|lia].
    - right; apply Int; [reflexivity|lia]. }
  destruct (opc_captured_row_values opc65_fused_syntax cfg context root event [31;8;7] [32;33]
    opc65_separate_row_program (map opc_index_word [wf_event_row event;64;9025]%Z)
    Context ltac:(change (0 <= wf_event_row event < 9223372036854775808)%Z;lia)
    ltac:(change (0 <= wf_event_column event < 9223372036854775808)%Z;lia)
    eq_refl eq_refl eq_refl Bindings Capture) as [Keep [Column RowValues]].
  rewrite opc65_fused_row_values in RowValues by exact Row.
  repeat split; try assumption.
  - apply (RowValues 0); cbn; lia.
  - apply (RowValues 1); cbn; lia.
Qed.

Theorem opc65_fused_event_publication cfg context root event input bias out :
  let image := wf_event_row event in let position := wf_event_column event in
  let memory := wf_event_before event in
  check_execution_context Index64 context = Returned tt -> (0 <= image < 128)%Z -> (0 <= position < 9025)%Z ->
  root 0 = Some (FloatingMemrefBinding Binary32 input) -> root 1 = Some (FloatingMemrefBinding Binary32 bias) ->
  root 3 = Some (FloatingMemrefBinding Binary32 out) -> opc65_source_literals opc65_fused_syntax root ->
  wf_event_capture opc65_fused_syntax context root event ->
  wf_event_exec opc65_fused_syntax cfg context event ->
  eval_runtime_memref_store Index64 cfg (execution_access_context context) memory
    (FloatingMemrefBinding Binary32 out) [Bits Index (image*9025+position)%Z]
    (opc65_channel_fold cfg context memory input bias image position 64) = Returned (wf_event_after event).
Proof.
  intros image position memory Context Image Position Input Bias Output Literals Capture Execute.
  destruct (opc65_fused_row_bindings cfg context root event Context Image Position Literals Capture)
    as (RootKeep & Column & RowBase & OutputBase).
  pose proof Literals as [Int Float].
  destruct (opc_column_execution _ _ _ _ Execute)
    as (prefix_fuel & parent & parent_memory & fold_fuel & folded & after_fold & tail_fuel & tail_env & after_tail
      & descriptor & word & indices & Prefix & Loop & Tail & View & AtWord & AtIndices & Store).
  assert (Inputs : forall k, k < length [34;11;12;9] ->
    (wf_event_env event) (nth k [34;11;12;9] 0) =
    Some (nth k (map opc_index_word [position;95;1528;4]%Z) wb_default)).
  { intros [|[|[|[|k]]]] Range; cbn [length nth map] in *.
    - exact Column.
    - apply RootKeep,Int; [reflexivity|lia].
    - apply RootKeep,Int; [reflexivity|lia].
    - apply RootKeep,Int; [reflexivity|lia].
    - lia. }
  destruct (opc_positional_execution cfg context [34;11;12;9] (map opc_index_word [position;95;1528;4]%Z)
    (seq 35 5) opc65_fused_position_program (wf_column_prefix opc65_fused_syntax) (wf_event_fuel event)
    (wf_event_env event) memory prefix_fuel parent parent_memory Context eq_refl eq_refl Inputs Prefix)
    as [-> [Keep [PositionValues _]]].
  rewrite opc65_fused_position_values in PositionValues by exact Position.
  assert (PositionBase : parent 39 = Some (opc_index_word (position/95*1528+position mod 95*4)%Z))
    by (apply (PositionValues 4); cbn; lia).
  set (expected := opc65_channel_fold cfg context memory input bias image position).
  assert (ForStep : forall channel env values final, channel < 64 ->
    bind_runtime_values parent [40;41] [opc_index_word (Z.of_nat channel);expected channel] = Returned env ->
    eval_region_in_context fold_fuel Index64 cfg context YieldExit [FloatingType Binary32]
      (wf_fold_region opc65_fused_syntax) env memory = Returned (values,final) ->
    values = [expected (S channel)] /\ final = memory).
  { intros channel env values final Lane Bind Step.
    pose proof (warp_fold_bind_lookup _ _ _ _ Bind 0 _ _ eq_refl eq_refl) as AtChannel.
    pose proof (warp_fold_bind_lookup _ _ _ _ Bind 1 _ _ eq_refl eq_refl) as AtCarry.
    assert (BodyKeep : forall id value, parent id = Some value -> env id = Some value).
    { intros id value Known; eapply bind_runtime_values_preserves_existing; eassumption. }
    eapply (opc65_inlined_channel_step cfg context root env memory final fold_fuel values image (Z.of_nat channel)
      position input bias (expected channel)); try eassumption.
    - lia.
    - apply BodyKeep,Keep,RowBase.
    - apply BodyKeep,PositionBase.
    - intros id value Known; now apply BodyKeep,Keep,RootKeep. }
  cbn [opc65_fused_syntax wf_fold_instruction] in Loop.
  destruct (opc_single_carry_instruction cfg context fold_fuel parent memory folded after_fold
    5 6 8 40 41 27 119 (wf_fold_region opc65_fused_syntax) 64 expected ltac:(vm_compute;split;congruence)
    ltac:(apply Keep,RootKeep,Int;[reflexivity|lia]) ltac:(apply Keep,RootKeep,Int;[reflexivity|lia])
    ltac:(apply Keep,RootKeep,Int;[reflexivity|lia]) ltac:(apply Keep,RootKeep,Float;reflexivity)
    ForStep Loop) as [Result ->].
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Loop) as Kept.
  exact (opc_compact_reduction_store cfg context event opc65_fused_syntax
    119 3 120 33 34 folded tail_env memory after_tail fold_fuel tail_fuel descriptor word indices out (expected 64)
    eq_refl eq_refl eq_refl eq_refl eq_refl Image Position
    (Kept _ _ (Keep _ _ OutputBase)) (Kept _ _ (Keep _ _ Column))
    (Kept _ _ (Keep _ _ (RootKeep _ _ Output))) Result Tail Context View AtWord AtIndices Store).
Qed.
