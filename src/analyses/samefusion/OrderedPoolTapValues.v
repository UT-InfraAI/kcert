(** Exact typed loads, bias additions and running sums for the serial
    sixteen-tap fold and its unrolled #65 window. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding
  RuntimeMemory RuntimeTypes Scalar ScalarOps ScalarSemantics Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref MemoryEquivalence.
From Kcert.Analyses.samefusion Require Import OrderedPoolTapTrace OrderedPoolSourceFold SameIndexFold SameIndexMemory.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Analyses.winograd Require Import WinogradBlock.
Import ListNotations.
Open Scope nat_scope.

Lemma opc_wb_append cfg ctx memory inputs initial first second :
  wb_eval_from cfg ctx memory inputs initial (first ++ second) =
  wb_eval_from cfg ctx memory inputs (wb_eval_from cfg ctx memory inputs initial first) second.
Proof.
  revert initial; induction first as [|instruction rest IH]; intros initial;
    cbn [app wb_eval_from]; [reflexivity|apply IH].
Qed.

Lemma opc_wb_length cfg ctx memory inputs initial instructions :
  length (wb_eval_from cfg ctx memory inputs initial instructions) = length initial + length instructions.
Proof.
  revert initial; induction instructions as [|instruction rest IH]; intros initial; cbn [wb_eval_from length].
  - lia.
  - rewrite IH,length_app; cbn [length]; lia.
Qed.

Lemma opc_wb_prefix cfg ctx memory inputs instructions k :
  k <= length instructions ->
  firstn k (wb_eval cfg ctx memory inputs instructions) =
  wb_eval cfg ctx memory inputs (firstn k instructions).
Proof.
  intros K; unfold wb_eval.
  rewrite <- (firstn_skipn k instructions) at 1.
  rewrite opc_wb_append.
  destruct (wb_eval_from_extends cfg ctx memory inputs (skipn k instructions)
    (wb_eval_from cfg ctx memory inputs [] (firstn k instructions))) as [tail E].
  rewrite E,firstn_app.
  assert (Length : length (wb_eval_from cfg ctx memory inputs [] (firstn k instructions)) = k).
  { rewrite opc_wb_length,length_firstn; cbn [length]; lia. }
  rewrite <-Length at 1; rewrite firstn_all.
  rewrite Length,Nat.sub_diag; cbn [firstn]; apply app_nil_r.
Qed.

Lemma opc_wb_value_at cfg ctx memory inputs instructions k :
  k < length instructions ->
  nth k (wb_eval cfg ctx memory inputs instructions) wb_default =
  wb_total cfg ctx memory inputs (firstn k (wb_eval cfg ctx memory inputs instructions))
    (nth k instructions (WbLoad 0 (WbIn 0))).
Proof.
  intros K.
  assert (Present : nth_error instructions k <> None) by (apply nth_error_Some; lia).
  destruct (nth_error instructions k) as [instruction|] eqn:At; [|contradiction].
  pose proof (nth_error_nth _ _ (WbLoad 0 (WbIn 0)) At) as Value.
  apply nth_error_split in At as [prefix [tail [Code Length]]].
  rewrite Value,(opc_wb_prefix cfg ctx memory inputs instructions k) by lia.
  subst instructions k.
  assert (Prefix : firstn (length prefix) (prefix ++ instruction :: tail) = prefix).
  { rewrite firstn_app,firstn_all,Nat.sub_diag; cbn [firstn]; apply app_nil_r. }
  rewrite Prefix; unfold wb_eval; rewrite opc_wb_append; cbn [wb_eval_from].
  set (state := wb_eval_from cfg ctx memory inputs [] prefix).
  destruct (wb_eval_from_extends cfg ctx memory inputs tail
    (state ++ [wb_total cfg ctx memory inputs state instruction])) as [rest E].
  rewrite E,<-app_assoc.
  assert (Length : length state = length prefix) by (unfold state; apply opc_wb_length).
  rewrite app_nth2 by lia.
  rewrite Length,Nat.sub_diag; reflexivity.
Qed.

Definition opc65_serial_tap_inputs position lane row view bias carry :=
  opc65_serial_address_inputs position (Z.of_nat lane) row ++ [view;bias;carry].

Lemma opc65_serial_tap_prefix cfg context memory position lane row view bias carry :
  wb_eval cfg context memory (opc65_serial_tap_inputs position lane row view bias carry)
    (firstn 11 opc_serial_tap_program) =
  wb_eval cfg context memory (opc65_serial_address_inputs position (Z.of_nat lane) row)
    (firstn 11 opc_serial_tap_program).
Proof. reflexivity. Qed.

Lemma opc_wb_nth_firstn A (values : list A) i j default :
  i < j -> nth i (firstn j values) default = nth i values default.
Proof.
  intros Less; apply Nat.ltb_lt in Less; now rewrite nth_firstn,Less.
Qed.

Definition opc65_ordered_bias_add (carry word bias : runtime_binding) :=
  wb_float_total Index64 opc_add32 [carry;wb_float_total Index64 opc_add32 [word;bias]].

Definition opc65_serial_index cfg context memory row position lane :=
  nth 10 (wb_eval cfg context memory (opc65_serial_address_inputs position (Z.of_nat lane) row)
    (firstn 11 opc_serial_tap_program)) wb_default.

Theorem opc65_serial_tap_value cfg context memory position lane row view bias carry :
  nth 13 (wb_eval cfg context memory (opc65_serial_tap_inputs position lane row view bias carry)
    opc_serial_tap_program) wb_default =
  opc65_ordered_bias_add carry
    (wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)) bias.
Proof.
  set (inputs := opc65_serial_tap_inputs position lane row view bias carry).
  set (values := wb_eval cfg context memory inputs opc_serial_tap_program).
  assert (At11 : nth 11 values wb_default =
    wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)).
  { unfold values; rewrite opc_wb_value_at by (cbn [opc_serial_tap_program length]; lia).
    change (wb_load_total cfg context memory view (nth 10 (firstn 11 values) wb_default) =
      wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)).
    unfold values; rewrite opc_wb_prefix by (cbn [opc_serial_tap_program length]; lia).
    unfold inputs,opc65_serial_index; now rewrite opc65_serial_tap_prefix. }
  assert (At12 : nth 12 values wb_default = wb_float_total Index64 opc_add32 [nth 11 values wb_default;bias]).
  { unfold values at 1; rewrite opc_wb_value_at by (cbn [opc_serial_tap_program length]; lia).
    change (wb_float_total Index64 opc_add32 [nth 11 (firstn 12 values) wb_default;bias] =
      wb_float_total Index64 opc_add32 [nth 11 values wb_default;bias]).
    now rewrite opc_wb_nth_firstn by lia. }
  unfold values at 1; rewrite opc_wb_value_at by (cbn [opc_serial_tap_program length]; lia).
  change (wb_float_total Index64 opc_add32 [carry;nth 12 (firstn 13 values) wb_default] =
    opc65_ordered_bias_add carry (wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)) bias).
  rewrite opc_wb_nth_firstn,At12,At11 by lia; reflexivity.
Qed.

Definition opc_inline_carry_operand lane :=
  if lane =? 0 then WbIn 3 else WbRes (4 * lane - 1).

Lemma opc65_inline_trace_instructions lane :
  lane < 16 ->
  nth (4 * lane + 1) opc_inline_window_program (WbLoad 0 (WbIn 0)) = WbLoad 0 (WbRes (4 * lane)) /\
  nth (4 * lane + 2) opc_inline_window_program (WbLoad 0 (WbIn 0)) = WbFloat opc_add32 [WbRes (4 * lane + 1);WbIn 1] /\
  nth (4 * lane + 3) opc_inline_window_program (WbLoad 0 (WbIn 0)) = WbFloat opc_add32 [opc_inline_carry_operand lane; WbRes (4 * lane + 2)].
Proof. intros Lane; do 16 (destruct lane as [|lane]; [repeat split; reflexivity|]); lia. Qed.

Definition opc65_inline_values cfg context memory view bias seed row position :=
  wb_eval cfg context memory (opc65_inline_address_inputs view bias seed row position) opc_inline_window_program.

Definition opc65_inline_carry (values : list runtime_binding) seed lane :=
  if lane =? 0 then seed else nth (4 * lane - 1) values wb_default.

Theorem opc65_inline_tap_value cfg context memory view bias seed row position lane :
  (0 <= position < 9025)%Z -> lane < 16 -> (0 <= row < 1195409408)%Z ->
  let values := opc65_inline_values cfg context memory view bias seed row position in
  opc65_inline_carry values seed (S lane) =
  opc65_ordered_bias_add (opc65_inline_carry values seed lane)
    (wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)) bias.
Proof.
  intros Position Lane Row.
  cbn zeta; unfold opc65_inline_values.
  remember (opc65_inline_address_inputs view bias seed row position) as inputs eqn:Inputs.
  remember (wb_eval cfg context memory inputs opc_inline_window_program) as values eqn:Trace.
  assert (Length : length opc_inline_window_program = 64) by reflexivity.
  assert (View : nth 0 inputs wb_default = view) by (rewrite Inputs; reflexivity).
  assert (BiasInput : nth 1 inputs wb_default = bias) by (rewrite Inputs; reflexivity).
  assert (Seed : nth 3 inputs wb_default = seed) by (rewrite Inputs; reflexivity).
  destruct (opc65_inline_trace_instructions lane Lane) as [Load [Bias Carry]].
  assert (Address : nth (4 * lane) values wb_default = opc65_serial_index cfg context memory row position lane).
  { rewrite Trace at 1; rewrite opc_wb_value_at by lia.
    rewrite Inputs at 1; unfold opc65_serial_index; symmetry; apply opc65_tap_index_words_agree; assumption. }
  assert (Loaded : nth (4 * lane + 1) values wb_default =
   wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)).
  { rewrite Trace at 1; rewrite opc_wb_value_at by lia.
    rewrite <- Trace,Load; cbn [wb_total wb_get].
    rewrite opc_wb_nth_firstn by lia.
    now rewrite Address,View. }
  assert (Biased : nth (4 * lane + 2) values wb_default = wb_float_total Index64 opc_add32 [nth (4 * lane + 1) values wb_default;bias]).
  { rewrite Trace at 1; rewrite opc_wb_value_at by lia.
    rewrite <- Trace,Bias; cbn [wb_total map wb_get].
    rewrite opc_wb_nth_firstn by lia; now rewrite BiasInput. }
  assert (Operand : wb_get inputs (firstn (4 * lane + 3) values) (opc_inline_carry_operand lane) =
    opc65_inline_carry values seed lane).
  { unfold opc65_inline_carry,opc_inline_carry_operand.
    destruct (lane =? 0); cbn [wb_get]; [exact Seed|].
    now rewrite opc_wb_nth_firstn by lia. }
  unfold opc65_inline_carry at 1; cbn [Nat.eqb].
  replace (4 * S lane - 1) with (4 * lane + 3) by lia.
  rewrite Trace at 1; rewrite opc_wb_value_at by lia.
  rewrite <- Trace,Carry; cbn [wb_total map wb_get].
  rewrite opc_wb_nth_firstn by lia.
  rewrite Operand,Biased,Loaded; reflexivity.
Qed.

Fixpoint opc65_serial_accumulation cfg context memory view bias seed row position lanes :=
  match lanes with
  | O => seed
  | S lane =>
      opc65_ordered_bias_add (opc65_serial_accumulation cfg context memory view bias seed row position lane)
        (wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)) bias
  end.

Theorem opc65_inline_window_carry cfg context memory view bias seed row position lanes :
  (0 <= position < 9025)%Z -> lanes <= 16 -> (0 <= row < 1195409408)%Z ->
  opc65_inline_carry (opc65_inline_values cfg context memory view bias seed row position) seed lanes =
  opc65_serial_accumulation cfg context memory view bias seed row position lanes.
Proof.
  intros Position Lanes Row; induction lanes as [|lane IH]; [reflexivity|].
  rewrite opc65_inline_tap_value by lia.
  cbn [opc65_serial_accumulation]; rewrite IH by lia; reflexivity.
Qed.

Lemma opc_serial_trace_lengths root ids results body :
  opc_tap_trace_check root 382 false ids results body = true -> length ids = 11 /\ length results = 14.
Proof.
  unfold opc_tap_trace_check; cbn beta iota zeta.
  repeat rewrite andb_true_iff.
  intros [[[I R] _] _]; now rewrite Nat.eqb_eq in I,R.
Qed.

Theorem opc65_serial_region_carry root ids results body cfg context fuel env memory final
    position lane row view bias carry values :
  check_execution_context Index64 context = Returned tt ->
  opc_tap_trace_check root 382 false ids results body = true ->
  (forall k, k < length ids -> env (nth k ids 0) =
     Some (nth k (opc65_serial_tap_inputs position lane row view bias carry) wb_default)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo (RegionEnd YieldExit [nth 13 results 0]) body) env memory = Returned (values,final) ->
  values = [opc65_ordered_bias_add carry
    (wb_load_total cfg context memory view (opc65_serial_index cfg context memory row position lane)) bias] /\
  final = memory.
Proof.
  intros Context Check Bound Execute.
  pose proof (opc_serial_trace_lengths _ _ _ _ Check) as [I R].
  assert (InputLength : length (opc65_serial_tap_inputs position lane row view bias carry) = length ids)
    by (rewrite I; reflexivity).
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Execute)
    as [remaining [local [middle [Prefix Tail]]]].
  destruct (opc_tap_trace_execution root 382 false cfg context ids
    (opc65_serial_tap_inputs position lane row view bias carry) results body fuel env memory remaining local middle
    Context InputLength Check Bound Prefix) as [Frame [Outputs _]].
  assert (End : final = middle /\ lookup_bindings local [nth 13 results 0] = Returned values)
    by (eapply yield_end_returned; eassumption).
  destruct End as [Final Lookup].
  cbn [lookup_bindings] in Lookup.
  rewrite Outputs in Lookup by lia; cbn [bind_execution] in Lookup.
  rewrite opc65_serial_tap_value in Lookup.
  injection Lookup as <-; split; [reflexivity|now rewrite Final,Frame].
Qed.

(** Track one exact carry through a unit loop. Keeping the carry family
    abstract prevents reducing the floating payload while exposing bounds. *)
Lemma opc_single_carry_loop (A : Type) check (body : typed_loop_body A) fuel count first
    (carry : nat -> A) values memory final :
  first <= count ->
  (forall lane values after, lane < count -> body (Z.of_nat lane) [carry lane] memory = Returned (values,after) ->
    values = [carry (S lane)] /\ after = memory) ->
  run_typed_for fuel Index64 check body (Z.of_nat first) (Z.of_nat count) 1%Z [carry first] memory =
    Returned (values,final) ->
  values = [carry count] /\ final = memory.
Proof.
  revert first values final; induction fuel as [|fuel IH]; intros first values final First Step Execute;
    destruct (Nat.eq_dec first count) as [->|Active].
  - rewrite run_typed_for_zero_iterations in Execute by lia; injection Execute as <- <-; auto.
  - rewrite run_typed_for_exhausted in Execute by lia; discriminate.
  - rewrite run_typed_for_zero_iterations in Execute by lia; injection Execute as <- <-; auto.
  - assert (Live : (Z.of_nat first <? Z.of_nat count)%Z = true) by (apply Z.ltb_lt; lia).
    cbn [run_typed_for] in Execute; rewrite Live in Execute.
    destruct (signed_index_rangeb Index64 (Z.of_nat first + 1)%Z); try discriminate.
    unfold check_typed_region_result in Execute.
    destruct (body (Z.of_nat first) [carry first] memory) as [[next after]| | | |] eqn:Body;
      cbn [bind_execution] in Execute; try discriminate.
    destruct (Step first next after ltac:(lia) Body) as [-> ->].
    destruct (check _) in Execute; cbn [bind_execution] in Execute; try discriminate.
    replace (Z.of_nat first + 1)%Z with (Z.of_nat (S first)) in Execute by lia.
    apply (IH (S first) values final); [lia|exact Step|exact Execute].
Qed.

Theorem opc65_serial_loop_carry cfg context position row view bias seed body fuel first values memory final :
  first <= 16 ->
  (forall lane carry initial values after, lane < 16 -> body (Z.of_nat lane) [carry] initial = Returned (values,after) ->
    values = [opc65_ordered_bias_add carry
      (wb_load_total cfg context initial view (opc65_serial_index cfg context initial row position lane)) bias] /\
    after = initial) ->
  run_typed_for fuel Index64 (runtime_arguments_check Index64 [FloatingType Binary32]) body
    (Z.of_nat first) 16%Z 1%Z [opc65_serial_accumulation cfg context memory view bias seed row position first] memory =
    Returned (values,final) ->
  values = [opc65_serial_accumulation cfg context memory view bias seed row position 16] /\ final = memory.
Proof.
  intros First Step Execute.
  apply (opc_single_carry_loop runtime_binding (runtime_arguments_check Index64 [FloatingType Binary32]) body fuel 16 first
    (opc65_serial_accumulation cfg context memory view bias seed row position) values memory final);
    [exact First| |exact Execute].
  intros lane next after Lane Run; exact (Step lane _ _ _ _ Lane Run).
Qed.

Lemma opc_inline_carry_sixteen values seed :
  opc65_inline_carry values seed 16 = nth 63 values wb_default.
Proof. reflexivity. Qed.

Local Opaque wb_eval wb_eval_from wb_total.
Theorem opc65_inline_region_carry root ids results body cfg context fuel env memory remaining local final
    position row view bias seed :
  check_execution_context Index64 context = Returned tt ->
  (0 <= position < 9025)%Z -> (0 <= row < 1195409408)%Z ->
  opc_tap_trace_check root 382 true ids results body = true ->
  (forall k, k < length ids -> env (nth k ids 0) =
     Some (nth k (opc65_inline_address_inputs view bias seed row position) wb_default)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory = Returned (remaining,(local,final)) ->
  local (nth 63 results 0) = Some (opc65_serial_accumulation cfg context memory view bias seed row position 16) /\
  final = memory.
Proof.
  intros Context Position Row Check Bound Execute.
  assert (Lengths : length ids = 20 /\ length results = 64).
  { unfold opc_tap_trace_check in Check; cbn beta iota zeta in Check.
    repeat rewrite andb_true_iff in Check.
    destruct Check as [[[I R] _] _]; now rewrite Nat.eqb_eq in I,R. }
  destruct Lengths as [I R].
  assert (InputLength : length (opc65_inline_address_inputs view bias seed row position) = length ids)
    by (rewrite I; reflexivity).
  destruct (opc_tap_trace_execution root 382 true cfg context ids
    (opc65_inline_address_inputs view bias seed row position) results body fuel env memory remaining local final
    Context InputLength Check Bound Execute) as [Frame [Outputs _]].
  pose proof (opc65_inline_window_carry cfg context memory view bias seed row position 16
    Position (Nat.le_refl 16) Row) as Carry.
  rewrite opc_inline_carry_sixteen in Carry.
  unfold opc65_inline_values in Carry.
  exact (conj (eq_trans (Outputs 63 ltac:(lia)) (f_equal (@Some runtime_binding) Carry)) Frame).
Qed.

Theorem opc65_serial_accumulation_frame cfg context first second layout bias seed row position lanes :
  (0 <= position < 9025)%Z -> lanes <= 16 -> (0 <= row < 1195409408)%Z ->
  allocation_agree first second (view_allocation layout) ->
  opc65_serial_accumulation cfg context first (FloatingMemrefBinding Binary32 layout) bias seed row position lanes =
  opc65_serial_accumulation cfg context second (FloatingMemrefBinding Binary32 layout) bias seed row position lanes.
Proof.
  intros Position Lanes Row Frame; induction lanes as [|lane IH]; [reflexivity|].
  cbn [opc65_serial_accumulation]; rewrite IH by lia.
  unfold opc65_serial_index.
  rewrite !opc65_serial_address_evaluates by lia.
  cbn [opc_index_word wb_load_total].
  unfold tc_load_word.
  rewrite (runtime_load_agree Index64 cfg (execution_access_context context) first second
    (FloatingMemrefBinding Binary32 layout) layout _ eq_refl Frame).
  reflexivity.
Qed.
