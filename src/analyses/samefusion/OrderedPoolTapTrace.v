(** Two decoded programs for one #65 window. The materialized source loops
    over the taps; the inlined source expands the same sixteen loads and
    ordered FP32 additions. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding
  RuntimeMemory Scalar ScalarOps ScalarSemantics StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexMemory StencilPoolingFusion OrderedPoolSourceFold.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvValues.
From Kcert.Analyses.winograd Require Import WinogradBlock.
Import ListNotations.
Open Scope nat_scope.

(** Inputs to the materialized tap are its position, pooled width, lane,
    window width, height stride, width stride, input width, plane base,
    input view, bias and carry. *)
Definition opc_serial_tap_program : list wb_instr :=
  [WbScalar (tc_index_op DivU) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op RemU) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op DivU) [WbIn 2;WbIn 3];
   WbScalar (tc_index_op RemU) [WbIn 2;WbIn 3];
   WbScalar (tc_index_op Mul) [WbRes 0;WbIn 4];
   WbScalar (tc_index_op Add) [WbRes 4;WbRes 2];
   WbScalar (tc_index_op Mul) [WbRes 1;WbIn 5];
   WbScalar (tc_index_op Add) [WbRes 6;WbRes 3];
   WbScalar (tc_index_op Mul) [WbRes 5;WbIn 6];
   WbScalar (tc_index_op Add) [WbRes 8;WbRes 7];
   WbScalar (tc_index_op Add) [WbIn 7;WbRes 9];
   WbLoad 8 (WbRes 10);
   WbFloat opc_add32 [WbRes 11;WbIn 9];
   WbFloat opc_add32 [WbIn 10;WbRes 12]].

(** Inputs to the unrolled window are its view, bias, window base, +0
    seed and sixteen row-major tap offsets. *)
Definition opc_inline_tap_program lane : list wb_instr :=
  let first := 4 * lane in
  let carry := if lane =? 0 then WbIn 3 else WbRes (first - 1) in
  [WbScalar (tc_index_op Add) [WbIn 2;WbIn (4 + lane)];
   WbLoad 0 (WbRes first);
   WbFloat opc_add32 [WbRes (first + 1);WbIn 1];
   WbFloat opc_add32 [carry;WbRes (first + 2)]].

Definition opc_inline_window_program := flat_map opc_inline_tap_program (seq 0 16).

Definition opc_tap_literals (inline : bool) width :=
  if inline then map (fun lane => (4 + lane, (lane / 4) * width + (lane mod 4))) (seq 0 16)
  else [(1,width / 4); (3,4); (4,4); (5,4); (6,width)].

Definition opc_tap_literals_check root inline width inputs :=
  forallb (fun '(slot,value) => tc_constant_is root (nth slot inputs 0) Index (Z.of_nat value))
    (opc_tap_literals inline width).

Definition opc_tap_trace_check root width (inline : bool) inputs results body :=
  let program := if inline then opc_inline_window_program else opc_serial_tap_program in
  Nat.eqb (length inputs) (if inline then 20 else 11) &&
  Nat.eqb (length results) (length program) &&
  opc_tap_literals_check root inline width inputs &&
  instructions_eqb (map tc_erase body) (wb_instructions inputs results program).

Lemma opc_tap_trace_literal root width inline inputs results body slot value :
  opc_tap_trace_check root width inline inputs results body = true ->
  In (slot,value) (opc_tap_literals inline width) ->
  tc_constant_is root (nth slot inputs 0) Index (Z.of_nat value) = true.
Proof.
  unfold opc_tap_trace_check,opc_tap_literals_check.
  cbn zeta; repeat rewrite andb_true_iff; rewrite forallb_forall.
  intros [[[_ _] Literals] _] Member.
  exact (Literals (slot,value) Member).
Qed.

Theorem opc_tap_trace_execution root width (inline : bool) cfg context inputs ins results body fuel env memory remaining local final :
  let program := if inline then opc_inline_window_program else opc_serial_tap_program in
  check_execution_context Index64 context = Returned tt ->
  length ins = length inputs ->
  opc_tap_trace_check root width inline inputs results body = true ->
  (forall k, k < length inputs -> env (nth k inputs 0) = Some (nth k ins wb_default)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory = Returned (remaining,(local,final)) ->
  final = memory /\
  (forall k, k < length results ->
    local (nth k results 0) = Some (nth k (wb_eval cfg context memory ins program) wb_default)) /\
  (forall k, k < length results ->
    wb_load_ok cfg context memory ins (firstn k (wb_eval cfg context memory ins program))
      (nth k program (WbLoad 0 (WbIn 0))) (nth k (wb_eval cfg context memory ins program) wb_default)).
Proof.
  intros program Context InputLength Check Bound Run.
  unfold opc_tap_trace_check in Check; fold program in Check.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[Inputs Results] Literals] Body]; apply Nat.eqb_eq in Inputs,Results.
  apply instructions_eqb_sound in Body.
  assert (Well : wb_wellformed (length inputs) program = true).
  { rewrite Inputs; unfold program; destruct inline; reflexivity. }
  destruct (wb_execution cfg context Context inputs ins results InputLength program
    body fuel env memory remaining local final Well (eq_sym Results) Body Bound Run)
    as [Frame [_ [Values Loads]]].
  tauto.
Qed.

Definition opc_bias_tap_word iw cfg ctx view index bias carry memory :=
  bind_execution (eval_runtime_memref_load iw cfg ctx memory view [Bits Index index]) (fun loaded =>
  bind_execution (opc_add_combine cfg iw [loaded] bias) (fun biased =>
    match biased with [word] => opc_add_combine cfg iw [carry] word | _ => Returned [] end)).

Theorem opc_bias_tap_frame iw cfg ctx first second binding view width row position lane bias carry :
  runtime_view_layout binding = Some view ->
  allocation_agree first second (view_allocation view) ->
  opc_bias_tap_word iw cfg ctx binding (Z.of_nat (spf65_serial_tap_address width row position lane)) bias carry first =
  opc_bias_tap_word iw cfg ctx binding (Z.of_nat (spf65_inline_tap_address width row position lane)) bias carry second.
Proof.
  intros Layout Frame; rewrite spf65_tap_addresses_agree; unfold opc_bias_tap_word.
  rewrite (runtime_load_agree _ _ _ _ _ _ _ _ Layout Frame); reflexivity.
Qed.

Definition opc_window_tap_fold iw cfg ctx binding (address : nat -> nat) bias seed memory :=
  fold_left (fun state lane =>
    bind_execution state (fun value =>
      match value with
      | [carry] => opc_bias_tap_word iw cfg ctx binding (Z.of_nat (address lane)) bias carry memory
      | _ => Returned []
      end)) (seq 0 16) (Returned [seed]).

Theorem opc_ordered_tap_trace_exact iw cfg ctx first second binding view width row position bias seed :
  runtime_view_layout binding = Some view ->
  allocation_agree first second (view_allocation view) ->
  opc_window_tap_fold iw cfg ctx binding (spf65_serial_tap_address width row position) bias seed first =
  opc_window_tap_fold iw cfg ctx binding (spf65_inline_tap_address width row position) bias seed second.
Proof.
  intros Layout Frame; unfold opc_window_tap_fold.
  apply tg_fold_left_ext_in; intros [values| | | |] lane Member; cbn [bind_execution]; try reflexivity.
  destruct values as [|carry [|value tail]]; try reflexivity.
  eapply opc_bias_tap_frame; eassumption.
Qed.

Definition opc_index_word value := ScalarBinding (Bits Index value).

Lemma opc_index64_small value :
  (0 <= value < 2^63)%Z ->
  make_bits Index64 Index value = Bits Index value.
Proof.
  intros Bound; unfold make_bits; rewrite normalize_bits_small; [reflexivity|].
  change (0 <= value < 18446744073709551616)%Z; lia.
Qed.

Definition opc65_serial_address_inputs position lane row :=
  map opc_index_word [position;95;lane;4;4;4;382;row]%Z.

Theorem opc65_serial_address_evaluates cfg context memory position lane row :
  (0 <= position < 9025)%Z -> (0 <= lane < 16)%Z -> (0 <= row < 1195409408)%Z ->
  nth 10 (wb_eval cfg context memory (opc65_serial_address_inputs position lane row)
    (firstn 11 opc_serial_tap_program)) wb_default =
  opc_index_word (row + ((position / 95) * 4 + lane / 4) * 382 + ((position mod 95) * 4 + lane mod 4))%Z.
Proof.
  intros Position Lane Row.
  assert (H : (0 <= position / 95 < 95)%Z)
    by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (W : (0 <= position mod 95 < 95)%Z) by (apply Z.mod_pos_bound; lia).
  assert (KH : (0 <= lane / 4 < 4)%Z)
    by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (KW : (0 <= lane mod 4 < 4)%Z) by (apply Z.mod_pos_bound; lia).
  repeat (progress cbn [opc65_serial_address_inputs opc_index_word opc_serial_tap_program firstn wb_eval wb_eval_from
    wb_total wb_scalar_total wb_scalars wb_get wb_binary_supportedb wb_binary tc_index_op tc_op
    scalar_instruction scalar_result map nth app] || rewrite opc_index64_small by lia).
  unfold opc_index_word.
  f_equal; f_equal; lia.
Qed.

Definition opc65_inline_base row position :=
  (row + (position / 95) * (4 * 382) + (position mod 95) * 4)%Z.

Definition opc65_inline_offset (lane : nat) :=
  (Z.of_nat lane / 4 * 382 + Z.of_nat lane mod 4)%Z.

Definition opc65_inline_address_inputs binding bias seed row position :=
  [binding;bias;opc_index_word (opc65_inline_base row position);seed] ++
  map (fun lane => opc_index_word (opc65_inline_offset lane)) (seq 0 16).

Lemma opc65_inline_address_instruction lane :
  lane < 16 ->
  nth (4 * lane) opc_inline_window_program (WbLoad 0 (WbIn 0)) =
  WbScalar (tc_index_op Add) [WbIn 2;WbIn (4 + lane)].
Proof. intros Lane; do 16 (destruct lane as [|lane]; [reflexivity|]); lia. Qed.

Lemma opc65_inline_offset_input binding bias seed row position lane :
  lane < 16 ->
  nth (4 + lane) (opc65_inline_address_inputs binding bias seed row position) wb_default =
    opc_index_word (opc65_inline_offset lane).
Proof. intros Lane; do 16 (destruct lane as [|lane]; [reflexivity|]); lia. Qed.

Theorem opc65_inline_address_evaluates cfg context memory binding bias seed row position lane values :
  (0 <= position < 9025)%Z -> lane < 16 -> (0 <= row < 1195409408)%Z ->
  wb_total cfg context memory (opc65_inline_address_inputs binding bias seed row position) values
     (nth (4 * lane) opc_inline_window_program (WbLoad 0 (WbIn 0))) =
  opc_index_word (opc65_inline_base row position + opc65_inline_offset lane)%Z.
Proof.
  intros Position Lane Row.
  rewrite opc65_inline_address_instruction by exact Lane.
  cbn [wb_total map wb_get]; rewrite opc65_inline_offset_input by exact Lane.
  change (wb_scalar_total Index64 (tc_index_op Add)
    [opc_index_word (opc65_inline_base row position); opc_index_word (opc65_inline_offset lane)] =
     opc_index_word (opc65_inline_base row position + opc65_inline_offset lane)%Z).
  cbn [wb_scalar_total wb_scalars opc_index_word tc_index_op tc_op scalar_instruction scalar_result
    wb_binary_supportedb wb_binary].
  assert (H : (0 <= position / 95 < 95)%Z)
    by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (W : (0 <= position mod 95 < 95)%Z) by (apply Z.mod_pos_bound; lia).
  assert (KH : (0 <= Z.of_nat lane / 4 < 4)%Z)
    by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (KW : (0 <= Z.of_nat lane mod 4 < 4)%Z) by (apply Z.mod_pos_bound; lia).
  rewrite opc_index64_small by (unfold opc65_inline_base,opc65_inline_offset; lia).
  reflexivity.
Qed.

Theorem opc65_tap_index_words_agree cfg context memory binding bias seed row position lane values :
  (0 <= position < 9025)%Z -> lane < 16 -> (0 <= row < 1195409408)%Z ->
  nth 10 (wb_eval cfg context memory (opc65_serial_address_inputs position (Z.of_nat lane) row)
    (firstn 11 opc_serial_tap_program)) wb_default =
  wb_total cfg context memory (opc65_inline_address_inputs binding bias seed row position) values
    (nth (4 * lane) opc_inline_window_program (WbLoad 0 (WbIn 0))).
Proof.
  intros Position Lane Row.
  rewrite opc65_serial_address_evaluates, opc65_inline_address_evaluates by lia.
  unfold opc65_inline_base,opc65_inline_offset; f_equal; lia.
Qed.
