(** Checked straight-line source prefixes for the original #65 plane, pool
    tile and channel reduction, including the compact materialized address. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingValue RuntimeBinding
  RuntimeMemory RuntimeTypes Scalar ScalarOps ScalarSemantics StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import OrderedPoolTapTrace SameIndexForm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import WinogradBlock.
Import ListNotations.
Open Scope nat_scope.

Definition opc_positional_check inputs results program body :=
  wb_wellformed (length inputs) program && Nat.eqb (length program) (length results) &&
  instructions_eqb (map tc_erase body) (wb_instructions inputs results program).

Lemma opc_positional_execution cfg context inputs ins results program body fuel env memory remaining local final :
  check_execution_context Index64 context = Returned tt ->
  length ins = length inputs ->
  opc_positional_check inputs results program body = true ->
  (forall k, k < length inputs -> env (nth k inputs 0) = Some (nth k ins wb_default)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory = Returned (remaining,(local,final)) ->
  final = memory /\
  (forall id value, env id = Some value -> local id = Some value) /\
  (forall k, k < length results -> local (nth k results 0) = Some (nth k (wb_eval cfg context memory ins program) wb_default)) /\
  (forall k, k < length results ->
    wb_load_ok cfg context memory ins (firstn k (wb_eval cfg context memory ins program))
      (nth k program (WbLoad 0 (WbIn 0))) (nth k (wb_eval cfg context memory ins program) wb_default)).
Proof.
  intros Context Inputs Check Bound Run.
  unfold opc_positional_check in Check; repeat rewrite andb_true_iff in Check.
  destruct Check as [[Well Length] Code]; apply Nat.eqb_eq in Length; apply instructions_eqb_sound in Code.
  exact (wb_execution cfg context Context inputs ins results Inputs program body fuel env memory remaining local final Well Length Code Bound Run).
Qed.

Definition opc65_pool_row_program :=
  [WbScalar (tc_index_op RemU) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op Mul) [WbIn 0;WbIn 2];
   WbScalar (tc_index_op Mul) [WbIn 0;WbIn 3]].

Definition opc65_separate_row_program :=
  [WbScalar (tc_index_op Mul) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op Mul) [WbIn 0;WbIn 2]].

Definition opc65_fused_position_program :=
  [WbScalar (tc_index_op DivU) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op RemU) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op Mul) [WbRes 0;WbIn 2];
   WbScalar (tc_index_op Mul) [WbRes 1;WbIn 3];
   WbScalar (tc_index_op Add) [WbRes 2;WbRes 3]].

Definition opc65_fused_window_header :=
  [WbScalar (tc_index_op Add) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op Mul) [WbRes 0;WbIn 2];
   WbScalar (tc_index_op Add) [WbRes 1;WbIn 3];
   WbLoad 4 (WbIn 1)].

Definition opc65_consumer_load_program :=
  [WbScalar (tc_index_op Mul) [WbIn 0;WbIn 1];
   WbScalar (tc_index_op Add) [WbIn 2;WbRes 0];
   WbScalar (tc_index_op Add) [WbRes 1;WbIn 3];
   WbLoad 4 (WbRes 2)].

Ltac opc_eval_index_values :=
  repeat (progress cbn [opc_index_word wb_eval wb_eval_from wb_total wb_scalar_total wb_scalars wb_get
    wb_binary_supportedb wb_binary tc_index_op tc_op scalar_instruction scalar_result map nth app] ||
    rewrite opc_index64_small by lia).

Theorem opc65_pool_row_values cfg context memory image channel :
  (0 <= image < 128)%Z -> (0 <= channel < 64)%Z ->
  wb_eval cfg context memory (map opc_index_word [(image*64+channel);64;145924;9025]%Z) opc65_pool_row_program =
  map opc_index_word [channel; (image*64+channel)*145924; (image*64+channel)*9025]%Z.
Proof.
  intros Image Channel.
  assert (B : ((image*64+channel) mod 64 = channel)%Z) by (symmetry; apply Z.mod_unique with (q:=image); lia).
  unfold opc65_pool_row_program; opc_eval_index_values.
  now rewrite B.
Qed.

Theorem opc65_separate_row_values cfg context memory image :
  (0 <= image < 128)%Z ->
  wb_eval cfg context memory (map opc_index_word [image;577600;9025]%Z) opc65_separate_row_program =
  map opc_index_word [image*577600;image*9025]%Z.
Proof. intros Image; unfold opc65_separate_row_program; opc_eval_index_values; reflexivity. Qed.

Theorem opc65_fused_row_values cfg context memory image :
  (0 <= image < 128)%Z ->
  wb_eval cfg context memory (map opc_index_word [image;64;9025]%Z) opc65_separate_row_program =
  map opc_index_word [image*64;image*9025]%Z.
Proof. intros Image; unfold opc65_separate_row_program; opc_eval_index_values; reflexivity. Qed.

Theorem opc65_fused_position_values cfg context memory position :
  (0 <= position < 9025)%Z ->
  wb_eval cfg context memory (map opc_index_word [position;95;1528;4]%Z) opc65_fused_position_program =
  map opc_index_word [position/95;position mod 95;position/95*1528;position mod 95*4;
   position/95*1528+position mod 95*4]%Z.
Proof.
  intros Position.
  assert (H : (0 <= position / 95 < 95)%Z) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (W : (0 <= position mod 95 < 95)%Z) by (apply Z.mod_pos_bound; lia).
  unfold opc65_fused_position_program; opc_eval_index_values; reflexivity.
Qed.

Theorem opc65_fused_header_values cfg context memory image channel position bias :
  (0 <= image < 128)%Z -> (0 <= channel < 64)%Z -> (0 <= position < 9025)%Z ->
  wb_eval cfg context memory
    (map opc_index_word [image*64;channel;145924;position/95*1528+position mod 95*4]%Z ++ [bias]) opc65_fused_window_header =
  map opc_index_word [(image*64+channel); (image*64+channel)*145924;
     opc65_inline_base ((image*64+channel)*145924) position]%Z ++
  [wb_load_total cfg context memory bias (opc_index_word channel)].
Proof.
  intros Image Channel Position.
  assert (H : (0 <= position / 95 < 95)%Z) by (split; [apply Z.div_pos|apply Z.div_lt_upper_bound]; lia).
  assert (W : (0 <= position mod 95 < 95)%Z) by (apply Z.mod_pos_bound; lia).
  unfold opc65_fused_window_header,opc65_inline_base; opc_eval_index_values.
  replace (((image*64+channel)*145924)+(position/95*1528+position mod 95*4))%Z with
    (((image*64+channel)*145924)+position/95*(4*382)+position mod 95*4)%Z by lia.
  reflexivity.
Qed.

Theorem opc65_consumer_load_values cfg context memory image channel position pooled :
  (0 <= image < 128)%Z -> (0 <= channel < 64)%Z -> (0 <= position < 9025)%Z ->
  wb_eval cfg context memory
    (map opc_index_word [channel;9025;image*577600;position]%Z ++ [pooled]) opc65_consumer_load_program =
  map opc_index_word [channel*9025; (image*64+channel)*9025; (image*64+channel)*9025+position]%Z ++
  [wb_load_total cfg context memory pooled (opc_index_word ((image*64+channel)*9025+position)%Z)].
Proof.
  intros Image Channel Position.
  unfold opc65_consumer_load_program; opc_eval_index_values.
  replace (image*577600+channel*9025)%Z with ((image*64+channel)*9025)%Z by lia.
  reflexivity.
Qed.
