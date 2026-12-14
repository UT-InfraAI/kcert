(** * Executable quotient arithmetic establishes group and tail headers.
    The proof uses the existing unsigned index division semantics.
    Caller values remain unchanged through every fresh pure binding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission prefix.PurePrefix prefix.ConstantPrefixBindings admission.IndexQuotientAdmission vector.VectorGroupIndices.
From Kcert.Forms.loop_vectorize Require Import VectorGroupHeader.
From Kcert.Forms.loop_vectorize Require Import Decoded.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_index_quotient_binding : forall iw context result numerator divisor n d env local,
  check_execution_context iw context=Returned tt ->
  env numerator=Some (ScalarBinding (Bits Index n)) -> env divisor=Some (ScalarBinding (Bits Index d)) ->
  0<=n<scalar_half iw Index -> 0<d<scalar_half iw Index ->
  eval_pure_instruction iw context (ScalarInstruction result index_quotient_operation [numerator;divisor]) env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (n/d))).
Proof.
  intros iw context result numerator divisor n d env local Hcontext Bn Bd Hn Hd E.
  assert (Hnw:value_well_formed iw (Bits Index n)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
  assert (Hdw:value_well_formed iw (Bits Index d)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
  assert (Hqw:value_well_formed iw (Bits Index (n/d))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);split.
    - apply Z.div_pos;lia.
    - eapply Z.le_lt_trans with (m:=n);[apply Z.div_le_upper_bound;nia|lia]. }
  unfold eval_pure_instruction in E;rewrite Hcontext in E;cbn [lookup_scalars bind_execution] in E.
  rewrite Bn,Bd in E;cbn [bind_execution] in E;rewrite (index_quotient_eval iw n d Hnw Hdw ltac:(lia)) in E.
  unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hqw) in E;cbn [bind_execution] in E.
  eapply bind_fresh_lookup;exact E.
Qed.

Lemma vector_index_prefix_constants_app : forall first second,
  index_prefix_constants (first++second)=index_prefix_constants first++index_prefix_constants second.
Proof.
  induction first as [|instruction rest IH];intros second;cbn [app index_prefix_constants];[reflexivity|].
  destruct (index_constant_binding instruction);rewrite IH;reflexivity.
Qed.
Lemma vector_constant_seq_constants : forall fresh start count,
  index_prefix_constants (map (fun lane=>ScalarInstruction (fresh+lane)%nat (vector_index_constant_operation (Z.of_nat lane)) [])
    (seq start count))=map (fun lane=>((fresh+lane)%nat,Z.of_nat lane)) (seq start count).
Proof.
  intros fresh start count;revert start;induction count as [|count IH];intros start;cbn [seq map index_prefix_constants];
    [reflexivity|rewrite IH;reflexivity].
Qed.

Theorem vector_outer_prefix_constant_present : forall width fresh upper owner lane,
  (lane<=width)%nat -> In ((fresh+lane)%nat,Z.of_nat lane)
    (index_prefix_constants (vector_decoded_outer_prefix width fresh upper owner)).
Proof.
  intros width fresh upper owner lane Hlane;unfold vector_decoded_outer_prefix.
  rewrite vector_index_prefix_constants_app,vector_constant_seq_constants;apply in_or_app;left.
  apply in_map_iff;exists lane;split;[reflexivity|apply in_seq;lia].
Qed.

Theorem vector_outer_prefix_bindings : forall width fresh upper owner iw context first final n start,
  check_execution_context iw context=Returned tt ->
  first upper=Some (ScalarBinding (Bits Index n)) -> first owner=Some (ScalarBinding (Bits Index start)) ->
  (0<width)%nat -> Z.of_nat width<scalar_half iw Index ->
  0<=n<scalar_half iw Index -> 0<=start<scalar_half iw Index -> Z.of_nat width*(n/Z.of_nat width)+start<scalar_half iw Index ->
  eval_pure_prefix iw context (vector_decoded_outer_prefix width fresh upper owner) first=Returned final ->
  final (fresh+width+1)%nat=Some (ScalarBinding (Bits Index (n/Z.of_nat width))) /\
  final (fresh+width+2)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width)))) /\
  final (fresh+width+3)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width)+start))) /\
  vector_constant_bindings (vector_decoded_constants width fresh) 0 final /\
  final (fresh+width)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width))).
Proof.
  intros width fresh upper owner iw context first final n start Hcontext Bn Bstart Hpositive Hwidth Hn Hstart Hlast E.
  pose (constants:=map (fun lane=>ScalarInstruction (fresh+lane)%nat (vector_index_constant_operation (Z.of_nat lane)) [])
    (seq 0 (S width))).
  pose proof (index_half_modulus iw) as Hhalf.
  assert (Hconstant_value:forall lane,(lane<=width)%nat -> make_bits iw Index (Z.of_nat lane)=Bits Index (Z.of_nat lane)).
  { intros lane Hlane;unfold make_bits;rewrite normalize_bits_small;[reflexivity|unfold value_well_formed;lia]. }
  unfold vector_decoded_outer_prefix in E;fold constants in E;rewrite pure_prefix_append in E.
  destruct (eval_pure_prefix iw context constants first) as [common|r| |r|r] eqn:Econstants;cbn [bind_execution] in E;try discriminate.
  assert (Ccommon:forall lane,(lane<=width)%nat ->
    common (fresh+lane)%nat=Some (ScalarBinding (Bits Index (Z.of_nat lane)))).
  { intros lane Hlane;rewrite <-(Hconstant_value lane Hlane);eapply index_prefix_constant_runtime;[|exact Econstants].
    unfold constants;rewrite vector_constant_seq_constants;apply in_map_iff;exists lane;split;[reflexivity|apply in_seq;lia]. }
  assert (Bfour:common (fresh+width)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width)))) by (apply Ccommon;lia).
  assert (Ncommon:common upper=Some (ScalarBinding (Bits Index n))) by (eapply pure_prefix_preserves_existing;[exact Econstants|exact Bn]).
  cbn [eval_pure_prefix] in E.
  destruct (eval_pure_instruction _ _ _ common) as [quotient|r| |r|r] eqn:Eq;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ quotient) as [tail|r| |r|r] eqn:Et;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ tail) as [after|r| |r|r] eqn:Estart;cbn [bind_execution] in E;try discriminate;inversion E;subst final.
  assert (Q:quotient (fresh+width+1)%nat=Some (ScalarBinding (Bits Index (n/Z.of_nat width)))).
  { eapply vector_index_quotient_binding;[exact Hcontext|exact Ncommon|exact Bfour|exact Hn|lia|exact Eq]. }
  assert (Hq:0<=n/Z.of_nat width<scalar_half iw Index).
  { split;[apply Z.div_pos;lia|eapply Z.le_lt_trans with (m:=n);[apply Z.div_le_upper_bound;nia|lia]]. }
  assert (Ht:Z.of_nat width*(n/Z.of_nat width)<scalar_half iw Index) by lia.
  assert (T:tail (fresh+width+2)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width))))).
  { replace (Z.of_nat width*(n/Z.of_nat width)) with ((n/Z.of_nat width)*Z.of_nat width) by ring.
    eapply vector_index_product_binding;[exact Hcontext|exact Q|
      eapply pure_instruction_preserves_existing;[exact Eq|exact Bfour]|exact Hq|lia|nia|exact Et]. }
  assert (S:after (fresh+width+3)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width)+start)))).
  { eapply vector_index_sum_binding;[exact Hcontext|exact T| |lia|lia|exact Hlast|exact Estart].
    eapply pure_instruction_preserves_existing;[exact Et|];eapply pure_instruction_preserves_existing;[exact Eq|].
    eapply pure_prefix_preserves_existing;[exact Econstants|exact Bstart]. }
  assert (Hlater:forall id binding,common id=Some binding -> after id=Some binding).
  { intros id binding B;eapply pure_instruction_preserves_existing;[exact Estart|];
      eapply pure_instruction_preserves_existing;[exact Et|];eapply pure_instruction_preserves_existing;[exact Eq|exact B]. }
  split;[eapply pure_instruction_preserves_existing;[exact Estart|];eapply pure_instruction_preserves_existing;[exact Et|exact Q]|].
  split;[eapply pure_instruction_preserves_existing;[exact Estart|exact T]|];split;[exact S|].
  split;[|apply Hlater;exact Bfour].
  intros lane id Eid;unfold vector_decoded_constants in Eid.
  rewrite nth_error_map,nth_error_seq in Eid;destruct (Nat.ltb lane width) eqn:Elane;[|discriminate].
  apply Nat.ltb_lt in Elane;cbn in Eid;inversion Eid;subst id;apply Hlater;apply Ccommon;lia.
Qed.
