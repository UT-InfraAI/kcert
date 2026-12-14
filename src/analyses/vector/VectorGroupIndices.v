(** * Exact runtime values for fixed lane-index arithmetic.
    Each transport group has its own arithmetic identifiers. Their values
    agree with separately renamed lane induction values under portable bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
  StructuredIR NormalizedVector.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission prefix.PurePrefix prefix.ConstantPrefixBindings.
Import ListNotations.
Open Scope Z_scope.

Definition vector_index_constant_operation value : scalar_operation :=
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Definition vector_group_index_prefix transport :=
  let base:=normalized_vector_fresh_base transport in
  let index:=normalized_vector_index transport in
  [ScalarInstruction base (vector_index_constant_operation 1) [];
   ScalarInstruction (base+1)%nat (vector_index_constant_operation 2) [];
   ScalarInstruction (base+2)%nat (vector_index_constant_operation 3) [];
   ScalarInstruction (base+3)%nat (index_arithmetic_operation IndexSum) [index;base];
   ScalarInstruction (base+4)%nat (index_arithmetic_operation IndexSum) [index;(base+1)%nat];
   ScalarInstruction (base+5)%nat (index_arithmetic_operation IndexSum) [index;(base+2)%nat]].

Theorem vector_index_sum_binding : forall iw context result first second index offset env local,
  check_execution_context iw context=Returned tt ->
  env first=Some (ScalarBinding (Bits Index index)) -> env second=Some (ScalarBinding (Bits Index offset)) ->
  0<=index -> 0<=offset -> index+offset<scalar_half iw Index ->
  eval_pure_instruction iw context
    (ScalarInstruction result (index_arithmetic_operation IndexSum) [first;second]) env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (index+offset))).
Proof.
  intros iw context result first second index offset env local Hcontext Efirst Esecond Hindex Hoffset Hsum E.
  assert (Hfirst:value_well_formed iw (Bits Index index)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hsecond:value_well_formed iw (Bits Index offset)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hvalue:value_well_formed iw (Bits Index (index+offset))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  unfold eval_pure_instruction in E;rewrite Hcontext in E;cbn [bind_execution lookup_scalars] in E.
  rewrite Efirst,Esecond in E;cbn [bind_execution] in E.
  rewrite (index_arithmetic_eval iw IndexSum index offset Hfirst Hsecond) in E.
  cbn [index_arithmetic_value bind_execution] in E.
  unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalue) in E.
  eapply bind_fresh_lookup;exact E.
Qed.

Theorem vector_group_prefix_preserves : forall transport iw context first final id binding,
  eval_pure_prefix iw context (vector_group_index_prefix transport) first=Returned final ->
  first id=Some binding -> final id=Some binding.
Proof. intros;eapply pure_prefix_preserves_existing;eassumption. Qed.

Theorem vector_group_index_values : forall transport iw context first final index,
  check_execution_context iw context=Returned tt ->
  first (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index)) ->
  0<=index -> index+3<scalar_half iw Index ->
  eval_pure_prefix iw context (vector_group_index_prefix transport) first=Returned final ->
  final (lane_zero (normalized_vector_indices transport))=Some (ScalarBinding (Bits Index index)) /\
  final (lane_one (normalized_vector_indices transport))=Some (ScalarBinding (Bits Index (index+1))) /\
  final (lane_two (normalized_vector_indices transport))=Some (ScalarBinding (Bits Index (index+2))) /\
  final (lane_three (normalized_vector_indices transport))=Some (ScalarBinding (Bits Index (index+3))).
Proof.
  intros transport iw context first final index Hcontext Hindex Hnonnegative Hbound E.
  pose proof E as Eprefix.
  unfold vector_group_index_prefix in E;cbn [eval_pure_prefix] in E.
  destruct (eval_pure_instruction _ _ _ first) as [e1|r| |r|r] eqn:E1;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e1) as [e2|r| |r|r] eqn:E2;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e2) as [e3|r| |r|r] eqn:E3;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e3) as [e4|r| |r|r] eqn:E4;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e4) as [e5|r| |r|r] eqn:E5;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e5) as [e6|r| |r|r] eqn:E6;cbn [bind_execution] in E;try discriminate.
  inversion E;subst final.
  assert (C1:e1 (normalized_vector_fresh_base transport)=Some (ScalarBinding (Bits Index 1))).
  { pose proof (index_constant_binding_runtime iw context
      (ScalarInstruction (normalized_vector_fresh_base transport) (vector_index_constant_operation 1) [])
      first e1 (normalized_vector_fresh_base transport) 1 eq_refl E1) as H;destruct iw;exact H. }
  assert (C2:e2 (normalized_vector_fresh_base transport+1)%nat=Some (ScalarBinding (Bits Index 2))).
  { pose proof (index_constant_binding_runtime iw context
      (ScalarInstruction (normalized_vector_fresh_base transport+1)%nat (vector_index_constant_operation 2) [])
      e1 e2 (normalized_vector_fresh_base transport+1)%nat 2 eq_refl E2) as H;destruct iw;exact H. }
  assert (C3:e3 (normalized_vector_fresh_base transport+2)%nat=Some (ScalarBinding (Bits Index 3))).
  { pose proof (index_constant_binding_runtime iw context
      (ScalarInstruction (normalized_vector_fresh_base transport+2)%nat (vector_index_constant_operation 3) [])
      e2 e3 (normalized_vector_fresh_base transport+2)%nat 3 eq_refl E3) as H;destruct iw;exact H. }
  assert (I3:e3 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index))).
  { eapply pure_instruction_preserves_existing;[exact E3|].
    eapply pure_instruction_preserves_existing;[exact E2|].
    eapply pure_instruction_preserves_existing;[exact E1|exact Hindex]. }
  assert (C13:e3 (normalized_vector_fresh_base transport)=Some (ScalarBinding (Bits Index 1))).
  { eapply pure_instruction_preserves_existing;[exact E3|].
    eapply pure_instruction_preserves_existing;[exact E2|exact C1]. }
  assert (C24:e4 (normalized_vector_fresh_base transport+1)%nat=Some (ScalarBinding (Bits Index 2))).
  { eapply pure_instruction_preserves_existing;[exact E4|].
    eapply pure_instruction_preserves_existing;[exact E3|exact C2]. }
  assert (C35:e5 (normalized_vector_fresh_base transport+2)%nat=Some (ScalarBinding (Bits Index 3))).
  { eapply pure_instruction_preserves_existing;[exact E5|].
    eapply pure_instruction_preserves_existing;[exact E4|exact C3]. }
  assert (I4:e4 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index)))
    by (eapply pure_instruction_preserves_existing;[exact E4|exact I3]).
  assert (I5:e5 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index)))
    by (eapply pure_instruction_preserves_existing;[exact E5|exact I4]).
  assert (V1:e4 (normalized_vector_fresh_base transport+3)%nat=Some (ScalarBinding (Bits Index (index+1))))
    by (eapply (vector_index_sum_binding iw context _ _ _ index 1 e3 e4);
      [exact Hcontext|exact I3|exact C13|lia|lia|lia|exact E4]).
  assert (V2:e5 (normalized_vector_fresh_base transport+4)%nat=Some (ScalarBinding (Bits Index (index+2))))
    by (eapply (vector_index_sum_binding iw context _ _ _ index 2 e4 e5);
      [exact Hcontext|exact I4|exact C24|lia|lia|lia|exact E5]).
  assert (V3:e6 (normalized_vector_fresh_base transport+5)%nat=Some (ScalarBinding (Bits Index (index+3))))
    by (eapply (vector_index_sum_binding iw context _ _ _ index 3 e5 e6);
      [exact Hcontext|exact I5|exact C35|lia|lia|exact Hbound|exact E6]).
  cbn [normalized_vector_indices lane_zero lane_one lane_two lane_three].
  split;[eapply vector_group_prefix_preserves;[exact Eprefix|exact Hindex]|].
  split;[|split;[|exact V3]].
  - eapply pure_instruction_preserves_existing;[exact E6|].
    eapply pure_instruction_preserves_existing;[exact E5|exact V1].
  - eapply pure_instruction_preserves_existing;[exact E6|exact V2].
Qed.
