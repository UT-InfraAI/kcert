(** * Fresh transport arithmetic has a closed executable construction.
    Each macro extends its scalar environment by six consecutive identifiers.
    Portable bounds establish exact lane values without arithmetic overflow. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR StaticStructured NormalizedVector.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission prefix.PurePrefix vector.VectorGroupIndices vector.VectorMacroProjection.
Import ListNotations.
Open Scope Z_scope.

Definition vector_environment_bounded cutoff (env:runtime_environment) := forall id,(cutoff<=id)%nat -> env id=None.
Lemma vector_pure_bounded_environment : forall cutoff next iw context instruction before after,
  (cutoff<=next)%nat -> vector_environment_bounded cutoff before ->
  eval_pure_instruction iw context instruction before=Returned after ->
  Forall (fun id=>(id<next)%nat) (instruction_result_ids instruction) -> vector_environment_bounded next after.
Proof.
  intros cutoff next iw context instruction before after Hcutoff Hbefore E Hresults id Hid.
  rewrite (vector_pure_instruction_scope _ _ _ _ _ _ E).
  - apply Hbefore;lia.
  - intros Hin;apply (proj1 (Forall_forall _ _) Hresults) in Hin;lia.
Qed.
Lemma vector_bind_available : forall env id value,
  env id=None -> exists after,bind_fresh env id value=Returned after.
Proof. intros env id value H;unfold bind_fresh;rewrite H;eexists;reflexivity. Qed.

Theorem vector_index_constant_total : forall iw context env id value,
  check_execution_context iw context=Returned tt -> env id=None -> value_well_formed iw (Bits Index value) ->
  exists after,eval_pure_instruction iw context (ScalarInstruction id (vector_index_constant_operation value) []) env=Returned after /\
    after id=Some (ScalarBinding (make_bits iw Index value)).
Proof.
  intros iw context env id value Hcontext Hnone Hvalue.
  assert (Evalue:eval_scalar iw (vector_index_constant_operation value) []=Returned (make_bits iw Index value)).
  { unfold eval_scalar,vector_index_constant_operation,validate_scalar_operation.
    cbn [scalar_shape_check scalar_instruction scalar_operands scalar_result scalar_properties properties_check literal_check].
    rewrite (proj2 (value_wfb_spec _ _) Hvalue);reflexivity. }
  destruct (vector_bind_available env id (ScalarBinding (make_bits iw Index value)) Hnone) as [after Ebind].
  exists after;split;[unfold eval_pure_instruction;rewrite Hcontext;cbn [lookup_scalars bind_execution];rewrite Evalue;exact Ebind|
    eapply bind_fresh_lookup;exact Ebind].
Qed.

Theorem vector_index_binary_total : forall iw context kind env result first second x y,
  check_execution_context iw context=Returned tt -> env result=None ->
  env first=Some (ScalarBinding (Bits Index x)) -> env second=Some (ScalarBinding (Bits Index y)) ->
  value_well_formed iw (Bits Index x) -> value_well_formed iw (Bits Index y) ->
  exists after,eval_pure_instruction iw context (ScalarInstruction result (index_arithmetic_operation kind) [first;second]) env=Returned after /\
    after result=Some (ScalarBinding (make_bits iw Index (index_arithmetic_value kind x y))).
Proof.
  intros iw context kind env result first second x y Hcontext Hnone Efirst Esecond Hx Hy.
  destruct (vector_bind_available env result (ScalarBinding (make_bits iw Index (index_arithmetic_value kind x y))) Hnone)
    as [after Ebind].
  exists after;split;[|eapply bind_fresh_lookup;exact Ebind].
  unfold eval_pure_instruction;rewrite Hcontext;cbn [lookup_scalars bind_execution];rewrite Efirst,Esecond;cbn [bind_execution].
  rewrite (index_arithmetic_eval iw kind x y Hx Hy);exact Ebind.
Qed.

Theorem vector_macro_prefix_total : forall transport iw context before index,
  check_execution_context iw context=Returned tt ->
  vector_environment_bounded (normalized_vector_fresh_base transport) before ->
  before (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index)) ->
  0<=index -> index+3<scalar_half iw Index ->
  exists after,eval_pure_prefix iw context (vector_group_index_prefix transport) before=Returned after /\
    vector_environment_bounded (normalized_vector_fresh_base transport+6)%nat after.
Proof.
  intros transport iw context before index Hcontext Hbounded Bindex Hindex Hlast.
  pose (base:=normalized_vector_fresh_base transport).
  assert (Hindexwf:value_well_formed iw (Bits Index index)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
  assert (Hone:value_well_formed iw (Bits Index 1)) by (destruct iw;vm_compute;split;congruence).
  assert (Htwo:value_well_formed iw (Bits Index 2)) by (destruct iw;vm_compute;split;congruence).
  assert (Hthree:value_well_formed iw (Bits Index 3)) by (destruct iw;vm_compute;split;congruence).
  destruct (vector_index_constant_total iw context before base 1 Hcontext ltac:(apply Hbounded;lia) Hone) as [e1 [E1 C1]].
  assert (H1:vector_environment_bounded (base+1)%nat e1) by
    (eapply vector_pure_bounded_environment with (cutoff:=base);[lia|exact Hbounded|exact E1|cbn;constructor;[lia|constructor]]).
  destruct (vector_index_constant_total iw context e1 (base+1)%nat 2 Hcontext ltac:(apply H1;lia) Htwo) as [e2 [E2 C2]].
  assert (H2:vector_environment_bounded (base+2)%nat e2) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+1)%nat);[lia|exact H1|exact E2|cbn;constructor;[lia|constructor]]).
  destruct (vector_index_constant_total iw context e2 (base+2)%nat 3 Hcontext ltac:(apply H2;lia) Hthree) as [e3 [E3 C3]].
  assert (H3:vector_environment_bounded (base+3)%nat e3) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+2)%nat);[lia|exact H2|exact E3|cbn;constructor;[lia|constructor]]).
  assert (I3:e3 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index))).
  { eapply pure_instruction_preserves_existing;[exact E3|];eapply pure_instruction_preserves_existing;[exact E2|];
      eapply pure_instruction_preserves_existing;[exact E1|exact Bindex]. }
  assert (C13:e3 base=Some (ScalarBinding (Bits Index 1))).
  { eapply pure_instruction_preserves_existing;[exact E3|];eapply pure_instruction_preserves_existing;[exact E2|].
    destruct iw;exact C1. }
  destruct (vector_index_binary_total iw context IndexSum e3 (base+3)%nat (normalized_vector_index transport) base index 1
    Hcontext ltac:(apply H3;lia) I3 C13 Hindexwf Hone) as [e4 [E4 C4]].
  assert (H4:vector_environment_bounded (base+4)%nat e4) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+3)%nat);[lia|exact H3|exact E4|cbn;constructor;[lia|constructor]]).
  assert (I4:e4 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index))) by
    (eapply pure_instruction_preserves_existing;[exact E4|exact I3]).
  assert (C24:e4 (base+1)%nat=Some (ScalarBinding (Bits Index 2))).
  { eapply pure_instruction_preserves_existing;[exact E4|];eapply pure_instruction_preserves_existing;[exact E3|].
    destruct iw;exact C2. }
  destruct (vector_index_binary_total iw context IndexSum e4 (base+4)%nat (normalized_vector_index transport) (base+1)%nat index 2
    Hcontext ltac:(apply H4;lia) I4 C24 Hindexwf Htwo) as [e5 [E5 C5]].
  assert (H5:vector_environment_bounded (base+5)%nat e5) by
    (eapply vector_pure_bounded_environment with (cutoff:=(base+4)%nat);[lia|exact H4|exact E5|cbn;constructor;[lia|constructor]]).
  assert (I5:e5 (normalized_vector_index transport)=Some (ScalarBinding (Bits Index index))) by
    (eapply pure_instruction_preserves_existing;[exact E5|exact I4]).
  assert (C35:e5 (base+2)%nat=Some (ScalarBinding (Bits Index 3))).
  { eapply pure_instruction_preserves_existing;[exact E5|];eapply pure_instruction_preserves_existing;[exact E4|].
    destruct iw;exact C3. }
  destruct (vector_index_binary_total iw context IndexSum e5 (base+5)%nat (normalized_vector_index transport) (base+2)%nat index 3
    Hcontext ltac:(apply H5;lia) I5 C35 Hindexwf Hthree) as [e6 [E6 C6]].
  exists e6;split.
  - unfold vector_group_index_prefix;fold base;cbn [eval_pure_prefix];rewrite E1;cbn [bind_execution];rewrite E2;cbn [bind_execution];
      rewrite E3;cbn [bind_execution];rewrite E4;cbn [bind_execution];rewrite E5;cbn [bind_execution];rewrite E6;reflexivity.
  - eapply vector_pure_bounded_environment with (cutoff:=(base+5)%nat);[lia|exact H5|exact E6|cbn;constructor;[lia|constructor]].
Qed.
