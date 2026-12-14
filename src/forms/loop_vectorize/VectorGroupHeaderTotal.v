(** * Fresh group headers construct actual arithmetic executions.
    Successful source executions do not supply candidate header success.
    This construction derives success from checked scope and scalar bounds. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission prefix.PurePrefix vector.VectorMacroProjection.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupHeader.
Import ListNotations.
Open Scope Z_scope.

Lemma vector_bind_bounded_environment : forall cutoff next before id value after,
  (cutoff<=next)%nat -> (id<next)%nat -> vector_environment_bounded cutoff before ->
  bind_fresh before id value=Returned after -> vector_environment_bounded next after.
Proof.
  intros cutoff next before id value after Hcutoff Hresult Hbefore E other Hother.
  rewrite (bind_fresh_frame _ _ _ _ _ E) by lia;apply Hbefore;lia.
Qed.

Lemma vector_remaining_results_available : forall iw context instruction before after ids,
  eval_pure_instruction iw context instruction before=Returned after ->
  Forall (fun id=>before id=None) ids ->
  (forall id,In id ids -> ~In id (instruction_result_ids instruction)) ->
  Forall (fun id=>after id=None) ids.
Proof.
  intros iw context instruction before after ids E Hnone Houtside.
  apply Forall_forall;intros id Hin.
  rewrite (vector_pure_instruction_scope _ _ _ _ _ _ E (Houtside id Hin)).
  apply (proj1 (Forall_forall _ _) Hnone);exact Hin.
Qed.

Lemma vector_pure_prefix_bounded_environment : forall prefix cutoff iw context before after,
  vector_environment_bounded cutoff before ->
  Forall (fun id=>(id<cutoff)%nat) (flat_map instruction_result_ids prefix) ->
  eval_pure_prefix iw context prefix before=Returned after -> vector_environment_bounded cutoff after.
Proof.
  induction prefix as [|instruction following IH];intros cutoff iw context before after Hscope Hresults E.
  - cbn [eval_pure_prefix] in E;inversion E;subst;exact Hscope.
  - cbn [flat_map] in Hresults;apply Forall_app in Hresults as [Hhead Htail].
    cbn [eval_pure_prefix] in E.
    destruct (eval_pure_instruction iw context instruction before) as [local|r| |r|r] eqn:Ehead;
      cbn [bind_execution] in E;try discriminate.
    eapply IH;[eapply vector_pure_bounded_environment with (cutoff:=cutoff) (next:=cutoff);
      [lia|exact Hscope|exact Ehead|exact Hhead]|exact Htail|exact E].
Qed.

Lemma vector_lane_sum_total : forall iw context element base canonical constants start before,
  check_execution_context iw context=Returned tt ->
  before element=Some (ScalarBinding (Bits Index base)) -> vector_constant_bindings constants start before ->
  (List.length canonical<=List.length constants)%nat -> NoDup canonical -> Forall (fun id=>before id=None) canonical ->
  0<=base -> base+Z.of_nat (start+List.length canonical)<=scalar_half iw Index ->
  exists after,eval_pure_prefix iw context (vector_lane_sum_prefix element canonical constants) before=Returned after.
Proof.
  intros iw context element base canonical;induction canonical as [|id rest IH];
    intros constants start before Hcontext Belement Hconstants Hlength Hunique Hnone Hbase Hlast.
  - exists before;reflexivity.
  - destruct constants as [|constant others];cbn in Hlength;[lia|].
    inversion Hunique as [|? ? Hmissing Hrest];subst.
    inversion Hnone as [|? ? Hid Hothers];subst.
    assert (Bconstant:before constant=Some (ScalarBinding (Bits Index (Z.of_nat (start+0))))) by (apply (Hconstants 0%nat);reflexivity).
    pose proof (index_half_modulus iw) as Hhalf.
    assert (Wbase:value_well_formed iw (Bits Index base)) by (unfold value_well_formed;cbn [List.length] in Hlast;lia).
    assert (Wconstant:value_well_formed iw (Bits Index (Z.of_nat (start+0)))) by
      (unfold value_well_formed;cbn [List.length] in Hlast;lia).
    destruct (vector_index_binary_total iw context IndexSum before id element constant base (Z.of_nat (start+0)) Hcontext
      Hid Belement Bconstant Wbase Wconstant) as [middle [Emiddle _]].
    destruct (IH others (S start) middle Hcontext
      ltac:(eapply pure_instruction_preserves_existing;[exact Emiddle|exact Belement])
      ltac:(intros lane other Eother;eapply pure_instruction_preserves_existing;[exact Emiddle|];
        replace (S start+lane)%nat with (start+S lane)%nat by lia;apply (Hconstants (S lane));exact Eother)
      ltac:(lia) Hrest
      ltac:(eapply vector_remaining_results_available;[exact Emiddle|exact Hothers|intros other Hin;cbn;intros [E|[]];subst;contradiction])
      Hbase ltac:(cbn [List.length] in Hlast;lia)) as [after Eafter].
    exists after;unfold vector_lane_sum_prefix;cbn [combine map eval_pure_prefix fst snd];rewrite Emiddle;exact Eafter.
Qed.

Theorem vector_group_header_total : forall iw context group element four constants canonical index before,
  check_execution_context iw context=Returned tt ->
  before group=Some (ScalarBinding (Bits Index index)) ->
  before four=Some (ScalarBinding (Bits Index (Z.of_nat (List.length canonical)))) ->
  vector_constant_bindings constants 0 before -> (List.length canonical<=List.length constants)%nat ->
  (0<List.length canonical)%nat ->
  NoDup (element::canonical) -> Forall (fun id=>before id=None) (element::canonical) ->
  Z.of_nat (List.length canonical)<scalar_half iw Index ->
  0<=index -> Z.of_nat (List.length canonical)*index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  exists after,eval_pure_prefix iw context (vector_group_header_prefix group element four constants canonical) before=Returned after /\
    vector_group_bindings canonical element (Z.of_nat (List.length canonical)*index) after.
Proof.
  intros iw context group element four constants canonical index before Hcontext Bgroup Bfour Bconstants Hlength
    Hnonempty Hunique Hnone Hsmall Hindex Hlast.
  assert (Hwidth:1<=Z.of_nat (List.length canonical)) by lia.
  assert (Hscale:index<=Z.of_nat (List.length canonical)*index) by nia.
  inversion Hunique as [|? ? Hmissing Hrest];subst.
  inversion Hnone as [|? ? Helement Hothers];subst.
  pose proof (index_half_modulus iw) as Hhalf.
  assert (Windex:value_well_formed iw (Bits Index index)) by (unfold value_well_formed;nia).
  assert (Wfour:value_well_formed iw (Bits Index (Z.of_nat (List.length canonical)))) by (unfold value_well_formed;nia).
  assert (Welement:value_well_formed iw (Bits Index (Z.of_nat (List.length canonical)*index))) by (unfold value_well_formed;nia).
  destruct (vector_index_binary_total iw context IndexProduct before element group four index (Z.of_nat (List.length canonical)) Hcontext
    Helement Bgroup Bfour Windex Wfour) as [e1 [E1 V1]].
  assert (Bbase:e1 element=Some (ScalarBinding (Bits Index (Z.of_nat (List.length canonical)*index)))).
  { cbn [index_arithmetic_value] in V1;replace (index*Z.of_nat (List.length canonical)) with (Z.of_nat (List.length canonical)*index) in V1 by ring.
    unfold make_bits in V1;rewrite (normalize_bits_small _ _ _ Welement) in V1;exact V1. }
  destruct (vector_lane_sum_total iw context element _ canonical constants 0 e1 Hcontext Bbase
    ltac:(intros lane id Eid;eapply pure_instruction_preserves_existing;[exact E1|apply Bconstants;exact Eid])
    Hlength Hrest
    ltac:(eapply vector_remaining_results_available;[exact E1|exact Hothers|intros id Hin;cbn;intros [E|[]];subst;contradiction])
    ltac:(nia) ltac:(rewrite Nat.add_0_l;nia)) as [after Eafter].
  assert (Eall:eval_pure_prefix iw context (vector_group_header_prefix group element four constants canonical) before=Returned after).
  { unfold vector_group_header_prefix;cbn [eval_pure_prefix];rewrite E1;exact Eafter. }
  exists after;split;[exact Eall|];eapply vector_group_header_values;eassumption.
Qed.
