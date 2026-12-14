(** * Executable group arithmetic establishes consecutive lane values.
    The generated product uses a checked signed-representable full group.
    The four additions retain the original parameter bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission prefix.PurePrefix vector.VectorGroupIndices vector.VectorExpandedLanePlan.
Import ListNotations.
Open Scope Z_scope.

Definition vector_lane_sum_prefix element (canonical constants:list nat) :=
  map (fun pair=>ScalarInstruction (fst pair) (index_arithmetic_operation IndexSum) [element;snd pair]) (combine canonical constants).
Definition vector_group_header_prefix group element four (constants canonical:list nat) :=
  ScalarInstruction element (index_arithmetic_operation IndexProduct) [group;four]::vector_lane_sum_prefix element canonical constants.
Definition vector_constant_bindings (constants:list nat) start (env:runtime_environment) :=
  forall lane id,nth_error constants lane=Some id -> env id=Some (ScalarBinding (Bits Index (Z.of_nat (start+lane)))).

Theorem vector_index_product_binding : forall iw context result first second index factor env local,
  check_execution_context iw context=Returned tt ->
  env first=Some (ScalarBinding (Bits Index index)) -> env second=Some (ScalarBinding (Bits Index factor)) ->
  0<=index<scalar_half iw Index -> 0<=factor<scalar_half iw Index -> index*factor<scalar_half iw Index ->
  eval_pure_instruction iw context
    (ScalarInstruction result (index_arithmetic_operation IndexProduct) [first;second]) env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (index*factor))).
Proof.
  intros iw context result first second index factor env local Hcontext Efirst Esecond Hindex Hfactor Hproduct E.
  assert (Hfirst:value_well_formed iw (Bits Index index)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hsecond:value_well_formed iw (Bits Index factor)).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (Hvalue:value_well_formed iw (Bits Index (index*factor))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);nia. }
  unfold eval_pure_instruction in E;rewrite Hcontext in E;cbn [bind_execution lookup_scalars] in E.
  rewrite Efirst,Esecond in E;cbn [bind_execution] in E.
  rewrite (index_arithmetic_eval iw IndexProduct index factor Hfirst Hsecond) in E.
  cbn [index_arithmetic_value bind_execution] in E.
  unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hvalue) in E.
  eapply bind_fresh_lookup;exact E.
Qed.

Lemma vector_lane_sum_values : forall iw context element base canonical constants start first final,
  check_execution_context iw context=Returned tt ->
  first element=Some (ScalarBinding (Bits Index base)) -> vector_constant_bindings constants start first ->
  (List.length canonical<=List.length constants)%nat ->
  0<=base -> base+Z.of_nat (start+List.length canonical)<=scalar_half iw Index ->
  eval_pure_prefix iw context (vector_lane_sum_prefix element canonical constants) first=Returned final ->
  final element=Some (ScalarBinding (Bits Index base)) /\
  forall lane id,nth_error canonical lane=Some id -> final id=Some (ScalarBinding (Bits Index (base+Z.of_nat (start+lane)))).
Proof.
  intros iw context element base canonical;induction canonical as [|id rest IH];
    intros constants start first final Hcontext Belement Hconstants Hlength Hbase Hlast E.
  - cbn in E;inversion E;subst final;split;[exact Belement|intros [|lane] other Eother;discriminate].
  - destruct constants as [|constant others];cbn in Hlength;[lia|].
    unfold vector_lane_sum_prefix in E;cbn [combine map eval_pure_prefix] in E.
    destruct (eval_pure_instruction _ _ _ first) as [middle|r| |r|r] eqn:Emiddle;cbn [bind_execution] in E;try discriminate.
    assert (Bconstant:first constant=Some (ScalarBinding (Bits Index (Z.of_nat (start+0))))) by (apply (Hconstants 0%nat);reflexivity).
    assert (Vid:middle id=Some (ScalarBinding (Bits Index (base+Z.of_nat (start+0))))).
    { eapply vector_index_sum_binding;[exact Hcontext|exact Belement|exact Bconstant|lia|lia|cbn [List.length] in Hlast;lia|exact Emiddle]. }
    destruct (IH others (S start) middle final Hcontext
      ltac:(eapply pure_instruction_preserves_existing;[exact Emiddle|exact Belement])
      ltac:(intros lane other Eother;eapply pure_instruction_preserves_existing;[exact Emiddle|];
        replace (S start+lane)%nat with (start+S lane)%nat by lia;apply (Hconstants (S lane));exact Eother)
      ltac:(lia) Hbase ltac:(cbn [List.length] in Hlast;lia) E) as [Felement Frest].
    split;[exact Felement|];intros [|lane] other Eother;cbn [nth_error] in Eother.
    + inversion Eother;subst other;eapply pure_prefix_preserves_existing;[exact E|exact Vid].
    + replace (start+S lane)%nat with (S start+lane)%nat by lia;apply Frest;exact Eother.
Qed.

Theorem vector_group_header_values : forall iw context group element four constants canonical index first final,
  check_execution_context iw context=Returned tt ->
  first group=Some (ScalarBinding (Bits Index index)) ->
  first four=Some (ScalarBinding (Bits Index (Z.of_nat (List.length canonical)))) ->
  vector_constant_bindings constants 0 first -> (List.length canonical<=List.length constants)%nat ->
  (0<List.length canonical)%nat ->
  Z.of_nat (List.length canonical)<scalar_half iw Index ->
  0<=index -> Z.of_nat (List.length canonical)*index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  eval_pure_prefix iw context (vector_group_header_prefix group element four constants canonical) first=Returned final ->
  vector_group_bindings canonical element (Z.of_nat (List.length canonical)*index) final.
Proof.
  intros iw context group element four constants canonical index first final Hcontext Bgroup Bfour Bconstants Hlength
    Hnonempty Hsmall Hindex Hlast E.
  assert (Hwidth:1<=Z.of_nat (List.length canonical)) by lia.
  assert (Hscale:index<=Z.of_nat (List.length canonical)*index) by nia.
  unfold vector_group_header_prefix in E;cbn [eval_pure_prefix] in E.
  destruct (eval_pure_instruction _ _ _ first) as [e1|r| |r|r] eqn:E1;cbn [bind_execution] in E;try discriminate.
  assert (Velement:e1 element=Some (ScalarBinding (Bits Index (Z.of_nat (List.length canonical)*index)))).
  { replace (Z.of_nat (List.length canonical)*index) with (index*Z.of_nat (List.length canonical)) by ring.
    eapply (vector_index_product_binding iw context element group four index (Z.of_nat (List.length canonical)) first e1);
      [exact Hcontext|exact Bgroup|exact Bfour|nia|nia|nia|exact E1]. }
  destruct (vector_lane_sum_values iw context element _ canonical constants 0 e1 final Hcontext Velement
    ltac:(intros lane id Eid;eapply pure_instruction_preserves_existing;[exact E1|apply Bconstants;exact Eid])
    Hlength ltac:(nia) ltac:(rewrite Nat.add_0_l;nia) E) as [Felement Flanes].
  split;[exact Felement|intros lane id Eid;rewrite (Flanes lane id Eid);reflexivity].
Qed.

Lemma vector_group_header_result_ids : forall group element four constants canonical,
  (List.length canonical<=List.length constants)%nat ->
  flat_map instruction_result_ids (vector_group_header_prefix group element four constants canonical)=element::canonical.
Proof.
  intros group element four constants canonical Hlength;cbn [vector_group_header_prefix flat_map instruction_result_ids app].
  f_equal;unfold vector_lane_sum_prefix;revert constants Hlength;induction canonical as [|head rest IH];intros [|constant others] Hlength;
    cbn in Hlength|-*;try reflexivity;[lia|f_equal;apply IH;lia].
Qed.
Lemma vector_group_header_results : forall group element four constants canonical id,
  In id (flat_map instruction_result_ids (vector_group_header_prefix group element four constants canonical)) ->
  id=element \/ In id canonical.
Proof.
  intros group element four constants canonical id Hin;cbn [vector_group_header_prefix flat_map instruction_result_ids] in Hin.
  destruct Hin as [E|Hin];[left;congruence|right].
  unfold vector_lane_sum_prefix in Hin;revert constants Hin;induction canonical as [|head rest IH];intros [|constant others] Hin;
    cbn in Hin;try contradiction.
  destruct Hin as [E|Hin];[left;exact E|right;eapply IH;exact Hin].
Qed.

Lemma vector_group_header_pure : forall group element four constants canonical,
  forallb pure_prefix_instruction (vector_group_header_prefix group element four constants canonical)=true.
Proof.
  intros group element four constants canonical;cbn [vector_group_header_prefix forallb];apply Bool.andb_true_iff;split;[reflexivity|].
  apply forallb_forall;intros instruction Hin;unfold vector_lane_sum_prefix in Hin;apply in_map_iff in Hin as [pair [<- _]];reflexivity.
Qed.
Lemma vector_group_header_pure_forall : forall group element four constants canonical,
  Forall (fun instruction=>pure_prefix_instruction instruction=true) (vector_group_header_prefix group element four constants canonical).
Proof.
  intros;apply Forall_forall;intros instruction Hin;
    exact (proj1 (forallb_forall _ _) (vector_group_header_pure group element four constants canonical) instruction Hin).
Qed.
