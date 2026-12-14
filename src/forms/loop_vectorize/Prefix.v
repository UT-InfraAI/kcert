(** * Actual generated prefixes establish saved group-parent facts.
    The original common prefix supplies context-independent dependencies.
    Fresh GPU and quotient bindings preserve those dependencies exactly. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import KernelArguments LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl admission.ArgumentAdmission.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal VectorGroupHeaderTotal VectorSourceScope.
From Kcert.Forms.loop_parallelize Require Import Decoded.
From Kcert.Analyses Require Import memory.RankOneAccess prefix.ConstantPrefixBindings vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import Description Decoded Generated Executor.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_full_prefix_pure : forall width description fresh,
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true ->
  forallb pure_prefix_instruction (vector_decoded_full_prefix width fresh description)=true.
Proof.
  intros width description fresh Hprefix;unfold vector_decoded_full_prefix;rewrite !forallb_app.
  rewrite (bounded_scalar_prefix_pure _ _ Hprefix),vector_decoded_outer_prefix_pure;reflexivity.
Qed.

Theorem vector_full_prefix_generated_fresh : forall width description fresh,
  (vector_mapping_base description<=fresh)%nat ->
  forallb (fresh_pure_instructionb (vector_mapping_base description))
    (parallel_decoded_generated (vector_mapping_base description)++
      vector_decoded_outer_prefix width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat)=true.
Proof.
  intros width description fresh Hfresh;rewrite forallb_app;apply Bool.andb_true_iff;split.
  - cbn [parallel_decoded_generated parallel_decoded_identity forallb fresh_pure_instructionb pure_instruction_result].
    repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
  - unfold vector_decoded_outer_prefix;rewrite forallb_app;apply Bool.andb_true_iff;split.
    + apply forallb_forall;intros instruction Hin;apply in_map_iff in Hin as [lane [<- _]].
      cbn [fresh_pure_instructionb pure_instruction_result];apply Nat.leb_le;lia.
    + cbn [forallb fresh_pure_instructionb pure_instruction_result].
      repeat rewrite Bool.andb_true_iff;repeat split;apply Nat.leb_le;lia.
Qed.

Theorem vector_full_prefix_results_bounded : forall width description fresh,
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true ->
  (vector_mapping_base description+6<fresh)%nat ->
  Forall (fun id=>(id<fresh+width+4)%nat) (flat_map instruction_result_ids (vector_decoded_full_prefix width fresh description)).
Proof.
  intros width description fresh Hprefix Hfresh;unfold vector_decoded_full_prefix;rewrite !flat_map_app.
  apply Forall_app;split.
  - apply (proj2 (Forall_forall _ _));intros id Hin.
    apply Nat.lt_trans with (m:=vector_mapping_base description).
    + exact ((proj1 (Forall_forall _ _) (vector_common_prefix_results_bounded
        (vector_common_prefix description) (vector_mapping_base description) Hprefix)) id Hin).
    + lia.
  - apply Forall_app;split;[cbn [parallel_decoded_generated parallel_decoded_identity
      map flat_map instruction_result_ids app];repeat constructor;lia|].
    unfold vector_decoded_outer_prefix;rewrite flat_map_app;apply Forall_app;split.
    + apply Forall_forall;intros id Hin;apply in_flat_map in Hin as [instruction [Hinstruction Hid]].
      apply in_map_iff in Hinstruction as [lane [<- Hlane]];apply in_seq in Hlane.
      cbn [instruction_result_ids] in Hid;destruct Hid as [<-|[]];lia.
    + cbn [flat_map instruction_result_ids app];repeat constructor;lia.
Qed.

Theorem vector_full_prefix_saved_parent : forall width description fresh parameters values arguments iw reference_context context first parent n start,
  (0<width)%nat -> Z.of_nat width<scalar_half iw Index ->
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true ->
  (vector_mapping_base description+6<fresh)%nat ->
  Forall (fun parameter=>(fst parameter<vector_mapping_base description)%nat) parameters ->
  NoDup (map fst parameters) ->
  attach_arguments parameters values=Returned arguments ->
  check_execution_context iw reference_context=Returned tt -> check_execution_context iw context=Returned tt ->
  eval_pure_prefix iw reference_context (vector_common_prefix description) (argument_environment arguments)=Returned first ->
  first (vector_original_upper description)=Some (ScalarBinding (Bits Index n)) ->
  0<=n<scalar_half iw Index -> 0<=start<scalar_half iw Index -> Z.of_nat width*(n/Z.of_nat width)+start<scalar_half iw Index ->
  (forall mapped,eval_pure_prefix iw context
    (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (argument_environment arguments)=Returned mapped ->
    mapped (vector_original_upper description)=Some (ScalarBinding (Bits Index n)) /\
    mapped (vector_mapping_base description+5)%nat=Some (ScalarBinding (Bits Index start))) ->
  eval_pure_prefix iw context (vector_decoded_full_prefix width fresh description) (argument_environment arguments)=Returned parent ->
  environments_agree_below (vector_mapping_base description) first parent /\
  vector_group_saved_parent parameters values width (fresh+width+4)%nat (fresh+width)%nat (vector_decoded_constants width fresh)
    (vector_decoded_divisors description) parent /\
  parent (fresh+width+1)%nat=Some (ScalarBinding (Bits Index (n/Z.of_nat width))) /\
  parent (fresh+width+2)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width)))) /\
  parent (fresh+width+3)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width*(n/Z.of_nat width)+start))).
Proof.
  intros width description fresh parameters values arguments iw reference_context context first parent n start Hpositive Hsmall
    Hprefix Hfresh Hparameters Hunique
    Earguments Hreference Hcontext Efirst Bn Hn Hstart Hlast Hmapped Efull.
  assert (Hagree:environments_agree_below (vector_mapping_base description) first parent).
  { eapply retained_prefix_fresh_agreement with (prefix:=vector_common_prefix description)
      (generated:=parallel_decoded_generated (vector_mapping_base description)++
        vector_decoded_outer_prefix width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat)
      (bound:=vector_mapping_base description) (iw:=iw) (initial:=argument_environment arguments)
      (first:=first) (second:=parent);
      [exact Hreference|exact Hcontext|exact Hprefix|
      apply (vector_full_prefix_generated_fresh width description fresh);lia|exact Efirst|exact Efull]. }
  assert (Hscope:vector_environment_bounded (fresh+width+4)%nat parent).
  { eapply vector_generated_parent_bounded with (prefix:=vector_decoded_full_prefix width fresh description)
      (cutoff:=(fresh+width+4)%nat) (parameters:=parameters) (values:=values) (arguments:=arguments);
      [exact Earguments| |apply vector_full_prefix_results_bounded;assumption|exact Efull].
    apply Forall_forall;intros parameter Hin;apply Nat.lt_trans with (m:=vector_mapping_base description);
      [exact ((proj1 (Forall_forall _ _) Hparameters) parameter Hin)|lia]. }
  assert (Hparams:parameter_environment parameters values parent).
  { eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Efull|].
    eapply attached_parameter_environment;[exact Hunique|exact Earguments]. }
  assert (Eparts:eval_pure_prefix iw context
    ((vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))++
      vector_decoded_outer_prefix width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat)
    (argument_environment arguments)=Returned parent).
  { unfold vector_decoded_full_prefix in Efull;rewrite app_assoc in Efull;exact Efull. }
  rewrite pure_prefix_append in Eparts.
  destruct (eval_pure_prefix iw context (vector_common_prefix description++parallel_decoded_generated (vector_mapping_base description))
    (argument_environment arguments)) as [mapped|r| |r|r] eqn:Emapped;cbn [bind_execution] in Eparts;try discriminate.
  destruct (Hmapped _ eq_refl) as [Bupper Bowner].
  destruct (vector_outer_prefix_bindings width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat
    iw context mapped parent n start Hcontext Bupper Bowner Hpositive Hsmall Hn Hstart Hlast Eparts)
    as [Bq [Btail [Bstart [Bconstants Bfour]]]].
  assert (Hdivisors:vector_divisor_bindings (vector_decoded_divisors description) parent).
  { intros id divisor Hin;unfold vector_decoded_divisors in Hin;apply filter_In in Hin as [Hin Hok];cbn [snd] in Hok.
    apply vector_divisor_okb_sound in Hok;split;[exact Hok|].
    assert (Hfull:In (id,divisor) (index_prefix_constants (vector_decoded_full_prefix width fresh description))).
    { unfold vector_decoded_full_prefix;rewrite !vector_index_prefix_constants_app;apply in_or_app;left;exact Hin. }
    pose proof (index_prefix_constant_runtime _ _ _ _ _ _ _ Hfull Efull) as B.
    unfold make_bits in B;rewrite normalize_bits_small in B;[exact B|].
    unfold value_well_formed;pose proof (index_half_modulus iw);pose proof (vector_divisor_half iw);destruct Hok;lia. }
  split;[exact Hagree|];split;[|repeat split;assumption].
  unfold vector_group_saved_parent;split;[exact Hscope|];split;[exact Hparams|];split;[exact Bfour|];split;[exact Bconstants|exact Hdivisors].
Qed.
