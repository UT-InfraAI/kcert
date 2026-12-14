(** Shared candidate-tail syntax for a guarded two-carry half dot.
    Prefix computation stays unchanged. Constant identifiers refer to typed
    parent bindings; a later source constructor supplies those constants.
    These builders alone carry no transformation refinement evidence. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeStructured ExecutionOutcome
  FloatingBits FloatingMode FloatingOps FloatingCompute FloatingConversions.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFmaExecution readonly.ReadonlyRegion execution.StructuredEquality execution.RegionComparison.
Import ListNotations.

Record guarded_half_dot_ids := {
  guarded_dot_valid_carry:nat;
  guarded_dot_negative_constant:nat;
  guarded_dot_positive_constant:nat;
  guarded_dot_lower_ok:nat;
  guarded_dot_upper_ok:nat;
  guarded_dot_pair_ok:nat;
  guarded_dot_next_ok:nat
}.
Definition guarded_half_dot_half_operands tail :=
  if nat_list_eqb (half_dot_multiply_operands tail)
    [half_dot_left_extended tail;half_dot_right_extended tail]
  then [half_dot_left tail;half_dot_right tail]
  else [half_dot_right tail;half_dot_left tail].
Definition guarded_half_dot_and_operation : scalar_operation :=
  {|scalar_instruction:=Binary And;scalar_operands:=[Integer W1;Integer W1];
    scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition guarded_half_dot_guard_instructions tail ids := [
  FloatingInstruction (guarded_dot_lower_ok ids)
    (FloatCompare Binary32 FloatOrderedLessEqual)
    [guarded_dot_negative_constant ids;half_dot_product tail];
  FloatingInstruction (guarded_dot_upper_ok ids)
    (FloatCompare Binary32 FloatOrderedLessEqual)
    [half_dot_product tail;guarded_dot_positive_constant ids];
  ScalarInstruction (guarded_dot_pair_ok ids) guarded_half_dot_and_operation
    [guarded_dot_lower_ok ids;guarded_dot_upper_ok ids];
  ScalarInstruction (guarded_dot_next_ok ids) guarded_half_dot_and_operation
    [guarded_dot_valid_carry ids;guarded_dot_pair_ok ids];
  FloatingInstruction (half_dot_next tail) (FloatFMA Binary16 NearestEven)
    (guarded_half_dot_half_operands tail++[half_dot_carry tail])
].
Definition guarded_half_dot_tail_instructions tail ids :=
  half_dot_fma_common tail++guarded_half_dot_guard_instructions tail ids.
Definition guarded_half_dot_tail_region tail ids :=
  fold_right RegionDo (RegionEnd YieldExit [half_dot_next tail;guarded_dot_next_ok ids])
    (guarded_half_dot_tail_instructions tail ids).
Definition guarded_half_dot_form_region form ids :=
  fold_right RegionDo (guarded_half_dot_tail_region (half_dot_suffix form) ids)
    (half_dot_prefix form).

Theorem guarded_half_dot_operand_order : forall tail,
  half_dot_tail_check tail=true ->
  (half_dot_multiply_operands tail=[half_dot_left_extended tail;half_dot_right_extended tail] /\
    guarded_half_dot_half_operands tail=[half_dot_left tail;half_dot_right tail]) \/
  (half_dot_multiply_operands tail=[half_dot_right_extended tail;half_dot_left_extended tail] /\
    guarded_half_dot_half_operands tail=[half_dot_right tail;half_dot_left tail]).
Proof.
  intros tail Checked.
  unfold guarded_half_dot_half_operands.
  destruct (nat_list_eqb (half_dot_multiply_operands tail)
    [half_dot_left_extended tail;half_dot_right_extended tail]) eqn:Canonical.
  - apply nat_list_eqb_spec in Canonical;left;auto.
  - unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked.
    destruct Checked as [[Pair _] _].
    apply half_dot_pairb_spec in Pair;destruct Pair as [Pair|Pair].
    + rewrite Pair,(proj2 (nat_list_eqb_spec _ _) eq_refl) in Canonical;discriminate.
    + right;auto.
Qed.
Theorem guarded_half_dot_tail_readonly : forall tail ids,
  readonly_regionb (guarded_half_dot_tail_region tail ids)=true.
Proof. reflexivity. Qed.
Theorem guarded_half_dot_form_readonly : forall form ids,
  forallb readonly_primitiveb (half_dot_prefix form)=true ->
  readonly_regionb (guarded_half_dot_form_region form ids)=true.
Proof.
  intros [prefix tail] ids Readonly;cbn [guarded_half_dot_form_region half_dot_prefix half_dot_suffix] in *.
  induction prefix as [|instruction prefix IH];cbn in *.
  - exact (guarded_half_dot_tail_readonly tail ids).
  - apply Bool.andb_true_iff in Readonly as [Head Rest].
    specialize (IH Rest).
    destruct instruction;cbn in Head |- *;try discriminate;exact IH.
Qed.
Theorem guarded_half_dot_form_memory : forall form ids iw cfg context fuel types env memory values final,
  forallb readonly_primitiveb (half_dot_prefix form)=true ->
  eval_region_in_context fuel iw cfg context YieldExit types
    (guarded_half_dot_form_region form ids) env memory=Returned (values,final) ->
  final=memory.
Proof. intros;eapply readonly_region_memory;[apply guarded_half_dot_form_readonly;exact H|exact H0]. Qed.
