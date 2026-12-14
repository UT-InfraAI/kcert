(** * Exact FMA replacement after an unchanged widening and product prefix.
    The product definition remains in the candidate. The retained prefix keeps
    the SSA environment and fuel equal, including failures and exhaustion. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps
  FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotExecution prefix.PrefixExecution.
Import ListNotations.

Definition half_dot_fma_common tail := [
  FloatingInstruction (half_dot_left_extended tail) FloatExtend [half_dot_left tail];
  FloatingInstruction (half_dot_right_extended tail) FloatExtend [half_dot_right tail];
  FloatingInstruction (half_dot_product tail) (FloatBinary Binary32 NearestEven ComputeMultiply)
    (half_dot_multiply_operands tail)].
Definition half_dot_fma_last tail := FloatingInstruction (half_dot_next tail)
  (FloatFMA Binary32 NearestEven)
  (half_dot_multiply_operands tail++[half_dot_carry tail]).
Definition half_dot_fma_region tail := fold_right RegionDo
  (RegionDo (half_dot_fma_last tail) (RegionEnd YieldExit [half_dot_next tail]))
  (half_dot_fma_common tail).
Definition half_dot_fma_instructions tail := half_dot_fma_common tail++[half_dot_fma_last tail].
Definition half_dot_value_pair (args:list runtime_binding) first second := args=[first;second] \/ args=[second;first].

(** This explicit law covers the final operation outcome. An implementation can
    derive it from exact FP16 widening/products and the modeled FP32 arithmetic.
    The law introduces no global arithmetic assumption. *)
Definition half_dot_fma_operation_law iw :=
  forall lhs rhs extended_left extended_right product initial multiply_args add_args,
    eval_floating iw FloatExtend [lhs]=Returned extended_left ->
    eval_floating iw FloatExtend [rhs]=Returned extended_right ->
    half_dot_value_pair multiply_args extended_left extended_right ->
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product ->
    half_dot_value_pair add_args initial product ->
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeAdd) add_args=
      eval_floating iw (FloatFMA Binary32 NearestEven) (multiply_args++[initial]).

Lemma half_dot_checked_value_pair : forall ids first second lhs rhs args,
  half_dot_binding_pair ids first second lhs rhs args -> half_dot_value_pair args lhs rhs.
Proof. unfold half_dot_binding_pair,half_dot_value_pair;intros;tauto. Qed.

Lemma instruction_prefix_append : forall first following fuel iw cfg context env memory,
  eval_instruction_prefix fuel iw cfg context (first++following) env memory=
  bind_execution (eval_instruction_prefix fuel iw cfg context first env memory)
    (fun '(remaining,(local,state))=>eval_instruction_prefix remaining iw cfg context following local state).
Proof.
  induction first as [|instruction first IH];intros;[reflexivity|].
  cbn [app eval_instruction_prefix].
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  destruct fuel as [|rest];[reflexivity|].
  destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context)
    instruction env memory) as [[local state]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  apply IH.
Qed.

Theorem half_dot_fma_common_inputs : forall iw tail env local,
  half_dot_tail_check tail=true ->
  floating_ssa_sequence iw (half_dot_fma_common tail) env local ->
  exists lhs rhs,env (half_dot_left tail)=Some lhs /\ env (half_dot_right tail)=Some rhs.
Proof.
  intros iw tail env local Checked Sequence.
  unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[_ _] Separate].
  inversion Sequence as [|? ? ? ? ? first ? args_left extended_left LookupLeft ExtendLeft BindLeft RestLeft];subst.
  inversion RestLeft as [|? ? ? ? ? second ? args_right extended_right LookupRight ExtendRight BindRight RestRight];subst.
  destruct (lookup_one_binding _ _ _ LookupLeft) as [lhs [Lhs _]].
  destruct (lookup_one_binding _ _ _ LookupRight) as [rhs [Rhs _]].
  assert (Different:half_dot_right tail<>half_dot_left_extended tail).
  { intro Equal;apply (half_dot_separated tail (half_dot_left_extended tail) (half_dot_right tail)
      Separate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact Equal. }
  rewrite (bind_fresh_frame _ _ _ _ _ BindLeft Different) in Rhs.
  exists lhs,rhs;auto.
Qed.

Theorem half_dot_fma_common_values : forall iw tail env local lhs rhs,
  half_dot_tail_check tail=true -> env (half_dot_left tail)=Some lhs -> env (half_dot_right tail)=Some rhs ->
  floating_ssa_sequence iw (half_dot_fma_common tail) env local ->
  exists extended_left extended_right product multiply_args,
    eval_floating iw FloatExtend [lhs]=Returned extended_left /\
    eval_floating iw FloatExtend [rhs]=Returned extended_right /\
    half_dot_binding_pair (half_dot_multiply_operands tail) (half_dot_left_extended tail)
      (half_dot_right_extended tail) extended_left extended_right multiply_args /\
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product /\
    local (half_dot_left_extended tail)=Some extended_left /\
    local (half_dot_right_extended tail)=Some extended_right /\
    local (half_dot_product tail)=Some product /\
    local (half_dot_carry tail)=env (half_dot_carry tail).
Proof.
  intros iw tail env local lhs rhs Checked Lhs Rhs Sequence.
  unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[MultiplyPair AddPair] Separate].
  inversion Sequence as [|? ? ? ? ? first ? args_left extended_left LookupLeft ExtendLeft BindLeft RestLeft];subst.
  inversion RestLeft as [|? ? ? ? ? second ? args_right extended_right LookupRight ExtendRight BindRight RestRight];subst.
  inversion RestRight as [|? ? ? ? ? third ? multiply_args product LookupMultiply Multiply BindMultiply RestMultiply];subst.
  inversion RestMultiply;subst.
  destruct (lookup_one_binding _ _ _ LookupLeft) as [left [KnownLeft LeftArgs]].
  rewrite Lhs in KnownLeft;inversion KnownLeft;subst left args_left.
  assert (RightDifferent:half_dot_right tail<>half_dot_left_extended tail).
  { intro Equal;apply (half_dot_separated tail (half_dot_left_extended tail) (half_dot_right tail)
      Separate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact Equal. }
  destruct (lookup_one_binding _ _ _ LookupRight) as [right [KnownRight RightArgs]].
  rewrite (bind_fresh_frame _ _ _ _ _ BindLeft RightDifferent),Rhs in KnownRight.
  inversion KnownRight;subst right args_right.
  pose proof (bind_fresh_lookup _ _ _ _ BindLeft) as LeftBound.
  pose proof (bind_fresh_preserves_known _ _ _ _ _ _ BindRight LeftBound) as LeftAfterRight.
  pose proof (bind_fresh_lookup _ _ _ _ BindRight) as RightBound.
  pose proof (checked_pair_bindings _ _ _ _ _ _ _ MultiplyPair LeftAfterRight RightBound LookupMultiply) as Pair.
  assert (CarryLeft:half_dot_carry tail<>half_dot_left_extended tail).
  { intro Equal;apply (half_dot_separated tail (half_dot_left_extended tail) (half_dot_carry tail)
      Separate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact Equal. }
  assert (CarryRight:half_dot_carry tail<>half_dot_right_extended tail).
  { intro Equal;apply (half_dot_separated tail (half_dot_right_extended tail) (half_dot_carry tail)
      Separate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact Equal. }
  assert (CarryProduct:half_dot_carry tail<>half_dot_product tail).
  { intro Equal;apply (half_dot_separated tail (half_dot_product tail) (half_dot_carry tail)
      Separate ltac:(cbn;auto) ltac:(cbn;auto));symmetry;exact Equal. }
  exists extended_left,extended_right,product,multiply_args.
  repeat split;try assumption.
  - eapply bind_fresh_preserves_known;[exact BindMultiply|exact LeftAfterRight].
  - eapply bind_fresh_preserves_known;[exact BindMultiply|exact RightBound].
  - eapply bind_fresh_lookup;exact BindMultiply.
  - rewrite (bind_fresh_frame _ _ _ _ _ BindMultiply CarryProduct),
      (bind_fresh_frame _ _ _ _ _ BindRight CarryRight),
      (bind_fresh_frame _ _ _ _ _ BindLeft CarryLeft);reflexivity.
Qed.

Lemma half_dot_fma_last_equal : forall iw tail lhs rhs extended_left extended_right product multiply_args
    env cfg context fuel run memory,
  half_dot_tail_check tail=true -> half_dot_fma_operation_law iw ->
  eval_floating iw FloatExtend [lhs]=Returned extended_left ->
  eval_floating iw FloatExtend [rhs]=Returned extended_right ->
  half_dot_binding_pair (half_dot_multiply_operands tail) (half_dot_left_extended tail)
    (half_dot_right_extended tail) extended_left extended_right multiply_args ->
  eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product ->
  env (half_dot_left_extended tail)=Some extended_left ->
  env (half_dot_right_extended tail)=Some extended_right -> env (half_dot_product tail)=Some product ->
  eval_instruction_in_context iw cfg context fuel run
    (FloatingInstruction (half_dot_next tail) (FloatBinary Binary32 NearestEven ComputeAdd)
      (half_dot_add_operands tail)) env memory=
  eval_instruction_in_context iw cfg context fuel run (half_dot_fma_last tail) env memory.
Proof.
  intros iw tail lhs rhs extended_left extended_right product multiply_args env cfg context fuel run memory
    Checked Law ExtendLeft ExtendRight MultiplyPair Multiply Left Right Product.
  unfold half_dot_tail_check in Checked;repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[_ AddPair] _].
  unfold eval_instruction_in_context,half_dot_fma_last.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  apply half_dot_pairb_spec in AddPair;destruct AddPair as [AddIds|AddIds].
  all:destruct MultiplyPair as [[MultiplyIds MultiplyArgs]|[MultiplyIds MultiplyArgs]];
    rewrite AddIds,MultiplyIds;subst multiply_args;
    cbn [lookup_bindings app];rewrite Left,Right,Product;
    cbn [bind_execution].
  all:destruct (env (half_dot_carry tail)) as [initial|] eqn:Carry;
    cbn [bind_execution];try reflexivity.
  all:floating_in_reduce.
  all:first [
    rewrite (Law lhs rhs extended_left extended_right product initial
      [extended_left;extended_right] [initial;product]
      ExtendLeft ExtendRight (or_introl eq_refl) Multiply (or_introl eq_refl));reflexivity
  | rewrite (Law lhs rhs extended_left extended_right product initial
      [extended_right;extended_left] [initial;product]
      ExtendLeft ExtendRight (or_intror eq_refl) Multiply (or_introl eq_refl));reflexivity
  | rewrite (Law lhs rhs extended_left extended_right product initial
      [extended_left;extended_right] [product;initial]
      ExtendLeft ExtendRight (or_introl eq_refl) Multiply (or_intror eq_refl));reflexivity
  | rewrite (Law lhs rhs extended_left extended_right product initial
      [extended_right;extended_left] [product;initial]
      ExtendLeft ExtendRight (or_intror eq_refl) Multiply (or_intror eq_refl));reflexivity].
Qed.

Theorem half_dot_fma_prefix_outcomes : forall tail iw fuel cfg context env memory,
  half_dot_tail_check tail=true -> half_dot_fma_operation_law iw ->
  eval_instruction_prefix fuel iw cfg context (half_dot_tail_instructions tail) env memory=
  eval_instruction_prefix fuel iw cfg context (half_dot_fma_instructions tail) env memory.
Proof.
  intros tail iw fuel cfg context env memory Checked Law.
  change (eval_instruction_prefix fuel iw cfg context
    (half_dot_fma_common tail++[FloatingInstruction (half_dot_next tail)
      (FloatBinary Binary32 NearestEven ComputeAdd) (half_dot_add_operands tail)]) env memory=
    eval_instruction_prefix fuel iw cfg context (half_dot_fma_instructions tail) env memory).
  unfold half_dot_fma_instructions;rewrite !instruction_prefix_append.
  destruct (eval_instruction_prefix fuel iw cfg context (half_dot_fma_common tail) env memory)
    as [[remaining [local state]]|reason| |reason|reason] eqn:Prefix;
    cbn [bind_execution];try reflexivity.
  destruct (floating_prefix_sequence (half_dot_fma_common tail) _ _ _ _ _ _ _ _ _
    ltac:(reflexivity) Prefix) as [Sequence State];subst state.
  destruct (half_dot_fma_common_inputs _ _ _ _ Checked Sequence) as [lhs [rhs [Left Right]]].
  destruct (half_dot_fma_common_values _ _ _ _ _ _ Checked Left Right Sequence)
    as [extended_left [extended_right [product [multiply_args
      [ExtendLeft [ExtendRight [MultiplyPair [Multiply [LeftBound [RightBound [ProductBound Carry]]]]]]]]]]].
  cbn [eval_instruction_prefix].
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  destruct remaining as [|remaining];[reflexivity|].
  rewrite (half_dot_fma_last_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Checked Law ExtendLeft ExtendRight MultiplyPair Multiply LeftBound RightBound ProductBound).
  reflexivity.
Qed.

Theorem half_dot_fma_tail_outcomes : forall tail iw fuel cfg context env memory,
  half_dot_tail_check tail=true -> half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_tail_region tail) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_fma_region tail) env memory.
Proof.
  intros tail iw fuel cfg context env memory Checked Law.
  change (eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (fold_right RegionDo
      (RegionDo (FloatingInstruction (half_dot_next tail) (FloatBinary Binary32 NearestEven ComputeAdd)
        (half_dot_add_operands tail)) (RegionEnd YieldExit [half_dot_next tail]))
      (half_dot_fma_common tail)) env memory=
    eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
      (half_dot_fma_region tail) env memory).
  unfold half_dot_fma_region.
  rewrite !region_prefix_execution.
  destruct (eval_instruction_prefix fuel iw cfg context (half_dot_fma_common tail) env memory)
    as [[remaining [local state]]|reason| |reason|reason] eqn:Prefix;
    cbn [bind_execution];try reflexivity.
  destruct (floating_prefix_sequence (half_dot_fma_common tail) _ _ _ _ _ _ _ _ _
    ltac:(reflexivity) Prefix) as [Sequence State];subst state.
  destruct (half_dot_fma_common_inputs _ _ _ _ Checked Sequence) as [lhs [rhs [Left Right]]].
  destruct (half_dot_fma_common_values _ _ _ _ _ _ Checked Left Right Sequence)
    as [extended_left [extended_right [product [multiply_args
      [ExtendLeft [ExtendRight [MultiplyPair [Multiply [LeftBound [RightBound [ProductBound Carry]]]]]]]]]]].
  destruct remaining as [|remaining];cbn [eval_region_in_context];
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];
    cbn [bind_execution];try reflexivity.
  rewrite (half_dot_fma_last_equal _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Checked Law ExtendLeft ExtendRight MultiplyPair Multiply LeftBound RightBound ProductBound).
  reflexivity.
Qed.

Theorem half_dot_fma_tail_complete : forall tail iw fuel cfg context env memory values final,
  half_dot_tail_check tail=true -> half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_tail_region tail) env memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_fma_region tail) env memory=Returned (values,final).
Proof.
  intros tail iw fuel cfg context env memory values final Checked Law Execute.
  rewrite <-(half_dot_fma_tail_outcomes _ _ _ _ _ _ _ Checked Law);exact Execute.
Qed.

Definition half_dot_fma_form_region form :=
  fold_right RegionDo (half_dot_fma_region (half_dot_suffix form)) (half_dot_prefix form).
Theorem half_dot_fma_form_outcomes : forall form iw fuel cfg context env memory,
  half_dot_tail_check (half_dot_suffix form)=true -> half_dot_fma_operation_law iw ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_form_region form) env memory=
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_fma_form_region form) env memory.
Proof.
  intros form iw fuel cfg context env memory Checked Law.
  unfold half_dot_form_region,half_dot_fma_form_region;rewrite !region_prefix_execution.
  destruct (eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) env memory)
    as [[remaining [local state]]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  apply half_dot_fma_tail_outcomes;assumption.
Qed.
