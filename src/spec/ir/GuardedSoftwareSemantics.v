(** * The guarded software operation has the semantics of the conditional it decodes.
    [guarded_software_decoded] replaces one readonly [scf.if] by
    [FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [condition;input]].
    For every index width, configuration, context, environment and memory in
    which the condition is a typed [i1] binding, the input is a typed FP32
    binding and the then-branch local is fresh, the conditional either runs out
    of fuel or returns exactly the outcome of the guarded operation: the same
    environment and memory, the same [Undefined] for a poison condition, and
    the same failure outcomes. With branch fuel of at least two it never runs
    out. The condition encoding agrees: [scf.if] takes the else branch exactly
    when the [i1] bits are zero. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured
  RuntimeStructured StructuredIR FloatingOps FloatingSoftware NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition guarded_conditional_premises iw (env:runtime_environment) condition input local :=
  env local=None /\
  (exists value,env condition=Some (ScalarBinding value) /\ scalar_arguments_check iw [Integer W1] [value]=true) /\
  (exists value,env input=Some (FloatingBinding value) /\
     runtime_binding_check iw (FloatingType Binary32) (FloatingBinding value)=true).

Lemma guarded_condition_check : forall iw value,
  scalar_arguments_check iw [Integer W1] [value]=true ->
  runtime_binding_check iw (ScalarType (Integer W1)) (ScalarBinding value)=true.
Proof.
  intros iw value H;cbn [scalar_arguments_check] in H;cbn [runtime_binding_check].
  rewrite Bool.andb_true_r in H;exact H.
Qed.

(** The guarded operation evaluated on typed operands. *)
Lemma eval_guarded_zero : forall iw algorithm ty value,
  runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
    [ScalarBinding (Bits ty 0);FloatingBinding value]=true ->
  eval_floating iw (FloatGuardedSoftwareUnary algorithm) [ScalarBinding (Bits ty 0);FloatingBinding value]=
  Returned (FloatingBinding value).
Proof.
  intros iw algorithm ty value Checks.
  assert (Input:runtime_binding_check iw (FloatingType Binary32) (FloatingBinding value)=true).
  { cbn [floating_operation_operands runtime_arguments_check] in Checks.
    apply Bool.andb_true_iff in Checks as [_ Checks];apply Bool.andb_true_iff in Checks as [Checks _];exact Checks. }
  unfold eval_floating;rewrite Checks;cbn [floating_operation_check andb].
  destruct value as [format raw|format];cbn [eval_floating_payload Z.eqb bind_execution floating_operation_result].
  - rewrite Input;reflexivity.
  - cbn [runtime_binding_check floating_value_format floating_value_validb] in Input.
    rewrite Bool.andb_true_r in Input;apply floating_format_eqb_spec in Input;subst format.
    unfold floating_operation_poison;cbn [floating_operation_result].
    reflexivity.
Qed.
Lemma eval_guarded_selected : forall iw algorithm ty condition value,
  condition<>0 ->
  runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
    [ScalarBinding (Bits ty condition);value]=true ->
  eval_floating iw (FloatGuardedSoftwareUnary algorithm) [ScalarBinding (Bits ty condition);value]=
  eval_floating iw (FloatSoftwareUnary algorithm) [value].
Proof.
  intros iw algorithm ty condition value Selected Checks.
  assert (Input:runtime_arguments_check iw (floating_operation_operands (FloatSoftwareUnary algorithm)) [value]=true).
  { cbn in Checks|-*;apply Bool.andb_true_iff in Checks as [_ Checks];exact Checks. }
  unfold eval_floating;rewrite Checks,Input;cbn [floating_operation_check andb].
  apply Z.eqb_neq in Selected.
  destruct value as [integer|descriptor|[format raw|format]|format view];
    cbn [eval_floating_payload];try rewrite Selected;reflexivity.
Qed.
Lemma eval_guarded_poison : forall iw algorithm ty value,
  runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
    [ScalarBinding (Poison ty);value]=true ->
  eval_floating iw (FloatGuardedSoftwareUnary algorithm) [ScalarBinding (Poison ty);value]=
  Undefined "poison branch condition".
Proof. intros iw algorithm ty value Checks;unfold eval_floating;rewrite Checks;reflexivity. Qed.

(** The software unary result, when returned, is a typed FP32 binding. *)
Lemma eval_software_typed : forall iw algorithm args value,
  eval_floating iw (FloatSoftwareUnary algorithm) args=Returned value ->
  runtime_arguments_check iw [FloatingType Binary32] [value]=true.
Proof.
  intros iw algorithm args value E;pose proof (eval_floating_return_typed _ _ _ _ E) as T.
  cbn [floating_operation_result] in T;cbn [runtime_arguments_check];rewrite T;reflexivity.
Qed.

Definition guarded_then_branch local algorithm input :=
  RegionDo (FloatingInstruction local (FloatSoftwareUnary algorithm) [input]) (RegionEnd YieldExit [local]).

Theorem guarded_software_conditional_semantics :
  forall iw cfg context fuel env memory loop_fuel run condition result algorithm local input,
  guarded_conditional_premises iw env condition input local ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (IfInstruction condition [result] [FloatingType Binary32] (guarded_then_branch local algorithm input)
      (RegionEnd YieldExit [input])) env memory=Exhausted \/
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (IfInstruction condition [result] [FloatingType Binary32] (guarded_then_branch local algorithm input)
      (RegionEnd YieldExit [input])) env memory=
  eval_instruction_in_context iw cfg context loop_fuel run
    (FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [condition;input]) env memory.
Proof.
  intros iw cfg context fuel env memory loop_fuel run condition result algorithm local input
    [Fresh [[value [Condition Typed]] [x [Input XTyped]]]].
  unfold eval_instruction_in_context,guarded_then_branch.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;
    cbn [bind_execution];[|right;reflexivity..].
  unfold lookup_scalar;cbn [lookup_bindings];rewrite !Condition;cbn [bind_execution];rewrite Input;
    cbn [bind_execution].
  pose proof (guarded_condition_check _ _ Typed) as ConditionTyped.
  assert (Args:runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
    [ScalarBinding value;FloatingBinding x]=true).
  { cbn [floating_operation_operands runtime_arguments_check];rewrite ConditionTyped,XTyped;reflexivity. }
  unfold eval_runtime_if,eval_typed_if;rewrite Typed.
  destruct value as [ty bits|ty].
  - destruct (Z.eqb bits 0) eqn:Zero.
    + apply Z.eqb_eq in Zero;subst bits;floating_in_reduce;rewrite (eval_guarded_zero _ _ _ _ Args);cbn [bind_execution].
      destruct fuel as [|fuel];[left;cbn [eval_region_in_context];rewrite ?Context;reflexivity|right].
      cbn [eval_region_in_context];rewrite ?Context;cbn [bind_execution exit_eqb lookup_bindings].
      rewrite Input;cbn [bind_execution check_runtime_region_result check_typed_region_result].
      cbn [runtime_arguments_check];rewrite XTyped;cbn [andb bind_execution check_typed_region_result
        runtime_arguments_check];rewrite XTyped;cbn [andb bind_instruction_results bind_execution
        bind_runtime_values].
      destruct (bind_fresh env result (FloatingBinding x));reflexivity.
    + apply Z.eqb_neq in Zero.
      floating_in_reduce;rewrite (eval_guarded_selected _ _ _ _ _ Zero Args).
      destruct fuel as [|[|fuel]];[left;cbn [eval_region_in_context];rewrite ?Context;reflexivity| |].
      * cbn [eval_region_in_context];rewrite ?Context;unfold eval_instruction_in_context;rewrite ?Context;cbn [bind_execution].
        rewrite ?Context;cbn [bind_execution lookup_bindings];rewrite Input;cbn [bind_execution].
        floating_in_reduce;destruct (eval_floating iw (FloatSoftwareUnary algorithm) [FloatingBinding x]) as [v|r| |r|r] eqn:Exp;
          cbn [bind_execution check_typed_region_result bind_instruction_results];try (right;reflexivity).
        unfold bind_fresh at 1;rewrite Fresh;cbn [bind_execution eval_region_in_context];left.
        rewrite ?Context;reflexivity.
      * right;cbn [eval_region_in_context];rewrite ?Context;unfold eval_instruction_in_context;rewrite ?Context;cbn [bind_execution].
        rewrite ?Context;cbn [bind_execution lookup_bindings];rewrite Input;cbn [bind_execution].
        floating_in_reduce;destruct (eval_floating iw (FloatSoftwareUnary algorithm) [FloatingBinding x]) as [v|r| |r|r] eqn:Exp;
          cbn [bind_execution check_typed_region_result bind_instruction_results];try reflexivity.
        pose proof (eval_software_typed _ _ _ _ Exp) as VTyped.
        unfold bind_fresh at 1;rewrite Fresh;cbn [bind_execution eval_region_in_context].
        rewrite ?Context;cbn [bind_execution exit_eqb lookup_bindings];rewrite Nat.eqb_refl.
        unfold check_runtime_region_result,check_typed_region_result;cbn [bind_execution].
        rewrite VTyped;cbn [bind_execution].
        unfold bind_instruction_results;cbn [bind_execution bind_runtime_values];rewrite ?VTyped;cbn [bind_execution].
        destruct (bind_fresh env result v);reflexivity.
  - floating_in_reduce;rewrite (eval_guarded_poison _ _ _ _ Args);right;reflexivity.
Qed.

(** With branch fuel of at least two, the conditional never runs out. *)
Theorem guarded_software_conditional_fueled :
  forall iw cfg context fuel env memory loop_fuel run condition result algorithm local input,
  guarded_conditional_premises iw env condition input local ->
  eval_instruction_in_context iw cfg context (S (S fuel)) (eval_region_in_context (S (S fuel)) iw cfg context)
    (IfInstruction condition [result] [FloatingType Binary32] (guarded_then_branch local algorithm input)
      (RegionEnd YieldExit [input])) env memory=
  eval_instruction_in_context iw cfg context loop_fuel run
    (FloatingInstruction result (FloatGuardedSoftwareUnary algorithm) [condition;input]) env memory.
Proof.
  intros iw cfg context fuel env memory loop_fuel run condition result algorithm local input
    [Fresh [[value [Condition Typed]] [x [Input XTyped]]]].
  unfold eval_instruction_in_context,guarded_then_branch.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;
    cbn [bind_execution];[|reflexivity..].
  unfold lookup_scalar;cbn [lookup_bindings];rewrite !Condition;cbn [bind_execution];rewrite Input;
    cbn [bind_execution].
  pose proof (guarded_condition_check _ _ Typed) as ConditionTyped.
  assert (Args:runtime_arguments_check iw (floating_operation_operands (FloatGuardedSoftwareUnary algorithm))
    [ScalarBinding value;FloatingBinding x]=true).
  { cbn [floating_operation_operands runtime_arguments_check];rewrite ConditionTyped,XTyped;reflexivity. }
  unfold eval_runtime_if,eval_typed_if;rewrite Typed.
  destruct value as [ty bits|ty].
  - destruct (Z.eqb bits 0) eqn:Zero.
    + apply Z.eqb_eq in Zero;subst bits;floating_in_reduce;rewrite (eval_guarded_zero _ _ _ _ Args);cbn [bind_execution].
      cbn [eval_region_in_context];rewrite ?Context;cbn [bind_execution exit_eqb lookup_bindings].
      rewrite Input;cbn [bind_execution check_runtime_region_result check_typed_region_result].
      cbn [runtime_arguments_check];rewrite XTyped;cbn [andb bind_execution check_typed_region_result
        runtime_arguments_check];rewrite XTyped;cbn [andb bind_instruction_results bind_execution
        bind_runtime_values].
      destruct (bind_fresh env result (FloatingBinding x));reflexivity.
    + apply Z.eqb_neq in Zero.
      floating_in_reduce;rewrite (eval_guarded_selected _ _ _ _ _ Zero Args).
      cbn [eval_region_in_context];rewrite ?Context;unfold eval_instruction_in_context;rewrite ?Context;cbn [bind_execution].
      rewrite ?Context;cbn [bind_execution lookup_bindings];rewrite Input;cbn [bind_execution].
      floating_in_reduce;destruct (eval_floating iw (FloatSoftwareUnary algorithm) [FloatingBinding x]) as [v|r| |r|r] eqn:Exp;
        cbn [bind_execution check_typed_region_result bind_instruction_results];try reflexivity.
      pose proof (eval_software_typed _ _ _ _ Exp) as VTyped.
      unfold bind_fresh at 1;rewrite Fresh;cbn [bind_execution eval_region_in_context].
      rewrite ?Context;cbn [bind_execution exit_eqb lookup_bindings];rewrite Nat.eqb_refl.
      unfold check_runtime_region_result,check_typed_region_result;cbn [bind_execution].
      rewrite VTyped;cbn [bind_execution].
      unfold bind_instruction_results;cbn [bind_execution bind_runtime_values];rewrite ?VTyped;cbn [bind_execution].
      destruct (bind_fresh env result v);reflexivity.
  - floating_in_reduce;rewrite (eval_guarded_poison _ _ _ _ Args);reflexivity.
Qed.

(** The decoder's replacement is justified for every conditional it replaces. *)
Theorem guarded_software_decoded_semantics :
  forall condition results outputs yes no instruction,
  guarded_software_decoded condition results outputs yes no=Some instruction ->
  exists local input,(forall iw cfg context fuel env memory loop_fuel run,
    guarded_conditional_premises iw env condition input local ->
    (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (IfInstruction condition results outputs yes no) env memory=Exhausted \/
     eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (IfInstruction condition results outputs yes no) env memory=
     eval_instruction_in_context iw cfg context loop_fuel run instruction env memory) /\
    eval_instruction_in_context iw cfg context (S (S fuel)) (eval_region_in_context (S (S fuel)) iw cfg context)
      (IfInstruction condition results outputs yes no) env memory=
    eval_instruction_in_context iw cfg context loop_fuel run instruction env memory).
Proof.
  intros condition results outputs yes no instruction Decoded.
  destruct (guarded_software_decoded_shape _ _ _ _ _ _ Decoded)
    as [result [algorithm [local [input [-> [-> [-> [-> ->]]]]]]]].
  exists local,input;intros iw cfg context fuel env memory loop_fuel run Facts;split.
  - exact (guarded_software_conditional_semantics iw cfg context fuel env memory loop_fuel run
      condition result algorithm local input Facts).
  - exact (guarded_software_conditional_fueled iw cfg context fuel env memory loop_fuel run
      condition result algorithm local input Facts).
Qed.
