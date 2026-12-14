(** * Memory-independent execution of generated scalar prefixes.
    Successful bindings preserve every earlier caller binding. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.IterationFootprints.
Import ListNotations.
Open Scope string_scope.

(** Declared hardware arithmetic is not pure: the pure evaluator has no
    hardware model (#370). *)
Definition pure_prefix_instruction instruction := match instruction with
  | ScalarInstruction _ _ _ | GpuIdentityInstruction _ _ _=>true
  | FloatingInstruction _ operation _=>negb (floating_operation_hardware operation)
  | _=>false end.
Definition eval_pure_instruction iw context instruction env : execution_outcome runtime_environment :=
  bind_execution (check_execution_context iw context) (fun _=>match instruction with
  | ScalarInstruction result operation operands=>
      bind_execution (lookup_scalars env operands) (fun args=>
        bind_execution (eval_scalar iw operation args) (fun value=>bind_fresh env result (ScalarBinding value)))
  | FloatingInstruction result operation operands=>
      bind_execution (lookup_bindings env operands) (fun args=>
        bind_execution (eval_floating iw operation args) (fun value=>bind_fresh env result value))
  | GpuIdentityInstruction result operation operands=>match context with
      | PhysicalContext limits physical=>bind_execution (lookup_scalars env operands) (fun args=>
          bind_execution (eval_gpu_identity iw limits physical operation args) (fun value=>bind_fresh env result (ScalarBinding value)))
      | _=>Unsupported "GPU identity needs physical context" end
  | _=>Unsupported "memory or structured prefix" end).
Fixpoint eval_pure_prefix iw context prefix env := match prefix with
  | []=>Returned env
  | instruction::following=>bind_execution (eval_pure_instruction iw context instruction env)
      (fun local=>eval_pure_prefix iw context following local) end.

(** Closes a [pure_prefix_instruction] goal of a floating instruction whose
    operation a checker restricts to non-hardware operations. *)
Ltac pure_prefix_floating :=
  match goal with |- context [floating_operation_hardware ?o]=>destruct o;cbn in *;try discriminate;try reflexivity end.

Theorem pure_instruction_memory_independent : forall iw cfg context fuel run instruction env memory,
  pure_prefix_instruction instruction=true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=
  bind_execution (eval_pure_instruction iw context instruction env) (fun local=>Returned (local,memory)).
Proof.
  intros iw cfg context fuel run instruction env memory Hpure.
  destruct instruction;cbn [pure_prefix_instruction] in Hpure;try discriminate;
    unfold eval_instruction_in_context,eval_pure_instruction;
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution];try reflexivity.
  all:try (destruct context;[reflexivity|]).
  all:repeat match goal with
    | H:negb (floating_operation_hardware ?o)=true |- context [eval_floating_in ?hw ?i ?o ?a]=>
        rewrite (eval_floating_in_non_hardware hw i o a (proj1 (Bool.negb_true_iff _) H))
    | |- context[bind_execution ?outcome ?callback]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
        destruct outcome as [payload|reason| |reason|reason];cbn [bind_execution];try reflexivity
    end.
Qed.
Theorem pure_instruction_preserves_existing : forall iw context instruction env local,
  eval_pure_instruction iw context instruction env=Returned local -> existing_bindings_preserved env local.
Proof.
  intros iw context instruction env local E;unfold eval_pure_instruction in E.
  destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  destruct instruction;try discriminate.
  all:try (destruct context;[discriminate|]).
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
        let equation:=fresh "Eoperation" in destruct outcome as [payload|reason| |reason|reason] eqn:equation;
        cbn [bind_execution] in E;try discriminate
    end.
  all:eapply bind_fresh_preserves_existing;exact E.
Qed.
Theorem pure_prefix_preserves_existing : forall prefix iw context env local,
  eval_pure_prefix iw context prefix env=Returned local -> existing_bindings_preserved env local.
Proof.
  induction prefix as [|instruction following IH];intros iw context env local E;cbn [eval_pure_prefix] in E.
  - inversion E;subst;intros id value H;exact H.
  - destruct (eval_pure_instruction _ _ _ _) as [middle|r| |r|r] eqn:Emiddle;cbn [bind_execution] in E;try discriminate.
    intros id value H;apply (IH _ _ _ _ E id value);eapply pure_instruction_preserves_existing;[exact Emiddle|exact H].
Qed.
Theorem pure_prefix_append : forall first second iw context env,
  eval_pure_prefix iw context (first++second) env=
  bind_execution (eval_pure_prefix iw context first env) (fun local=>eval_pure_prefix iw context second local).
Proof.
  induction first as [|instruction following IH];intros second iw context env;cbn [app eval_pure_prefix];[reflexivity|].
  destruct (eval_pure_instruction _ _ _ _) as [local|r| |r|r];cbn [bind_execution];[apply IH|reflexivity|reflexivity|reflexivity|reflexivity].
Qed.
