(** * Pure SSA steps for checked software arithmetic expansions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
Import ListNotations.
Definition software_bind env id value : runtime_environment :=
 fun other=>if Nat.eqb other id then Some value else env other.
Theorem software_floating_region_step : forall fuel iw cfg context expected types result operation operands next
 env memory args value,
 check_execution_context iw context=Returned tt -> lookup_bindings env operands=Returned args ->
 eval_floating iw operation args=Returned value -> env result=None ->
 eval_region_in_context (S fuel) iw cfg context expected types
  (RegionDo (FloatingInstruction result operation operands) next) env memory=
 eval_region_in_context fuel iw cfg context expected types next (software_bind env result value) memory.
Proof.
 intros fuel iw cfg context expected types result operation operands next env memory args value Context Lookup Computed Fresh.
 cbn [eval_region_in_context];rewrite Context;cbn [bind_execution].
 unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution].
 rewrite Lookup;cbn [bind_execution];rewrite (eval_floating_in_reference _ _ _ _ _ Computed);cbn [bind_execution].
 unfold bind_fresh;rewrite Fresh;reflexivity.
Qed.
Theorem software_true_if : forall iw types yes no memory,
 eval_runtime_if iw types (Bits (Integer W1) 1%Z) yes no memory=
 check_runtime_region_result iw types (yes memory).
Proof. intros;destruct iw;reflexivity. Qed.
Theorem software_scalar_region_step : forall fuel iw cfg context expected types result operation operands next
 env memory args value,
 check_execution_context iw context=Returned tt -> lookup_scalars env operands=Returned args ->
 eval_scalar iw operation args=Returned value -> env result=None ->
 eval_region_in_context (S fuel) iw cfg context expected types
  (RegionDo (ScalarInstruction result operation operands) next) env memory=
 eval_region_in_context fuel iw cfg context expected types next (software_bind env result (ScalarBinding value)) memory.
Proof.
 intros fuel iw cfg context expected types result operation operands next env memory args value Context Lookup Computed Fresh.
 cbn [eval_region_in_context];rewrite Context;cbn [bind_execution].
 unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution].
 rewrite Lookup;cbn [bind_execution];rewrite Computed;cbn [bind_execution].
 unfold bind_fresh;rewrite Fresh;reflexivity.
Qed.
Definition software_true_operation : scalar_operation := {|
 scalar_instruction:=Constant 1%Z;scalar_operands:=[];
 scalar_result:=Integer W1;scalar_properties:=[]|}.
Theorem software_true_operation_exact : forall iw,
 eval_scalar iw software_true_operation []=Returned (Bits (Integer W1) 1%Z).
Proof. intros [];reflexivity. Qed.
Theorem software_true_prefix_frame : forall iw cfg context fuel run id env memory,
 check_execution_context iw context=Returned tt -> env id=None ->
 eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id software_true_operation []) env memory=
 Returned(software_bind env id (ScalarBinding (Bits (Integer W1) 1%Z)),memory).
Proof.
 intros iw cfg context fuel run id env memory Context Fresh.
 unfold eval_instruction_in_context;rewrite Context;cbn [bind_execution lookup_scalars].
 rewrite software_true_operation_exact;cbn [bind_execution];unfold bind_fresh;rewrite Fresh;reflexivity.
Qed.
