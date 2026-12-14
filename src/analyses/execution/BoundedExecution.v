(** * Complete execution with fresh SSA definitions outside a checked bound.
    Every source identity, including nested binders and return operands, stays
    below the bound. Generated bindings may differ above it. Exact returned
    values and final memory are preserved without an extensionality axiom.
    These are the scoped execution laws at the scope of identities below the bound. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured MixedOperands StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.SequenceScheduling base.BoundedEnvironment execution.BoundedStructured.
From Kcert.Analyses Require Import scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution.
Import ListNotations.

Lemma bounded_index_operands : forall operands bound iw first second,
  environments_agree_below bound first second -> identities_below bound (dynamic_index_identities operands) ->
  resolve_index_operands iw first operands=resolve_index_operands iw second operands.
Proof.
  intros operands bound;exact(scoped_index_operands operands (fun id=>(id<bound)%nat)).
Qed.
Theorem bounded_bind_runtime_values : forall ids bound first second values local,
  environments_agree_below bound first second -> identities_below bound ids -> bind_runtime_values first ids values=Returned local ->
  exists after,bind_runtime_values second ids values=Returned after /\ environments_agree_below bound local after.
Proof.
  intros ids bound;exact(scoped_bind_runtime_values ids (fun id=>(id<bound)%nat)).
Qed.
Theorem bounded_bind_instruction_results : forall ids bound first second outcome local final,
  environments_agree_below bound first second -> identities_below bound ids -> bind_instruction_results first ids outcome=Returned (local,final) ->
  exists after,bind_instruction_results second ids outcome=Returned (after,final) /\ environments_agree_below bound local after.
Proof.
  intros ids bound;exact(scoped_bind_instruction_results ids (fun id=>(id<bound)%nat)).
Qed.
Definition bounded_region_runners bound (first second:region_runner) := forall expected types body env other memory values final,
  bounded_structured_region bound body -> environments_agree_below bound env other -> first expected types body env memory=Returned (values,final) ->
  second expected types body other memory=Returned (values,final).

Theorem bounded_instruction_complete : forall bound iw cfg context fuel first_run second_run instruction first second memory local final,
  bounded_structured_instruction bound instruction -> environments_agree_below bound first second -> bounded_region_runners bound first_run second_run ->
  eval_instruction_in_context iw cfg context fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg context fuel second_run instruction second memory=Returned (after,final) /\
    environments_agree_below bound local after.
Proof.
  intros bound;exact(scoped_instruction_complete (fun id=>(id<bound)%nat)).
Qed.

Theorem bounded_region_complete : forall fuel bound iw cfg context expected types body first second memory values final,
  bounded_structured_region bound body -> environments_agree_below bound first second ->
  eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) ->
  eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final).
Proof.
  intros fuel bound;exact(scoped_region_complete fuel (fun id=>(id<bound)%nat)).
Qed.

Theorem bounded_region_completion_equivalent : forall fuel bound iw cfg context expected types body first second memory values final,
  bounded_structured_region bound body -> environments_agree_below bound first second ->
  (eval_region_in_context fuel iw cfg context expected types body first memory=Returned (values,final) <->
   eval_region_in_context fuel iw cfg context expected types body second memory=Returned (values,final)).
Proof.
  intros fuel bound;exact(scoped_region_completion_equivalent fuel (fun id=>(id<bound)%nat)).
Qed.
