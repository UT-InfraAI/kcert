(** The existing finite post admission supplies ordinary leader evaluation. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding ExecutionOutcome SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValuePrefix correspondence.OwnedPostDispatch.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
From Kcert.Analyses Require Import correspondence.CanonicalPostFactory.
Import ListNotations.
Definition canonical_leader_region_admission iw shape facts roles parameters prefix region
 (checked:checked_canonical_post iw shape facts roles parameters prefix region):=
 contextual_value_tree_admission _ _ _ _ _ _(postrelease_yes_tree _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ checked)).
Definition canonical_leader_region_budget iw shape facts roles parameters prefix region
 (checked:checked_canonical_post iw shape facts roles parameters prefix region):=
 N.to_nat(contextual_value_region_admission_budget _ _ _ _ _ _(canonical_leader_region_admission _ _ _ _ _ _ _ checked)).
Theorem actual_canonical_leader_ordinary_evaluation_total:forall iw shape facts roles parameters prefix region
 (checked:checked_canonical_post iw shape facts roles parameters prefix region)cfg context base env memory fuel,
 launch_context_scope shape context ->check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base
  (contextual_prefix_facts _ _ _ _(postrelease_prefix_certificate _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ checked)))env ->
 memory_initialized_extension base memory ->
 (canonical_leader_region_budget _ _ _ _ _ _ _ checked<=fuel)%nat ->
 exists final,eval_region_in_context fuel iw cfg context YieldExit[]
  (postrelease_yes _ _ _ _(canonical_dispatch _ _ _ _ _ _ _ checked))env memory=Returned([],final) /\
 memory_initialized_extension base final.
Proof.
 intros iw shape facts roles parameters prefix region checked cfg context base env memory fuel Scope Context Models Initialized Budget.
 destruct(contextual_value_region_admission_total _ _ _ _ _ _(canonical_leader_region_admission _ _ _ _ _ _ _ checked)
 cfg context base env memory fuel Scope Context Models Initialized Budget)as(values&final&Run&Typed&Extension).
 inversion Typed;subst values;exists final;split;assumption.
Qed.
