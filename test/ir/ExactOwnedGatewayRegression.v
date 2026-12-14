(** Zero recipes do not replace complete execution evidence. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceNumericalContext NumericalExecutionHandle TrackedExecutionHistory TrackedExecutionCatalog ExactTrackedCatalog.
From Kcert.Numerics.registry Require Import RegisteredExactGateway.
Import ListNotations.
Section Regression.
Context {target} {session:source_session target} {policy} {relations}
 (context:@source_numerical_context target session policy relations).
Definition untagged_initial : tracked_execution_handle context :=
 {|tracked_execution_core:=initial_numerical_execution_handle context;
   tracked_execution_exact:=None|}.
Example empty_replay_rejects_even_a_zero_recipe : forall catalog,
 exact_tracked_catalog_replay context catalog untagged_initial []=
 ExtensionRejected UnprovedPassPremise.
Proof. reflexivity. Qed.
Example empty_replay_keeps_actual_initial_proof : forall catalog,
 exact_tracked_catalog_replay context catalog (initial_tracked_execution_handle context) []=
 ExtensionAccepted (initial_tracked_execution_handle context).
Proof. reflexivity. Qed.
End Regression.
Print Assumptions exact_catalog_replay_complete_outcome_iff_original.
Print Assumptions registered_exact_replay_preserves_complete_memory.
