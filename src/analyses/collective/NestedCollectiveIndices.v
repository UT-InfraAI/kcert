(** * Source-derived index facts under arbitrary collective schedules. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier FixedViews Trace
  Progress OperationalCommutation SingleThread.
From Kcert.Analyses Require Import prefix.PurePrefix mapping.NestedOwnership memory.IndexProvenance mapping.NestedIndexOwnership collective.CollectiveControlInvariant admission.MappedCollectiveAdmission.
Import ListNotations.
Definition nested_index_invariant ids prefix initial setup body settings context control :=
  nested_index_owned (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
    ids prefix initial setup body control.
Definition nested_collective_indices P ids prefix initial setup body state :=
  collective_control_invariant P (nested_index_invariant ids prefix initial setup body) state.
Theorem nested_collective_indices_step : forall P ids prefix initial setup body state action next events,
  forallb pure_prefix_instruction prefix=true -> forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_collective_indices P ids prefix initial setup body state -> traced_action action state=Returned (next,events) ->
  nested_collective_indices P ids prefix initial setup body next.
Proof.
  intros P ids prefix initial setup body state action next events Hprefix Hsetup Hbody Hfree Hstate E.
  unfold nested_collective_indices in *;eapply collective_control_invariant_step;[|exact Hstate|exact E].
  intros context control memory active final Hcontext Howned Estep.
  eapply nested_index_step_preserves;[eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hsetup|exact Hbody|
    exact Hfree|exact Howned|exact Estep].
Qed.
Theorem nested_collective_indices_reachable : forall P ids prefix initial setup body launch,
  forallb pure_prefix_instruction prefix=true -> forallb nested_leaf_instructionb setup=true -> nested_leaf_regionb body=true ->
  affine_column_freeb (nested_row_affine ids prefix setup)=true ->
  nested_collective_indices P ids prefix initial setup body launch -> forall state,reachable_collective launch state ->
  nested_collective_indices P ids prefix initial setup body state.
Proof.
  intros P ids prefix initial setup body launch Hprefix Hsetup Hbody Hfree Hlaunch state Hreachable.
  unfold nested_collective_indices in *;eapply collective_control_invariant_reachable;[|exact Hlaunch|exact Hreachable].
  intros context control memory active final Hcontext Howned Estep.
  eapply nested_index_step_preserves;[eapply bound_context_execution;exact Hcontext|exact Hprefix|exact Hsetup|exact Hbody|
    exact Hfree|exact Howned|exact Estep].
Qed.
