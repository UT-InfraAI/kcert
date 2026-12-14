(** * Exact scratch/tid bindings through actual structured loop frames. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.StructuredBindingFrame execution.StructuredControlFrame.
Import ListNotations.
Definition publication_bindings partial_id flag_id index_id partial_view flag_view lane (env:runtime_environment) :=
  env partial_id=Some(FloatingMemrefBinding Binary32 partial_view) /\
  env flag_id=Some(MemrefBinding flag_view) /\env index_id=Some(ScalarBinding(Bits Index lane)).
Theorem publication_bindings_stable : forall partial_id flag_id index_id partial_view flag_view lane,
  environment_frame_property(publication_bindings partial_id flag_id index_id partial_view flag_view lane).
Proof.
  intros partial_id flag_id index_id partial_view flag_view lane before after Preserved [Partial[Flag Tid]].
  unfold publication_bindings;repeat split;eapply Preserved;eassumption.
Qed.
Theorem actual_publication_binding_frame_step : forall root iw cfg context control memory active final
    partial_id flag_id index_id partial_view flag_view lane,
  check_execution_context iw context=Returned tt ->
  structured_control_frame root(publication_bindings partial_id flag_id index_id partial_view flag_view lane)control ->
  step_thread iw cfg context control memory=Returned(active,final) ->
  structured_control_frame root(publication_bindings partial_id flag_id index_id partial_view flag_view lane)active.
Proof. intros;eapply structured_control_step_frame;[apply publication_bindings_stable|eassumption|eassumption|eassumption]. Qed.
Theorem actual_publication_binding_frame_execution : forall root iw cfg context control memory active final
    partial_id flag_id index_id partial_view flag_view lane,
  check_execution_context iw context=Returned tt ->
  structured_control_frame root(publication_bindings partial_id flag_id index_id partial_view flag_view lane)control ->
  thread_execution iw cfg context control memory active final ->
  structured_control_frame root(publication_bindings partial_id flag_id index_id partial_view flag_view lane)active.
Proof. intros;eapply structured_execution_frame;[eassumption|eassumption|apply publication_bindings_stable|eassumption]. Qed.
Theorem publication_binding_frame_current : forall root expected types region env rest partial_id flag_id index_id partial_view flag_view lane,
  structured_control_frame root(publication_bindings partial_id flag_id index_id partial_view flag_view lane)
    (ThreadRunning expected types region env rest) ->
  publication_bindings partial_id flag_id index_id partial_view flag_view lane env.
Proof. intros root expected types region env rest partial_id flag_id index_id partial_view flag_view lane [_[Current _]];exact Current. Qed.
