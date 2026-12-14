(** * Typed integer, floating-point, and memref bindings in the shared SCF controller *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import RuntimeBinding ExecutionOutcome.
From Kcert.Spec.ir Require Export Structured RuntimeTypes.
Definition runtime_region_result := typed_region_result runtime_binding.
Definition check_runtime_region_result iw types := @check_typed_region_result runtime_binding (runtime_arguments_check iw types).
Definition runtime_loop_body := typed_loop_body runtime_binding.
Definition run_runtime_for fuel iw types := @run_typed_for runtime_binding fuel iw (runtime_arguments_check iw types).
Definition eval_runtime_for fuel iw types := @eval_typed_for runtime_binding fuel iw (runtime_arguments_check iw types).
Definition eval_runtime_if iw types := @eval_typed_if runtime_binding iw (runtime_arguments_check iw types).
Theorem check_runtime_region_result_typed : forall iw types o values memory,
  check_runtime_region_result iw types o = Returned (values,memory) -> runtime_arguments_check iw types values=true.
Proof. intros. eapply check_typed_region_result_typed;exact H. Qed.
Theorem eval_runtime_for_result_typed : forall fuel iw types body lower upper step values memory out next,
  eval_runtime_for fuel iw types body lower upper step values memory=Returned (out,next) -> runtime_arguments_check iw types out=true.
Proof. intros. eapply eval_typed_for_result_typed;exact H. Qed.
Theorem eval_runtime_if_result_typed : forall iw types condition yes no memory out next,
  eval_runtime_if iw types condition yes no memory=Returned (out,next) -> runtime_arguments_check iw types out=true.
Proof. intros. eapply eval_typed_if_result_typed;exact H. Qed.

(** Exact value transport is independent of scalar numerical semantics. *)
Theorem run_runtime_for_identity_result : forall fuel iw types iv upper step values memory out next,
  run_runtime_for fuel iw types (fun _ carried m => Returned (carried,m))
    iv upper step values memory = Returned (out,next) -> out = values /\ next = memory.
Proof.
  induction fuel as [|fuel IH]; intros iw types iv upper step values memory out next H;
    cbn in H; destruct (Z.ltb iv upper); try discriminate; try (inversion H; auto).
  destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
  unfold check_typed_region_result in H; cbn in H.
  destruct (runtime_arguments_check iw types values); cbn in H; [|discriminate].
  eapply IH; exact H.
Qed.
