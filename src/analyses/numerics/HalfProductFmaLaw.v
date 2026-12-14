(** The executable half-dot FMA operation satisfies the reference FMA law. *)
From Kcert.Spec.numerics Require Import HalfProductFma.
From Kcert.Analyses Require Import halfdot.HalfDotFmaExecution.

Theorem proved_half_dot_fma_operation_law : forall iw,half_dot_fma_operation_law iw.
Proof.
  intros iw;unfold half_dot_fma_operation_law,half_dot_value_pair.
  intros lhs rhs extended_left extended_right product initial multiply_args add_args Hleft Hright Hpair Hmultiply Hadd.
  exact (eval_half_product_fma_runtime iw lhs rhs extended_left extended_right product initial
    multiply_args add_args Hleft Hright Hpair Hmultiply Hadd).
Qed.
