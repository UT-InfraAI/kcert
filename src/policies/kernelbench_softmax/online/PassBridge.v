(** * The #418 model is the [loop.online_softmax] candidate (#1061).
    [softmax_output] of NumericalPolicy.v (the six-stage source of this package, with its operation-by-operation
    source correspondence and its NumPy cases) is, definition for definition, the [online_output] of the
    numerics layer (numerics/online/OnlineSoftmax.v), whose every-tree bound [online_softmax_bound] the pass
    refinement [online_softmax_pass_refines] uses; the exact softmax is the same function too. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy.
From Kcert.Numerics.online Require Import RowTail OnlineSoftmax.
Open Scope R_scope.

Theorem softmax_bridge_output : forall T L R W2 x i,online_output T L R W2 x i=softmax_output T L R W2 x i.
Proof. reflexivity. Qed.
Theorem softmax_bridge_exact : forall W x i,row_exact W x i=softmax_exact W x i.
Proof. reflexivity. Qed.
Theorem softmax_bridge_width : forall T L R W2,online_width T L R W2=softmax_width T L R W2.
Proof. reflexivity. Qed.
