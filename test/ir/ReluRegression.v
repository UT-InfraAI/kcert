(** Exact scalar ReLU results and tiled launch examples. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingCompute FloatingOps.
From Kcert.Policies.kernelbench_relu Require Import Specification Plans.
Import ListNotations.
Open Scope Z_scope.

Example relu_signed_zeros : relu_result [0;2147483648]=[0;0].
Proof. vm_compute;reflexivity. Qed.
Example relu_subnormals : relu_result [1;8388607;2147483649;2155872255]=[1;8388607;0;0].
Proof. vm_compute;reflexivity. Qed.
Example relu_finite : relu_result [1065353216;3212836864;2139095039;4286578687]=[1065353216;0;2139095039;0].
Proof. vm_compute;reflexivity. Qed.
Example relu_infinities : relu_result [2139095040;4286578688]=[2139095040;0].
Proof. vm_compute;reflexivity. Qed.
Example relu_quiet_nan_payloads : relu_result [2143363909;4290917462]=[2143363909;4290917462].
Proof. vm_compute;reflexivity. Qed.
Example relu_signaling_nan_payloads : relu_result [2139169605;4286653253]=[2139169605;4286653253].
Proof. vm_compute;reflexivity. Qed.
Example relu_checked_negative_zero : relu_scalar_evaluate 2147483648=
  Returned (FloatingBinding (FloatBits Binary32 0)).
Proof. vm_compute;reflexivity. Qed.
Example relu_checked_nan_transport : relu_scalar_evaluate 4286653253=
  Returned (FloatingBinding (FloatBits Binary32 4286653253)).
Proof. vm_compute;reflexivity. Qed.
Example relu_invalid_representation : match relu_scalar_evaluate 4294967296 with
  Unsupported _=>true | _=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example relu_striped_second_item : relu_index 256 4 1 7 2=1543.
Proof. reflexivity. Qed.
Example relu_grid_stride_tile : relu_grid_tile 1728 7 2=3463.
Proof. reflexivity. Qed.
Example relu_empty_result : relu_result []=[].
Proof. reflexivity. Qed.
