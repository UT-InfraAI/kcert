(** Lazy declared software exp: evaluation and the exact decoded shape (#347). *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR FloatingOps FloatingSoftware
  NormalizedStructured.
Import ListNotations.
Open Scope Z_scope.

Definition guarded := FloatGuardedSoftwareUnary SoftwareFP32ExpV2.
Definition word raw := FloatingBinding (FloatBits Binary32 raw).
Definition flag value := ScalarBinding (Bits (Integer W1) value).

(** A false condition returns the operand unchanged, including a raw NaN payload. *)
Example guarded_skip_returns_operand :
  eval_floating Index64 guarded [flag 0;word 1073741824]=Returned (word 1073741824).
Proof. vm_compute;reflexivity. Qed.
Example guarded_skip_keeps_nan_payload :
  eval_floating Index64 guarded [flag 0;word 4290851909]=Returned (word 4290851909).
Proof. vm_compute;reflexivity. Qed.
(** A true condition runs the declared algorithm: exp(0) = 1 and exp(-inf) = +0. *)
Example guarded_run_zero :
  eval_floating Index64 guarded [flag 1;word 0]=Returned (word 1065353216).
Proof. vm_compute;reflexivity. Qed.
Example guarded_run_negative_infinity :
  eval_floating Index64 guarded [flag 1;word 4286578688]=Returned (word 0).
Proof. vm_compute;reflexivity. Qed.
Example guarded_run_matches_unguarded :
  eval_floating Index64 guarded [flag 1;word 3212836864]=
  eval_floating Index64 (FloatSoftwareUnary SoftwareFP32ExpV2) [word 3212836864].
Proof. vm_compute;reflexivity. Qed.
Example guarded_poison_condition_is_undefined : exists reason,
  eval_floating Index64 guarded [ScalarBinding (Poison (Integer W1));word 0]=Undefined reason.
Proof. eexists;vm_compute;reflexivity. Qed.

(** The decoded conditional must be exactly one exp of the else-yielded value. *)
Definition exp_branch local input := RegionDo (FloatingInstruction local (FloatSoftwareUnary SoftwareFP32ExpV2) [input])
  (RegionEnd YieldExit [local]).
Example guarded_shape_accepted :
  guarded_software_decoded 7%nat [9%nat] [FloatingType Binary32] (exp_branch 8%nat 5%nat) (RegionEnd YieldExit [5%nat])=
  Some (FloatingInstruction 9%nat guarded [7%nat;5%nat]).
Proof. reflexivity. Qed.
Example guarded_shape_requires_same_operand :
  guarded_software_decoded 7%nat [9%nat] [FloatingType Binary32] (exp_branch 8%nat 5%nat) (RegionEnd YieldExit [6%nat])=None.
Proof. reflexivity. Qed.
Example guarded_shape_requires_yielded_exp :
  guarded_software_decoded 7%nat [9%nat] [FloatingType Binary32]
    (RegionDo (FloatingInstruction 8%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [5%nat]) (RegionEnd YieldExit [5%nat]))
    (RegionEnd YieldExit [5%nat])=None.
Proof. reflexivity. Qed.
Example guarded_shape_requires_fp32_result :
  guarded_software_decoded 7%nat [9%nat] [FloatingType Binary16] (exp_branch 8%nat 5%nat) (RegionEnd YieldExit [5%nat])=None.
Proof. reflexivity. Qed.
Example guarded_shape_refuses_swapped_branches :
  guarded_software_decoded 7%nat [9%nat] [FloatingType Binary32] (RegionEnd YieldExit [5%nat]) (exp_branch 8%nat 5%nat)=None.
Proof. reflexivity. Qed.
Example guarded_shape_refuses_two_results :
  guarded_software_decoded 7%nat [9%nat;10%nat] [FloatingType Binary32;FloatingType Binary32]
    (exp_branch 8%nat 5%nat) (RegionEnd YieldExit [5%nat])=None.
Proof. reflexivity. Qed.
(** The guarded result relation is exact: the operation is not arithmetic. *)
Example guarded_operation_is_exact : floating_operation_arithmetic guarded=false.
Proof. reflexivity. Qed.
(** The rule is generic in the declared unary: the approximate exponential too. *)
Example guarded_approx_skip_returns_operand :
  eval_floating Index64 (FloatGuardedSoftwareUnary SoftwareFP32ExpApproxV1) [flag 0;word 4290851909]=
  Returned (word 4290851909).
Proof. vm_compute;reflexivity. Qed.
Example guarded_approx_run_matches_unguarded :
  eval_floating Index64 (FloatGuardedSoftwareUnary SoftwareFP32ExpApproxV1) [flag 1;word 3212836864]=
  eval_floating Index64 (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [word 3212836864].
Proof. vm_compute;reflexivity. Qed.
