(** Shared observation format checks on arithmetic and transport sources. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingMode FloatingCompute StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import base.ArithmeticObservation.
Import ListNotations.
Local Open Scope nat_scope.
Definition format_body format := RegionDo (LoadInstruction 4 0 [3])
  (RegionDo (LoadInstruction 5 1 [3])
  (RegionDo (FloatingInstruction 6 (FloatBinary format NearestEven ComputeMultiply) [4;5])
  (RegionDo (StoreInstruction 2 6 [3]) (RegionEnd YieldExit [])))).
Example binary16_views : arithmetic_store_views_format Binary16 3 [] (format_body Binary16)=Some [2%nat].
Proof. reflexivity. Qed.
Example binary32_views : arithmetic_store_views_format Binary32 3 [] (format_body Binary32)=Some [2%nat].
Proof. reflexivity. Qed.
Example mismatched_format_refused : arithmetic_store_views_format Binary16 3 [] (format_body Binary32)=None.
Proof. reflexivity. Qed.
Example raw_transport_store_refused : arithmetic_store_views_format Binary16 3 []
  (RegionDo (LoadInstruction 4 0 [3]) (RegionDo (StoreInstruction 2 4 [3]) (RegionEnd YieldExit [])))=None.
Proof. reflexivity. Qed.
Example wrong_index_refused : arithmetic_store_views_format Binary16 3 [6%nat]
  (RegionDo (StoreInstruction 2 6 [4]) (RegionEnd YieldExit []))=None.
Proof. reflexivity. Qed.
