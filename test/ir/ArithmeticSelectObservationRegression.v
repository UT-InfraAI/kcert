From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingCompute FloatingMode FloatingConversions StructuredIR.
From Kcert.Analyses Require Import base.ArithmeticObservation.
Import ListNotations.

Definition selected_arithmetic_body :=
  RegionDo (LoadInstruction 3 0 [2%nat])
  (RegionDo (FloatingInstruction 4 (FloatCompare Binary32 FloatOrderedLessEqual) [3%nat;10%nat])
  (RegionDo (FloatingInstruction 5 (FloatBinary Binary32 NearestEven ComputeMultiply) [3%nat;11%nat])
  (RegionDo (FloatingInstruction 6 (FloatSelect Binary32) [4%nat;5%nat;3%nat])
  (RegionDo (StoreInstruction 1 6 [2%nat]) (RegionEnd YieldExit []))))).
Example selected_arithmetic_outputs : arithmetic_store_views_format Binary32 2 [] selected_arithmetic_body=Some [1%nat].
Proof. reflexivity. Qed.
Example transport_after_unused_arithmetic_refused : arithmetic_store_views_format Binary32 2 [5%nat]
  (RegionDo (StoreInstruction 1 3 [2%nat]) (RegionEnd YieldExit []))=None.
Proof. reflexivity. Qed.
Example select_without_arithmetic_refused : arithmetic_store_views_format Binary32 2 []
  (RegionDo (FloatingInstruction 6 (FloatSelect Binary32) [4%nat;5%nat;3%nat])
    (RegionDo (StoreInstruction 1 6 [2%nat]) (RegionEnd YieldExit [])))=None.
Proof. reflexivity. Qed.
Example select_wrong_format_refused : arithmetic_store_views_format Binary32 2 [5%nat]
  (RegionDo (FloatingInstruction 6 (FloatSelect Binary16) [4%nat;5%nat;3%nat])
    (RegionDo (StoreInstruction 1 6 [2%nat]) (RegionEnd YieldExit [])))=None.
Proof. reflexivity. Qed.
