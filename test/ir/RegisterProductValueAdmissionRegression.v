From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedStructured NormalizedTypes StaticTypes.
From Kcert.Analyses Require Import staging.DenseOutputSource.
From Kcert.Test.ir Require Import OriginalShapeProductCompletionRegression OriginalShapeMulAddPhaseRegression RegisterProductExecutionRegression.
From Kcert.Analyses.staging Require Import ProductValueAdmission.
Import ListNotations.
Definition full_value_checked(separate:bool):=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some original=>match derive_dense_output_source(if separate then separate_source_fma 100 original else original)with
 |Some description=>match certify_product_value_source Index64 rp_config full_product_shape(full_product_schema 0)
  (combine(map fst full_product_parameters)full_product_types)1000 full_product_geometry description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example full_FMA_value_checks:full_value_checked false=true.
Proof. vm_compute;reflexivity. Qed.
Example full_separate_mul_add_value_checks:full_value_checked true=true.
Proof. vm_compute;reflexivity. Qed.
