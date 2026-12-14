From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar NormalizedStructured NormalizedTypes StaticTypes.
From Kcert.Analyses Require Import staging.DenseOutputSource.
From Kcert.Test.ir Require Import OriginalShapeProductCompletionRegression OriginalShapeMulAddPhaseRegression RegisterProductExecutionRegression.
From Kcert.Analyses.staging Require Import ProductExactAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition full_exact_checked(separate:bool)base:=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some original=>match derive_dense_output_source(if separate then separate_source_fma 100 original else original)with
 |Some description=>match certify_product_exact_source Index64 rp_config full_product_shape(full_product_schema 0)
  (combine(map fst full_product_parameters)full_product_types)base full_product_geometry description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example full_FMA_complete_original_candidate_checks:full_exact_checked false 41=true.
Proof. vm_compute;reflexivity. Qed.
Example full_separate_mul_add_complete_original_candidate_checks:full_exact_checked true 901=true.
Proof. vm_compute;reflexivity. Qed.
Example full_product_real_capture_refuses:full_exact_checked false 40=false.
Proof. vm_compute;reflexivity. Qed.
