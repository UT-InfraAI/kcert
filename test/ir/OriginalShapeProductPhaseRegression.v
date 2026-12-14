From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.ir Require Import Scalar NormalizedStructured NormalizedTypes StaticTypes.
From Kcert.Analyses Require Import staging.DenseOutputSource.
From Kcert.Test.ir Require Import OriginalShapeProductCompletionRegression RegisterProductExecutionRegression.
From Kcert.Analyses.staging Require Import ProductPhaseAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition full_publication_checked base extra_k:=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some original=>match derive_dense_output_source original with
 |Some description=>match certify_product_phase_source Index64 rp_config full_product_shape(full_product_schema extra_k)
  (combine(map fst full_product_parameters)full_product_types)base full_product_geometry description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example actual_original_64_member_publication_plans:full_publication_checked 1000 0=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_original_excessive_K_still_refused:full_publication_checked 1000 1=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_original_capture_still_refused:full_publication_checked 0 0=false.
Proof. vm_compute;reflexivity. Qed.

Definition full_access_missing_separation:=match decode_normalized_body Index64 full_product_environment KernelTerminator[]full_product_body with
 |Some original=>match derive_dense_output_source original with
 |Some description=>let schema:=full_product_schema 0 in
  let missing:input_contract_schema:={|contract_scalars:=contract_scalars schema;contract_buffers:=contract_buffers schema;contract_separations:=[]|}in
  match certify_product_phase_source Index64 rp_config full_product_shape missing
   (combine(map fst full_product_parameters)full_product_types)1000 full_product_geometry description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example actual_original_read_write_alias_contract_refused:full_access_missing_separation=false.
Proof. vm_compute;reflexivity. Qed.
