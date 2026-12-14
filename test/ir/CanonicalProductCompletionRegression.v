(** Real decoded FMA and separate mul/add consumers instantiate the complete
    caller-derived common-K constructor, with range/freshness refusals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue StructuredIR StaticTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import staging.DenseOutputSource staging.RegisterProductRegion.
From Kcert.Test.ir Require Import RegisterProductRewriteRegression RegisterProductExecutionRegression RegisterProductAdmissionRegression.
From Kcert.Analyses.staging Require Import CanonicalProductCompletion.
Import ListNotations.
Open Scope Z_scope.
Definition cpr_buffer argument bytes read write:buffer_requirement:=
 {|buffer_argument:=argument;buffer_alignment:=4;buffer_readable:=read;buffer_writable:=write;
 buffer_initialized:=if read then[{|initialized_start:=ContractViewOffset argument;initialized_length:=ContractConstant bytes|}]else[]|}.
Definition cpr_schema upper_k:input_contract_schema:=
 {|contract_scalars:=[{|scalar_argument:=3;scalar_lower:=0;scalar_upper:=2|};{|scalar_argument:=4;scalar_lower:=0;scalar_upper:=upper_k|}];
 contract_buffers:=[cpr_buffer 0 40 true false;cpr_buffer 1 60 true false;cpr_buffer 2 24 false true];
 contract_separations:=[(0%nat,2%nat);(1%nat,2%nat)]|}.
Definition cpr_parameters:=match decode_annotations Index64 rp_parameters with
 |Some types=>combine(map fst rp_parameters)types|None=>[]end.
Definition cpr_checked base fused upper_k:=match decode_normalized_body Index64 rp_types KernelTerminator[](rp_source fused false 27)with
 |Some original=>match derive_dense_output_source original with
 |Some description=>match certify_canonical_product_ssa Index64 rp_config product_admission_shape(cpr_schema upper_k)cpr_parameters
  base(rp_geometry 3 4)description with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example fma_common_loop_is_productively_admitted_from_caller_schema:cpr_checked 100 true 5=true.
Proof. vm_compute;reflexivity. Qed.
Example separate_mul_add_common_loop_is_productively_admitted_from_caller_schema:cpr_checked 100 false 5=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_root_id_capture_refuses_common_loop:cpr_checked 3 true 5=false.
Proof. vm_compute;reflexivity. Qed.
Example caller_K_exceeding_real_A_B_capacity_refuses_common_loop:cpr_checked 100 true 6=false.
Proof. vm_compute;reflexivity. Qed.
