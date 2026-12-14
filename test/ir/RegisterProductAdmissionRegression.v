(** Actual decoded member loops have universal, finite readonly admission.
    The admitted range includes empty rows/K and inactive private slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue StructuredIR StaticTypes
 NormalizedStructured SequenceAdmission.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualPurePrefixFacts
 contextual.ContextualValueAdmissionTree mapping.SerialRectangularForm
 staging.DenseOutputSource staging.DenseMemberAdmission staging.RegisterProductRegion.
From Kcert.Forms.loop_register_product Require Import Rewrite.
From Kcert.Test.ir Require Import RegisterProductRewriteRegression.
Import ListNotations.
Open Scope Z_scope.
Definition product_admission_shape:launch_shape:=
 {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|}.
Definition product_admission_inputs:admission_facts:=
 [(20%nat,AdmissionFloatingView Binary32 10 true false);
  (22%nat,AdmissionFloatingView Binary32 15 true false);
  (33%nat,AdmissionFloatingView Binary32 6 true true);
  (49%nat,AdmissionIndex 0 3);(48%nat,AdmissionIndex 0 6)].
Definition product_members_admit base geometry fused:=
 match decode_normalized_body Index64 rp_types KernelTerminator[](rp_source fused false 27)with
 |Some original=>match derive_dense_output_source original with
 |Some description=>match certify_launch_pure_prefix Index64 product_admission_shape product_admission_inputs
  (rectangular_prefix(dense_output_grid description))with
 |Some root=>match certify_launch_pure_prefix Index64 product_admission_shape(contextual_pure_next_facts _ _ _ _ root)
  (product_generated_prefix base geometry description)with
 |Some generated=>match certify_private_members Index64 product_admission_shape(contextual_pure_next_facts _ _ _ _ generated)
  base geometry description(seq 0(product_member_count geometry))with Some _=>true|None=>false end
 |None=>false end|None=>false end|None=>false end|None=>false end.
Definition product_complete_candidate_admits base geometry fused:=
 match describe_normalized_product_grid(rp_source fused false 27)with
 |Some source=>match decode_normalized_body Index64 rp_types KernelTerminator[]
  (normalized_register_product_body base geometry source)with
 |Some candidate=>match certify_contextual_mapped_value_tree Index64 product_admission_shape ReturnExit
  product_admission_inputs[]candidate with Some _=>true|None=>false end
 |None=>false end|None=>false end.
Example every_fma_member_including_inactive_tail_has_completion:
 product_members_admit 100(rp_geometry 3 4)true=true.
Proof. vm_compute;reflexivity. Qed.
Example every_separate_mul_add_member_including_empty_K_has_completion:
 product_members_admit 100(rp_geometry 3 4)false=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_fma_product_has_complete_contextual_tree:
 product_complete_candidate_admits 100(rp_geometry 3 4)true=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_separate_mul_add_product_has_complete_contextual_tree:
 product_complete_candidate_admits 100(rp_geometry 3 4)false=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_prefix_capture_refuses_member_admission:
 product_members_admit 3(rp_geometry 3 4)true=false.
Proof. vm_compute;reflexivity. Qed.
Example generated_prefix_capture_refuses_complete_candidate:
 product_complete_candidate_admits 3(rp_geometry 3 4)true=false.
Proof. vm_compute;reflexivity. Qed.
