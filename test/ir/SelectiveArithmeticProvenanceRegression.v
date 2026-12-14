(** Selective carry provenance, actual decoded GEMM reuse and scope refusals.
    No product-transform registration or whole observer claim is made here. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingConversions
  FloatingOps FloatingSoftware StructuredIR RuntimeTypes NormalizedStructured NormalizedPrimitive.
From Kcert.Analyses Require Import execution.StructuredArithmeticProvenance.
From Kcert.Forms.loop_register_product Require Import Rewrite.
From Kcert.Test.ir Require Import RegisterProductRewriteRegression.
From Kcert.Analyses.execution Require Import SelectiveArithmeticProvenance.
Import ListNotations.
Open Scope nat_scope.

Definition pair_float := [FloatingType Binary32;FloatingType Binary32].
Definition mixed_max_sum_body := fold_right RegionDo (RegionEnd YieldExit [44;46])
  [LoadInstruction 40 0 [20];
   FloatingInstruction 41 (FloatCompare Binary32 FloatOrderedGreater) [40;21];
   FloatingInstruction 42 (FloatCompare Binary32 FloatUnordered) [40;40];
   FloatingInstruction 43 (FloatSelect Binary32) [41;40;21];
   FloatingInstruction 44 (FloatSelect Binary32) [42;40;43];
   FloatingInstruction 45 (FloatSoftwareUnary SoftwareFP32ExpV2) [40];
   FloatingInstruction 46 (FloatBinary Binary32 NearestEven ComputeAdd) [22;45]].
Definition mixed_max_sum_source sum_seed :=
  RegionDo (FloatingInstruction 10 (FloatConstant Binary32 4286578688%Z) [])
  (RegionDo (FloatingInstruction 11 (FloatConstant Binary32 sum_seed) [])
  (RegionDo (ForInstruction 0 1 2 20 [21;22] [10;11] [30;31] pair_float mixed_max_sum_body)
    (RegionEnd YieldExit [30;31]))).
Example mixed_max_remains_exact_sum_is_arithmetic :
  summarize_selective_region 128 pair_float [] (mixed_max_sum_source 0%Z)=Some [false;true].
Proof. vm_compute;reflexivity. Qed.
Example nan_seed_cannot_gain_permission_despite_later_arithmetic :
  summarize_selective_region 128 pair_float [] (mixed_max_sum_source 2143289635%Z)=Some [false;false].
Proof. vm_compute;reflexivity. Qed.

Definition coupled_raw_body := fold_right RegionDo (RegionEnd YieldExit [40;41])
  [FloatingInstruction 40 (FloatSelect Binary32) [9;22;22];LoadInstruction 41 0 [20]].
Definition coupled_raw_source :=
  RegionDo (FloatingInstruction 10 (FloatConstant Binary32 0%Z) [])
  (RegionDo (ForInstruction 0 1 2 20 [21;22] [10;10] [30;31] pair_float coupled_raw_body)
    (RegionEnd YieldExit [30;31])).
Example coupled_carry_raw_load_drops_both_real_source_flags :
  summarize_selective_region 128 pair_float [] coupled_raw_source=Some [false;false].
Proof. vm_compute;reflexivity. Qed.
Example load_rebinding_does_not_keep_an_earlier_safe_binding :
  summarize_selective_region 16 [FloatingType Binary32] []
    (RegionDo (FloatingInstruction 10 (FloatConstant Binary32 0%Z) [])
     (RegionDo (LoadInstruction 10 0 [1]) (RegionEnd YieldExit [10])))=Some [false].
Proof. vm_compute;reflexivity. Qed.
Example unsafe_unselected_branch_remains_unsafe :
  summarize_selective_region 32 [FloatingType Binary32] []
    (RegionDo (IfInstruction 9 [10] [FloatingType Binary32]
      (RegionDo (FloatingInstruction 11 (FloatConstant Binary32 0%Z) []) (RegionEnd YieldExit [11]))
      (RegionDo (LoadInstruction 12 0 [1]) (RegionEnd YieldExit [12])))
      (RegionEnd YieldExit [10]))=Some [false].
Proof. vm_compute;reflexivity. Qed.
Example public_bit_exposure_is_not_a_provenance_passthrough :
  summarize_selective_region 32 [FloatingType Binary32] []
    (RegionDo (FloatingInstruction 10 (FloatConstant Binary32 0%Z) [])
    (RegionDo (FloatingInstruction 11 (FloatBitcast false Binary32) [10])
    (RegionDo (FloatingInstruction 12 (FloatBitcast true Binary32) [11])
      (RegionEnd YieldExit [12]))))=None.
Proof. vm_compute;reflexivity. Qed.

Fixpoint first_carry_summary fuel facts body := match fuel with
  | O=>None
  | S fuel=>match body with
    | RegionDo instruction following=>match instruction with
      | ForInstruction _ _ _ _ _ _ results types _=>
          summarize_selective_region 512 types facts
            (RegionDo instruction (RegionEnd YieldExit results))
      | _=>match arithmetic_primitive_update facts instruction with
        | Some next=>first_carry_summary fuel next following | None=>None end end
    | _=>None end end.
Definition actual_gemm_carry_summary := match describe_normalized_product_grid (rp_source true false 27) with
  | None=>None
  | Some grid=>match decode_normalized_body Index64 rp_types KernelTerminator []
      (normalized_register_product_body 100 (rp_geometry 3 4) grid) with
    | None=>None | Some source=>first_carry_summary 128 [] source end end.
Example actual_decoded_gemm_product_has_twelve_safe_carries :
  actual_gemm_carry_summary=Some (repeat true 12).
Proof. vm_compute;reflexivity. Qed.

