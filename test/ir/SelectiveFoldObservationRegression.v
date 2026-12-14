(** Full-capacity selective output geometry and source-schema refusals. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingCompute FloatingConversions
  FloatingOps FloatingSoftware StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ArithmeticObservation.
From Kcert.Analyses.ordered Require Import SelectiveFoldObservation.
Import ListNotations.
Open Scope nat_scope.

Definition obs_iconst id value := ScalarInstruction id
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition obs_ibin id opcode left right := ScalarInstruction id
  {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|} [left;right].
Definition obs_pair := [FloatingType Binary32;FloatingType Binary32].
Definition obs_fold := fold_right RegionDo (RegionEnd YieldExit [25;27])
  [obs_ibin 18 Mul 15 7;obs_ibin 19 Add 12 18;obs_ibin 20 Add 19 14;
   LoadInstruction 21 0 [20];
   FloatingInstruction 22 (FloatCompare Binary32 FloatOrderedGreater) [21;16];
   FloatingInstruction 23 (FloatCompare Binary32 FloatUnordered) [21;21];
   FloatingInstruction 24 (FloatSelect Binary32) [22;21;16];
   FloatingInstruction 25 (FloatSelect Binary32) [23;21;24];
   FloatingInstruction 26 (FloatSoftwareUnary SoftwareFP32ExpV2) [21];
   FloatingInstruction 27 (FloatBinary Binary32 NearestEven ComputeAdd) [17;26]].
Definition obs_column maxview := fold_right RegionDo (RegionEnd YieldExit [])
  [ForInstruction 4 9 5 15 [16;17] [10;8] [28;29] obs_pair obs_fold;
   obs_ibin 30 Add 13 14;StoreInstruction maxview 28 [30];StoreInstruction 2 29 [30]].
Definition obs_source chunk lanes terms maxview :=
  fold_right RegionDo
   (RegionDo (ForInstruction 4 3 5 11 [] [] [] []
    (fold_right RegionDo
     (RegionDo (ForInstruction 4 7 5 14 [] [] [] [] (obs_column maxview)) (RegionEnd YieldExit []))
     [obs_ibin 12 Mul 11 6;obs_ibin 13 Mul 11 7])) (RegionEnd ReturnExit []))
   [obs_iconst 4 0%Z;obs_iconst 5 1%Z;obs_iconst 6 chunk;obs_iconst 7 lanes;
    FloatingInstruction 8 (FloatConstant Binary32 0%Z) [];obs_iconst 9 terms;
    FloatingInstruction 10 (FloatConstant Binary32 4286578688%Z) []].
Definition obs_view extent := FloatingMemrefType Binary32
  {|constraint_element:=Store32;constraint_space:=GlobalSpace;constraint_offset:=Some 0%Z;
    constraint_extents:=[Some extent];constraint_strides:=[Some 1%Z];constraint_identity:=true|}.
Definition obs_parameters inputs outputs := [(0,obs_view inputs);(1,obs_view outputs);(2,obs_view outputs);(3,ScalarType Index)].
Definition obs_schema pairs := {|contract_scalars:=[];contract_buffers:=[];contract_separations:=pairs|}.
Definition obs_good_schema := obs_schema [(0,1);(0,2);(1,2)].
Definition obs_plan pitch := {|arithmetic_format:=Binary32;arithmetic_count_argument:=3;
  arithmetic_elements_per_count:=pitch;arithmetic_output_arguments:=[2]|}.

Example compact_complete_mixed_views_relax_only_sum :
  derive_selective_fold_observation Index64 obs_good_schema (obs_parameters 128%Z 16%Z)
    (obs_source 32%Z 4%Z 8%Z 1)=Some (obs_plan 4%Z).
Proof. vm_compute;reflexivity. Qed.
Example original_capacity_mixed_views_relax_only_sum :
  derive_selective_fold_observation Index64 obs_good_schema (obs_parameters 1610612736%Z 6291456%Z)
    (obs_source 8192%Z 32%Z 256%Z 1)=Some (obs_plan 32%Z).
Proof. vm_compute;reflexivity. Qed.
Example missing_output_separation_refuses_despite_distinct_witness :
  derive_selective_fold_observation Index64 (obs_schema [(0,1);(0,2)]) (obs_parameters 128%Z 16%Z)
    (obs_source 32%Z 4%Z 8%Z 1)=None.
Proof. vm_compute;reflexivity. Qed.
Example reversed_declared_separation_is_accepted :
  derive_selective_fold_observation Index64 (obs_schema [(0,1);(0,2);(2,1)]) (obs_parameters 128%Z 16%Z)
    (obs_source 32%Z 4%Z 8%Z 1)=Some (obs_plan 4%Z).
Proof. vm_compute;reflexivity. Qed.
Example same_view_exact_and_arithmetic_roles_refuse :
  derive_selective_fold_observation Index64 obs_good_schema (obs_parameters 128%Z 16%Z)
    (obs_source 32%Z 4%Z 8%Z 2)=None.
Proof. vm_compute;reflexivity. Qed.

