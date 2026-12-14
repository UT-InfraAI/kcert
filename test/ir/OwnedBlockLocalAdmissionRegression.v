(** * The local capability is produced by the existing checked source admission. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import contextual.ContextualAdmission admission.OwnedBlockLocalAdmission.
Import ListNotations.
Open Scope Z_scope.
Definition dims x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition shape:launch_shape:={|launch_grid:=dims 1 1 1;launch_block:=dims 32 1 1|}.
Definition true_operation:scalar_operation:={|scalar_instruction:=Constant 1;scalar_operands:=[];
  scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition zero_true:=RegionDo(FloatingInstruction 24(FloatConstant Binary32 0)[])
  (RegionDo(ScalarInstruction 25 true_operation[])(RegionEnd YieldExit[24;25]%nat )).
Definition accepted {A}(value:option A):=match value with Some _=>true|None=>false end.
Definition checked ids region:=certify_phase_local_region Index64(launch_context_scope shape)
  (certify_contextual_launch_instruction Index64 shape)[]ids region.
Example source_admission_constructs_zero_true_local_phase:accepted(checked[40;41]%nat zero_true)=true.
Proof. vm_compute;reflexivity. Qed.
Example local_phase_refuses_duplicate_result_identity:accepted(checked[40;40]%nat zero_true)=false.
Proof. vm_compute;reflexivity. Qed.
Example local_phase_refuses_result_arity_mismatch:accepted(checked[40]%nat zero_true)=false.
Proof. vm_compute;reflexivity. Qed.
Example local_phase_refuses_swapped_scalar_types:
  accepted(checked[40;41]%nat (RegionDo(FloatingInstruction 24(FloatConstant Binary32 0)[])
    (RegionDo(ScalarInstruction 25 true_operation[])(RegionEnd YieldExit[25;24]%nat ))))=false.
Proof. vm_compute;reflexivity. Qed.
Example local_phase_refuses_unproved_result:
  accepted(checked[40;41]%nat (RegionEnd YieldExit[24;25]%nat ))=false.
Proof. vm_compute;reflexivity. Qed.
Example readonly_local_phase_refuses_store:
  accepted(checked[40;41]%nat (RegionDo(StoreInstruction 0 24[20]%nat )zero_true))=false.
Proof. vm_compute;reflexivity. Qed.
Example readonly_local_phase_refuses_local_barrier:
  accepted(checked[40;41]%nat (RegionDo(BarrierInstruction{|barrier_site:=7;barrier_operand_types:=[];barrier_result_types:=[];
    barrier_properties:=[]|}[])zero_true))=false.
Proof. vm_compute;reflexivity. Qed.
Example zero_local_capability_is_actual_checked_package:
  exists certificate,checked[40;41]%nat zero_true=Some certificate.
Proof.
  destruct(checked[40;41]%nat zero_true)as [certificate|]eqn:E.
  - exists certificate;reflexivity.
  - pose proof source_admission_constructs_zero_true_local_phase as H;rewrite E in H;discriminate.
Qed.
