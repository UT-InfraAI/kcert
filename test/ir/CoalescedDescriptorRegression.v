(** Layout evidence survives actual setup, address, and floating prefixes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding Memref RankedLayout LaunchContext ThreadStep PhaseAdmission.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import memory.BoundedIndexArithmetic affine.LaunchDimensionConstants prefix.PurePrefix coalesce.CoalescedLaunch coalesce.CoalescedIRRewrite coalesce.CoalescedSetup coalesce.CoalescedMacroProgress.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedDescriptorProperties CoalescedControlLayouts.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedPreparedLayouts.
Import ListNotations.
Open Scope Z_scope.
Definition descriptor_dimensions x y z:dimensions:={|dim_x:=x;dim_y:=y;dim_z:=z|}.
Definition descriptor_shape:launch_shape:={|launch_grid:=descriptor_dimensions 4 1 1;launch_block:=descriptor_dimensions 4 1 1|}.
Definition descriptor_physical:launch_context:={|context_launch:=coalesced_launch 2 descriptor_shape;
 context_block_coordinates:=descriptor_dimensions 1 0 0;context_thread_coordinates:=descriptor_dimensions 7 0 0|}.
Definition descriptor_root:memref_descriptor:={|view_allocation:=901;view_element:=Store32;view_space:=WorkgroupSpace;
 view_offset:=0;view_extents:=[8];view_strides:=[1]|}.
Definition descriptor_caller:memref_descriptor:={|view_allocation:=17;view_element:=Store16;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[2;4];view_strides:=[4;1]|}.
Definition descriptor_environment:runtime_environment:=fun id=>
 if Nat.eqb id 60 then Some(MemrefBinding descriptor_root)else
 if Nat.eqb id 0 then Some(MemrefBinding descriptor_caller)else
 if Nat.eqb id 2 then Some(ScalarBinding(Bits Index 3))else None.
Lemma descriptor_initial_layouts:coalesced_descriptor_property descriptor_injective descriptor_environment.
Proof.
 intros id view Known;unfold descriptor_environment in Known.
 destruct(Nat.eqb id 60), (Nat.eqb id 0), (Nat.eqb id 2);try discriminate;
 inversion Known;subst view;apply identity_descriptor_injective;split;reflexivity.
Qed.
Definition descriptor_prefix:=coalesced_setup_prefix 2 100++coalesced_index_instructions 100 103 2++
 [FloatingInstruction 110(FloatConstant Binary32 2147483648)[];
 ScalarInstruction 111(launch_index_constant 9)[]].
Definition descriptor_after prefix:=match eval_pure_prefix Index64(PhysicalContext a100_launch_limits descriptor_physical)prefix descriptor_environment with
 |Returned environment=>environment|_=>fun _=>None end.
Example descriptor_actual_prefix_completes:
 eval_pure_prefix Index64(PhysicalContext a100_launch_limits descriptor_physical)descriptor_prefix descriptor_environment=
 Returned(descriptor_after descriptor_prefix).
Proof. vm_compute;reflexivity. Qed.
Example descriptor_full_prefix_preserves_layouts:
 coalesced_descriptor_property descriptor_injective(descriptor_after descriptor_prefix).
Proof.
 eapply coalesced_prefix_descriptor_property with(instructions:=descriptor_prefix)(environment:=descriptor_environment)(iw:=Index64)(context:=PhysicalContext a100_launch_limits descriptor_physical);[vm_compute;reflexivity|exact descriptor_initial_layouts|exact descriptor_actual_prefix_completes].
Qed.
Example descriptor_partial_address_preserves_layouts:
 coalesced_descriptor_property descriptor_injective(descriptor_after(firstn 4 descriptor_prefix)).
Proof.
 eapply coalesced_prefix_descriptor_property with(instructions:=firstn 4 descriptor_prefix)(environment:=descriptor_environment)(iw:=Index64)(context:=PhysicalContext a100_launch_limits descriptor_physical);[vm_compute;reflexivity|exact descriptor_initial_layouts|vm_compute;reflexivity].
Qed.
Example descriptor_last_address_is_interleaved:
 descriptor_after descriptor_prefix 104%nat=Some(ScalarBinding(Bits Index 7)).
Proof. vm_compute;reflexivity. Qed.
Example descriptor_rank_two_caller_kept:
 descriptor_after descriptor_prefix 0%nat=Some(MemrefBinding descriptor_caller).
Proof. vm_compute;reflexivity. Qed.
Example descriptor_scratch_root_kept:
 descriptor_after descriptor_prefix 60%nat=Some(MemrefBinding descriptor_root).
Proof. vm_compute;reflexivity. Qed.
Example descriptor_fp_negative_zero_stays_scalar:
 descriptor_after descriptor_prefix 110%nat=Some(FloatingBinding(FloatBits Binary32 2147483648)).
Proof. vm_compute;reflexivity. Qed.
Definition descriptor_alias:memref_descriptor:={|view_allocation:=17;view_element:=Store32;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[4];view_strides:=[0]|}.
Example descriptor_alias_is_not_admitted:~descriptor_injective descriptor_alias.
Proof.
 intros Injective;pose proof(Injective[0][1]eq_refl eq_refl eq_refl)as Impossible;discriminate.
Qed.
Example descriptor_failed_prefix_has_no_success_evidence:
 match eval_pure_prefix Index64(PhysicalContext a100_launch_limits descriptor_physical)
 [ScalarInstruction 60(launch_index_constant 9)[]]descriptor_environment with Returned _=>false|_=>true end=true.
Proof. vm_compute;reflexivity. Qed.
Example descriptor_partial_macro_history_keeps_layouts:
 coalesced_control_descriptor_property descriptor_injective
 (ThreadRunning ReturnExit[](fold_right RegionDo(RegionEnd ReturnExit[])(skipn 4 descriptor_prefix))
 (descriptor_after(firstn 4 descriptor_prefix))FinishThread).
Proof.
 eapply coalesced_history_descriptor_property with(instructions:=descriptor_prefix)(initial:=descriptor_environment)
 (iw:=Index64)(context:=PhysicalContext a100_launch_limits descriptor_physical)(P:=descriptor_injective)
 (control:=ThreadRunning ReturnExit[](fold_right RegionDo(RegionEnd ReturnExit[])(skipn 4 descriptor_prefix))
 (descriptor_after(firstn 4 descriptor_prefix))FinishThread).
 - vm_compute;reflexivity.
 - exact descriptor_initial_layouts.
 - exists(firstn 4 descriptor_prefix),(skipn 4 descriptor_prefix),(descriptor_after(firstn 4 descriptor_prefix));split;
   [symmetry;apply firstn_skipn|];split;[vm_compute;reflexivity|];split;[vm_compute;reflexivity|reflexivity].
Qed.
