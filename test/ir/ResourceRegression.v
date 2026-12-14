(** * Static storage, inspected binary budgets, and portable device restrictions *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch Resources.
From Kcert.Spec.machine Require Import ByteEncoding StaticAttributions.
From Kcert.Spec.profiles.a100_v0 Require Import Resources.
From Kcert.Test.ir Require Import BarrierRegression StaticAttributionRegression.
Import ListNotations BarrierRegression.
Open Scope Z_scope.
Definition resources registers allocated shared local stack threads : binary_resources :=
  {|binary_registers_thread:=registers;binary_allocated_registers_block:=allocated;binary_static_workgroup_bytes:=shared;
    binary_local_bytes_thread:=local;binary_stack_bytes_thread:=stack;binary_maximum_block_threads:=threads|}.
Definition declaration bytes := StaticAttributionRegression.declaration 6 WorkgroupAttribution Store8 0 [bytes] [1].
Definition admit ds r dynamic := check_baseline_resources a100_resource_limits shape ds r dynamic.
Definition two_thread := resources 32 256 16 0 0 1024.
Example declared_and_binary_resources_fit_the_baseline : admit [declaration 16] two_thread 0=true.
Proof. vm_compute. reflexivity. Qed.
Example exact_static_capacity_is_accepted : admit [declaration 49152] (resources 32 256 49152 0 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example one_byte_above_declared_static_capacity_is_rejected : admit [declaration 49153] two_thread 0=false.
Proof. vm_compute. reflexivity. Qed.
Example compiled_padding_can_exceed_the_source_byte_sum : admit [declaration 15] two_thread 0=true.
Proof. vm_compute. reflexivity. Qed.
Example compiler_elimination_can_reduce_inspected_storage : admit [declaration 16] (resources 32 256 0 0 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example one_byte_above_binary_static_capacity_is_rejected : admit [] (resources 32 256 49153 0 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example multiple_declarations_count_once_per_block : admit [declaration 24576;declaration 24576] (resources 32 256 49152 0 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example static_attributions_do_not_use_dynamic_opt_in : admit [declaration 166912] two_thread 0=false.
Proof. vm_compute. reflexivity. Qed.
Example any_dynamic_shared_memory_is_outside_the_baseline : admit [] two_thread 1=false.
Proof. vm_compute. reflexivity. Qed.
Example negative_dynamic_shared_memory_is_rejected : admit [] two_thread (-1)=false.
Proof. vm_compute. reflexivity. Qed.
Example per_thread_register_overflow_is_rejected : admit [] (resources 256 512 0 0 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example an_underreported_register_allocation_is_rejected : admit [] (resources 32 63 0 0 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example register_allocation_padding_has_its_own_block_budget : admit [] (resources 32 65537 0 0 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example negative_binary_resources_are_rejected : admit [] (resources (-1) 0 0 0 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example function_specific_thread_limits_can_restrict_the_launch : admit [] (resources 32 256 0 0 0 1) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example invalid_function_thread_limits_are_rejected : admit [] (resources 32 256 0 0 0 0) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example exact_local_storage_capacity_is_accepted : admit [] (resources 32 256 0 524288 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example one_byte_above_local_capacity_is_rejected : admit [] (resources 32 256 0 524289 0 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example stack_and_local_storage_share_the_local_budget : admit [] (resources 32 256 0 524288 1 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example the_stack_policy_is_an_additional_restriction : admit [] (resources 32 256 0 0 65537 1024) 0=false.
Proof. vm_compute. reflexivity. Qed.
Example exact_stack_policy_can_fit_the_local_budget : admit [] (resources 32 256 0 458752 65536 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Definition restricted : resource_limits :=
  {|resource_static_workgroup_limit:=8192;resource_register_thread_limit:=64;resource_register_block_limit:=32768;
    resource_local_thread_limit:=131072;resource_stack_thread_policy:=32768;
    resource_register_allocation_unit:=256;resource_register_sub_partitions:=4|}.
Example a_restricted_device_contract_is_recognized : check_resource_restriction restricted a100_resource_limits=true.
Proof. vm_compute. reflexivity. Qed.
Example a_tighter_device_can_reject_a_valid_architecture_requirement :
  check_baseline_resources restricted shape [declaration 8193] two_thread 0=false /\ admit [declaration 8193] two_thread 0=true.
Proof. vm_compute. auto. Qed.
Example device_contracts_cannot_increase_architecture_limits : check_resource_restriction a100_resource_limits restricted=false.
Proof. vm_compute. reflexivity. Qed.
Example malformed_limits_are_rejected : check_resource_limits
  {|resource_static_workgroup_limit:=(-1);resource_register_thread_limit:=255;resource_register_block_limit:=65536;
    resource_local_thread_limit:=524288;resource_stack_thread_policy:=65536;
    resource_register_allocation_unit:=256;resource_register_sub_partitions:=4|}=false.
Proof. vm_compute. reflexivity. Qed.
Example many_blocks_do_not_multiply_per_block_static_storage :
  check_baseline_resources a100_resource_limits {|launch_grid:=xyz 100 10 2;launch_block:=xyz 2 1 1|}
    [declaration 49152] (resources 32 256 49152 0 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example restricted_acceptance_specializes_to_the_a100_instance : forall ds r dynamic,
  check_baseline_resources restricted shape ds r dynamic=true -> admit ds r dynamic=true.
Proof.
  intros. apply (checked_restricted_resources restricted a100_resource_limits shape ds r dynamic);[vm_compute;reflexivity|vm_compute;reflexivity|exact H].
Qed.
(** #1115, measured on the A100 (GPU 1, 2026-11-24): 288 threads at 200 registers fit the flat 65,536 budget
    (57,600) but are refused at launch, since 12 warps of 6,400 registers exceed it; 168 registers launch. *)
Definition smsp_shape := {|launch_grid:=xyz 1 1 1;launch_block:=xyz 288 1 1|}.
Example a_block_over_the_register_sub_partitions_is_rejected :
  check_baseline_resources a100_resource_limits smsp_shape [] (resources 200 57600 0 0 0 1024) 0=false /\
  launch_registers_block a100_resource_limits smsp_shape (resources 200 57600 0 0 0 1024)=76800.
Proof. vm_compute. auto. Qed.
Example a_block_within_the_register_sub_partitions_is_accepted :
  check_baseline_resources a100_resource_limits smsp_shape [] (resources 168 48384 0 0 0 1024) 0=true.
Proof. vm_compute. reflexivity. Qed.
Example all_accepted_baseline_plans_have_zero_dynamic_memory : forall ds r dynamic,
  admit ds r dynamic=true -> dynamic=0.
Proof. intros. destruct (checked_baseline_static_storage _ _ _ _ _ H) as [_ [_ Hz]]. exact Hz. Qed.
