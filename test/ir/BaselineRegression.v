(** * Versioned target admission binds modeled contracts, resources, and invocations *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Resources Visibility Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory ThreadStep Interleaving Barrier Trace FiniteMemory LaunchCoverage
  KernelArguments StaticAttributions AttributedInvocation.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline Visibility.
From Kcert.Test.ir Require Import BarrierRegression InvocationRegression AttributedInvocationRegression ResourceRegression.
Import ListNotations BarrierRegression.
Open Scope string_scope.
Open Scope list_scope.
Definition target := a100_default_target "test-device-0".
Definition identity fragment profile architecture device backend abi recipe : target_selection :=
  {|selection_fragment:=fragment;selection_profile:=profile;selection_architecture:=architecture;selection_device:=device;
    selection_backend:=backend;selection_abi:=abi;selection_recipe:=recipe|}.
Definition receipt selection function digest usage : resource_receipt :=
  {|receipt_selection:=selection;receipt_function:=function;receipt_binary_digest:=digest;receipt_usage:=usage|}.
Definition usage := ResourceRegression.two_thread.
Definition proof_receipt := receipt (a100_selection "test-device-0") "kernel" "binary-1" usage.
Definition request r := check_target_request target shape AttributedInvocationRegression.declarations 0 "kernel" "binary-1" r.
Definition changed id := receipt id "kernel" "binary-1" usage.
Example the_selected_a100_instance_accepts_a_bound_request : request proof_receipt=true.
Proof. vm_compute. reflexivity. Qed.
Example a_different_fragment_is_rejected : request (changed
  (identity "gpu-core-float/v1" "a100-core-int/v1" "sm_80" "test-device-0" "nvptx" "nvptx64-canonical-index64/v1" "nvptx64-static-int-llvm22.1.8/v1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_profile_version_is_rejected : request (changed
  (identity "gpu-core-int/v1" "a100-core-int/v2" "sm_80" "test-device-0" "nvptx" "nvptx64-canonical-index64/v1" "nvptx64-static-int-llvm22.1.8/v1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_architecture_is_rejected : request (changed
  (identity "gpu-core-int/v1" "a100-core-int/v1" "sm_90" "test-device-0" "nvptx" "nvptx64-canonical-index64/v1" "nvptx64-static-int-llvm22.1.8/v1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_device_is_rejected : request (changed (a100_selection "test-device-1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_backend_is_rejected : request (changed
  (identity "gpu-core-int/v1" "a100-core-int/v1" "sm_80" "test-device-0" "amdgpu" "nvptx64-canonical-index64/v1" "nvptx64-static-int-llvm22.1.8/v1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example short_pointer_abi_evidence_is_rejected : request (changed
  (identity "gpu-core-int/v1" "a100-core-int/v1" "sm_80" "test-device-0" "nvptx" "nvptx32/v1" "nvptx64-static-int-llvm22.1.8/v1"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_recipe_is_rejected : request (changed
  (identity "gpu-core-int/v1" "a100-core-int/v1" "sm_80" "test-device-0" "nvptx" "nvptx64-canonical-index64/v1" "unversioned-recipe"))=false.
Proof. vm_compute. reflexivity. Qed.
Example a_different_function_is_rejected : request (receipt (a100_selection "test-device-0") "other" "binary-1" usage)=false.
Proof. vm_compute. reflexivity. Qed.
Example changed_binary_identity_invalidates_the_receipt : request (receipt (a100_selection "test-device-0") "kernel" "binary-2" usage)=false.
Proof. vm_compute. reflexivity. Qed.
Example empty_expected_device_identity_is_rejected :
  check_target_request (a100_default_target "") shape [] 0 "kernel" "binary-1" (receipt (a100_selection "") "kernel" "binary-1" usage)=false.
Proof. vm_compute. reflexivity. Qed.
Example empty_expected_binary_identity_is_rejected :
  check_target_request target shape [] 0 "kernel" "" (receipt (a100_selection "test-device-0") "kernel" "" usage)=false.
Proof. vm_compute. reflexivity. Qed.
Example empty_function_identity_is_rejected :
  check_target_request target shape [] 0 "" "binary-1" (receipt (a100_selection "test-device-0") "" "binary-1" usage)=false.
Proof. vm_compute. reflexivity. Qed.
Example target_limits_still_reject_excessive_block_geometry : check_target_request target
  {|launch_grid:=xyz 1 1 1;launch_block:=xyz 1025 1 1|} [] 0 "kernel" "binary-1" proof_receipt=false.
Proof. vm_compute. reflexivity. Qed.
Example target_admission_does_not_accept_dynamic_memory :
  check_target_request target shape [] 1 "kernel" "binary-1" proof_receipt=false.
Proof. vm_compute. reflexivity. Qed.
Example bound_identity_does_not_bypass_binary_resource_checks :
  request (receipt (a100_selection "test-device-0") "kernel" "binary-1" (ResourceRegression.resources 32 256 49153 0 0 1024))=false.
Proof. vm_compute. reflexivity. Qed.
Definition run body r schedule := execute_target_invocation target shape body AttributedInvocationRegression.contexts
  InvocationRegression.parameters InvocationRegression.values InvocationRegression.caller
  AttributedInvocationRegression.declarations AttributedInvocationRegression.instances 0 "kernel" "binary-1" r schedule.
Example a_selected_target_executes_real_private_loads_and_stores :
  AttributedInvocationRegression.observe (run AttributedInvocationRegression.private_program proof_receipt (pairs 5))=
  Returned (Some (true,Some 42%Z,Some 42%Z),[Some false;Some false;Some false],6%nat).
Proof. vm_compute. reflexivity. Qed.
Example a_selected_target_executes_shared_communication_and_retirement :
  AttributedInvocationRegression.observe (run AttributedInvocationRegression.shared_program proof_receipt
    (pairs 3++[ReleaseBlock 0]++pairs 3))=Returned (Some (true,Some 42%Z,Some 42%Z),[Some false;Some false;Some false],7%nat).
Proof. vm_compute. reflexivity. Qed.
Example a_wrong_receipt_is_rejected_before_execution :
  run AttributedInvocationRegression.returns (receipt (a100_selection "test-device-0") "kernel" "wrong" usage) pair_steps=
  Unsupported "target identity, launch, or resources".
Proof. vm_compute. reflexivity. Qed.
Example incomplete_execution_is_still_exhaustion :
  run AttributedInvocationRegression.private_program proof_receipt pair_steps=Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example all_successful_selected_runs_finish_the_full_grid : forall body r schedule next events,
  run body r schedule=Returned (next,events) -> launch_pool_complete next /\
  Forall (fun thread => thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads next).
Proof. intros. eapply target_invocation_complete;exact H. Qed.
Example all_successful_selected_runs_have_the_selected_visibility_witness : forall body r schedule next events,
  run body r schedule=Returned (next,events) -> exists sources,
  admitted_visibility a100_visibility_contract (listed_memory
    (invocation_entries InvocationRegression.caller AttributedInvocationRegression.instances)) events sources.
Proof. intros. eapply (target_invocation_visibility target);exact H. Qed.
