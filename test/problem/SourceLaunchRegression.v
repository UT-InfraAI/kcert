(** Launch-stage architecture tests. Fixtures use existing admitted sources.
    No public pass or production kernel proof is registered here. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Resources.
From Kcert.Spec.machine Require Import CompactParticipants ByteMemory TraceFraming LaunchContext SerialInvocation NormalizedInvocation SourceInitialization BinaryPhaseSchedule.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceStepCheck SourceApi.
From Kcert.Tests Require Import InputContractRegression SourceAdmissionRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Lemma increment_intake_succeeds : match intake_serial_source target (source false) selector full_schema (values 2) (entries 16) with
  Some _=>True | None=>False end.
Proof. vm_compute;exact I. Qed.
Definition increment_checked : checked_serial_source target (source false) selector full_schema.
Proof.
  pose proof increment_intake_succeeds as H.
  destruct (intake_serial_source target (source false) selector full_schema (values 2) (entries 16)) as [checked|];[exact checked|contradiction].
Defined.
Definition launched_increment:=serial_launched_source _ _ _ _ increment_checked.
Definition promotion : source_step target (source false) selector full_schema (SerialSourceStage increment_checked).
Proof.
  refine (@Build_source_step target (source false) selector full_schema
    (SerialSourceStage increment_checked) (source false)
    (LaunchedSourceStage launched_increment) eq_refl _).
  intros input memory Hi Hout;exact Hout.
Defined.
Definition promoted_stage:=compose_source_step _ _ _ _ _ (initial_source_stage _ _ _ _ increment_checked) promotion.
Definition launch_session : source_session target :=
  {|session_original:=source false;session_selector:=selector;session_schema:=full_schema;session_admission:=increment_checked|}.
Definition generic_byte n id offset := match source_api_execute target launch_session promoted_stage (values n) (entries 16) with
  Returned ([],memory)=>memory_cell memory id offset | _=>None end.
Example generic_collective_executor_completes_empty_loop : generic_byte 0 1 0=None.
Proof. vm_compute;reflexivity. Qed.
Example generic_collective_executor_has_the_source_result : generic_byte 2 1 0=Some 249.
Proof. vm_compute;reflexivity. Qed.
Example generic_collective_executor_preserves_output_tail : generic_byte 2 1 8=None.
Proof. vm_compute;reflexivity. Qed.
Example generic_collective_executor_preserves_input : generic_byte 4 0 0=Some 0.
Proof. vm_compute;reflexivity. Qed.
Example generic_collective_executor_checks_actual_caller :
  match source_api_execute target launch_session promoted_stage (values 5) (entries 16) with Returned _=>true | _=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example promoted_stage_uses_the_common_engine : stage_generation _ _ _ _ _ promoted_stage=1%nat.
Proof. reflexivity. Qed.
Example api_launch_comes_from_the_admitted_stage : source_api_launch target launch_session promoted_stage=serial_launch_shape.
Proof. reflexivity. Qed.
Example api_dynamic_comes_from_the_admitted_stage : source_api_dynamic target launch_session promoted_stage=0.
Proof. reflexivity. Qed.
Example serial_operand_certifier_rejects_a_general_launched_stage :
  certify_source_step target (source false) selector full_schema (LaunchedSourceStage launched_increment) (source true)=None.
Proof. reflexivity. Qed.
Example binary_scheduler_rejects_an_insufficient_completion_budget :
  match source_stage_prepare target (source false) selector full_schema (LaunchedSourceStage launched_increment)
    (serial_input (values 2) (entries 16)) with
  | Returned prepared=>run_binary_phase_schedule 1 (prepared_initial prepared)=Exhausted | _=>False end.
Proof. vm_compute;reflexivity. Qed.

Definition two_thread_shape : launch_shape :=
  {|launch_grid:={|dim_x:=1;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=2;dim_y:=1;dim_z:=1|}|}.
Definition two_thread_plan : source_launch_plan :=
  {|source_plan_shape:=two_thread_shape;source_plan_participants:=ExplicitParticipants [];source_plan_dynamic:=0|}.
Example launch_adapter_keeps_caller_data :
  input_values (source_launch_input two_thread_plan (serial_input (values 2) (entries 16)))=values 2 /\
  input_caller (source_launch_input two_thread_plan (serial_input (values 2) (entries 16)))=entries 16 /\
  input_instances (source_launch_input two_thread_plan (serial_input (values 2) (entries 16)))=[].
Proof. repeat split;reflexivity. Qed.
Definition resource_receipt_for maximum : resource_receipt :=
  {|receipt_selection:=selected_identity target;receipt_function:=selector_function selector;receipt_binary_digest:="launch-test";
    receipt_usage:={|binary_registers_thread:=1;binary_allocated_registers_block:=256;binary_static_workgroup_bytes:=0;
      binary_local_bytes_thread:=0;binary_stack_bytes_thread:=0;binary_maximum_block_threads:=maximum|}|}.
Definition launch_resources plan maximum := source_launch_request target plan
  (source_stage_kernel _ _ _ _ (SerialSourceStage increment_checked)) "launch-test" (resource_receipt_for maximum).
Example one_thread_receipt_fits_serial_plan : launch_resources serial_source_launch_plan 1=true.
Proof. vm_compute;reflexivity. Qed.
Example one_thread_receipt_does_not_fit_two_threads : launch_resources two_thread_plan 1=false.
Proof. vm_compute;reflexivity. Qed.
Example two_thread_resource_capacity_is_checked_against_actual_shape : launch_resources two_thread_plan 2=true.
Proof. vm_compute;reflexivity. Qed.
Example launch_resources_do_not_admit_an_incomplete_participant_pool :
  match prepare_source_invocation target (source false) selector
    (source_launch_input two_thread_plan (serial_input (values 2) (entries 16))) with Returned _=>true | _=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Theorem engine_composes_admitted_launch_changes : forall target original selector schema initial
  (current:source_stage_candidate target original selector schema initial)
  (step:source_step target (stage_source _ _ _ _ _ current) selector schema (stage_checked _ _ _ _ _ current)),
  source_stage_launch _ _ _ _ (stage_checked _ _ _ _ _ (compose_source_step _ _ _ _ _ current step))=
    source_stage_launch _ _ _ _ (step_checked _ _ _ _ _ step).
Proof. intros;reflexivity. Qed.
