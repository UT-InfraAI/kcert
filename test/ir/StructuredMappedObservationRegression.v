(** Data binding/refusal regressions. Actual admitted source/map/replay coverage
    is exercised by the isolated extracted public fixture as well. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref NormalizedInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract FloatingObservation.
From Kcert.Analyses Require Import base.ArithmeticObservation execution.StructuredObservationSlots execution.StructuredFoldObservation.
From Kcert.Core Require Import StructuredMappedObservation.
From Kcert.Forms.loop_output_fold Require Import Decoded.
From Kcert.Test Require Import StructuredArithmeticObservationRegression.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition mapped_observation_header := {|envelope_operation:="builtin.module";envelope_region_count:=1;
  envelope_block_count:=1;envelope_block_arguments:=[];envelope_operands:=[];envelope_results:=[];envelope_extra_fields:=[]|}.
Definition mapped_identity_module symbol := {|module_header:=mapped_observation_header;module_symbol:=symbol;
  module_attributes:=[];module_items:=[]|}.
Definition mapped_identity_target := {|selection_fragment:="gpu-core-scalar-fp/v1";selection_profile:="a100/v0";
  selection_architecture:="sm_80";selection_device:="private";selection_backend:="mlir";
  selection_abi:="kernel";selection_recipe:="pinned"|}.
Definition mapped_identity_schema := {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Definition mapped_identity source candidate site grid block outputs views body :=
  {|structured_identity_target:=mapped_identity_target;structured_identity_selector:={|selector_module:="m";selector_function:="f"|};
    structured_identity_contract:=mapped_identity_schema;structured_identity_source:=source;structured_identity_candidate:=candidate;
    structured_identity_parameters:=observation_parameters;structured_identity_serial_body:=structured_body;
    structured_identity_candidate_body:=body;structured_identity_site:=site;structured_identity_grid:=grid;structured_identity_block:=block;
    structured_identity_format:=Binary16;structured_identity_count:=2;structured_identity_pitch:=1;
    structured_identity_outputs:=outputs;structured_identity_views:=views|}.
Definition mapped_expected_body := output_fold_decoded_mapping 64 structured_description.
Definition mapped_expected_identity := mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate"))
  7 2 2 [1%nat] [1%nat] mapped_expected_body.
Example mapping_identity_exact_data_accepts : structured_mapping_identity_equalb mapped_expected_identity mapped_expected_identity=true.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_stale_source_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module (Some "changed")) (mapped_identity_module (Some "candidate")) 7 2 2 [1%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_stale_candidate_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "changed")) 7 2 2 [1%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_stale_path_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 6 2 2 [1%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_stale_grid_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 7 3 2 [1%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_stale_block_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 7 2 3 [1%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_output_order_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 7 2 2 [1%nat;0%nat] [1%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_store_target_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 7 2 2 [1%nat] [0%nat] mapped_expected_body)
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example mapping_identity_changed_actual_body_refused : structured_mapping_identity_equalb
  (mapped_identity (mapped_identity_module None) (mapped_identity_module (Some "candidate")) 7 2 2 [1%nat] [1%nat] (RegionEnd ReturnExit []))
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Definition mapped_runtime_view allocation offset extent stride := {|view_allocation:=allocation;view_element:=Store16;
  view_space:=GlobalSpace;view_offset:=offset;view_extents:=[extent];view_strides:=[stride]|}.
Definition mapped_slot_values count := [FloatingMemrefBinding Binary16 (mapped_runtime_view 10 0 2 1);
  FloatingMemrefBinding Binary16 (mapped_runtime_view 20 0 2 1);ScalarBinding (Bits Index count)].
Definition mapped_slot_plan := {|arithmetic_format:=Binary16;arithmetic_count_argument:=2;
  arithmetic_elements_per_count:=1;arithmetic_output_arguments:=[1%nat]|}.
Definition mapped_slots_expected := [{|output_format:=Binary16;output_allocation:=20;output_offset:=0|};
  {|output_format:=Binary16;output_allocation:=20;output_offset:=2|}].
Example complete_actual_output_slots : structured_observation_slots Index64 mapped_slot_plan (mapped_slot_values 2)=Some mapped_slots_expected.
Proof. vm_compute;reflexivity. Qed.
Example one_active_output_slot : structured_observation_slots Index64 mapped_slot_plan (mapped_slot_values 1)=
  Some [{|output_format:=Binary16;output_allocation:=20;output_offset:=0|}].
Proof. vm_compute;reflexivity. Qed.
Example zero_trip_has_no_tolerated_output_bytes : structured_observation_slots Index64 mapped_slot_plan (mapped_slot_values 0)=Some [].
Proof. vm_compute;reflexivity. Qed.
Example out_of_capacity_slots_refused : structured_observation_slots Index64 mapped_slot_plan (mapped_slot_values 3)=None.
Proof. vm_compute;reflexivity. Qed.
Example signed_negative_count_refused : structured_observation_slots Index64 mapped_slot_plan (mapped_slot_values 18446744073709551615)=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_count_type_refused : structured_observation_slots Index64 mapped_slot_plan
  [FloatingMemrefBinding Binary16 (mapped_runtime_view 10 0 2 1);FloatingMemrefBinding Binary16 (mapped_runtime_view 20 0 2 1);
    ScalarBinding (Bits (Integer W32) 2)]=None.
Proof. vm_compute;reflexivity. Qed.
Example wrong_runtime_format_refused : structured_output_binding Binary16 2 0
  [FloatingMemrefBinding Binary32 (mapped_runtime_view 20 0 2 1)]=None.
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_runtime_offset_refused : structured_output_binding Binary16 2 0
  [FloatingMemrefBinding Binary16 (mapped_runtime_view 20 1 2 1)]=None.
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_runtime_stride_refused : structured_output_binding Binary16 2 0
  [FloatingMemrefBinding Binary16 (mapped_runtime_view 20 0 2 2)]=None.
Proof. vm_compute;reflexivity. Qed.
Example output_parameter_order_is_retained : option_map (map structured_layout_position)
  (structured_output_layouts Binary16 2 [1%nat;0%nat] (mapped_slot_values 2))=Some [1%nat;0%nat].
Proof. vm_compute;reflexivity. Qed.
Example output_allocation_identity_is_actual : structured_observation_slots Index64 mapped_slot_plan
  [FloatingMemrefBinding Binary16 (mapped_runtime_view 10 0 2 1);FloatingMemrefBinding Binary16 (mapped_runtime_view 42 0 2 1);
    ScalarBinding (Bits Index 2)]=Some [{|output_format:=Binary16;output_allocation:=42;output_offset:=0|};
    {|output_format:=Binary16;output_allocation:=42;output_offset:=2|}].
Proof. vm_compute;reflexivity. Qed.
Example receipt_transport_does_not_make_finite_outputs_approximate : forall x y,
  Kcert.Spec.ir.FloatingResult.floating_result_equiv Binary16 x y ->
  ~Kcert.Spec.ir.FloatingResult.floating_is_nan Binary16 x -> x=y.
Proof. intros;eapply Kcert.Spec.ir.FloatingResult.floating_result_equiv_non_nan_exact;eassumption. Qed.
From Kcert.Spec.machine Require Import CompactParticipants.
From Kcert.Framework Require Import SourceLaunch.
From Kcert.Core Require Import StructuredMappedObservationApi.
From Kcert.Analyses Require Import mapping.RectangularLaunchGroups.
Example complete_mapping_plan_accepts : structured_mapping_planb
  {|source_plan_shape:=rectangular_launch 2 2;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}
  mapped_expected_identity=true.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_participant_plan_refused : structured_mapping_planb
  {|source_plan_shape:=rectangular_launch 2 2;source_plan_participants:=ExplicitParticipants [];source_plan_dynamic:=0|}
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example stale_actual_launch_shape_refused : structured_mapping_planb
  {|source_plan_shape:=rectangular_launch 1 2;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=0|}
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_dynamic_scratch_refused : structured_mapping_planb
  {|source_plan_shape:=rectangular_launch 2 2;source_plan_participants:=CompleteLaunchParticipants;source_plan_dynamic:=16|}
  mapped_expected_identity=false.
Proof. vm_compute;reflexivity. Qed.
