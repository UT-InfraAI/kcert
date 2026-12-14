(** Shared contextual branch admission and readonly output ownership. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext ThreadStep Memref.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission contextual.ContextualValueAdmissionTree contextual.ContextualValueControlAdmission readonly.ReadonlyRegion mapping.OutputFoldAccess execution.FoldControlOwnership execution.ScopedFoldFrame admission.ConditionalAdmission.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition if_xyz := {|dim_x:=1;dim_y:=1;dim_z:=1|}.
Definition if_launch := {|launch_grid:=if_xyz;launch_block:=if_xyz|}.
Definition if_facts : admission_facts := [(0%nat,AdmissionIndex 0 1);(1%nat,AdmissionIndex 1 2);
  (2%nat,AdmissionIndex 1 2);(3%nat,AdmissionScalar (Integer W1));(4%nat,AdmissionFloating Binary16)].
Definition if_fallback := RegionDo (ForInstruction 0 1 2 9 [10%nat] [6%nat] [11%nat] [FloatingType Binary16]
  (RegionEnd YieldExit [10%nat])) (RegionEnd YieldExit [11%nat]).
Definition if_selected := IfInstruction 3 [8%nat] [FloatingType Binary16] (RegionEnd YieldExit [6%nat]) if_fallback.
Definition if_wrapper := ForInstruction 0 1 2 5 [6%nat] [4%nat] [7%nat] [FloatingType Binary16]
  (RegionDo if_selected (RegionEnd YieldExit [8%nat])).
Definition if_program := RegionDo if_wrapper (RegionEnd ReturnExit []).
Definition if_admitted region := match certify_contextual_mapped_value_tree Index64 if_launch ReturnExit if_facts [] region with
  | Some _=>true | None=>false end.
Example contextual_branch_and_nested_fallback_admitted : if_admitted if_program=true.
Proof. vm_compute;reflexivity. Qed.
Example output_wrapper_is_readonly : readonly_instructionb if_wrapper=true.
Proof. vm_compute;reflexivity. Qed.
Example output_wrapper_ownership_supported : output_iteration_instructionb if_wrapper=true.
Proof. vm_compute;reflexivity. Qed.
Example output_wrapper_has_no_writes : output_fold_instruction_writes [] [] if_wrapper=Some [].
Proof. vm_compute;reflexivity. Qed.
Example standalone_output_if_refused : output_iteration_instructionb if_selected=false.
Proof. vm_compute;reflexivity. Qed.
Example standalone_if_write_query_refused : output_fold_instruction_writes [] [] if_selected=None.
Proof. vm_compute;reflexivity. Qed.
Example contextual_branch_condition_wrong_type_refused :
  if_admitted (RegionDo (IfInstruction 4 [8%nat] [FloatingType Binary16]
    (RegionEnd YieldExit [4%nat]) (RegionEnd YieldExit [4%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example contextual_branch_existing_result_refused :
  if_admitted (RegionDo (IfInstruction 3 [4%nat] [FloatingType Binary16]
    (RegionEnd YieldExit [4%nat]) (RegionEnd YieldExit [4%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example contextual_branch_write_refused :
  if_admitted (RegionDo (IfInstruction 3 [8%nat] [FloatingType Binary16]
    (RegionDo (StoreInstruction 20 4 [0%nat]) (RegionEnd YieldExit [4%nat]))
    (RegionEnd YieldExit [4%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example contextual_branch_unsupported_control_refused :
  if_admitted (RegionDo (IfInstruction 3 [8%nat] [FloatingType Binary16]
    (RegionDo (UnsupportedInstruction "unknown") (RegionEnd YieldExit [4%nat]))
    (RegionEnd YieldExit [4%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Example contextual_branch_bad_yield_refused :
  if_admitted (RegionDo (IfInstruction 3 [8%nat] [FloatingType Binary16]
    (RegionEnd YieldExit [3%nat]) (RegionEnd YieldExit [4%nat])) (RegionEnd ReturnExit []))=false.
Proof. vm_compute;reflexivity. Qed.
Definition if_cfg : byte_memory_config := {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
  config_alignment:=fun width=>Z.of_nat (storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition if_context := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition if_memory : byte_memory := fun _=>None.
Definition if_env bit : runtime_environment := fun id=>match id with
  | 0%nat=>Some (ScalarBinding (Bits Index 0)) | 1%nat | 2%nat=>Some (ScalarBinding (Bits Index 1))
  | 3%nat=>Some (ScalarBinding (Bits (Integer W1) bit))
  | 4%nat=>Some (FloatingBinding (FloatBits Binary16 32768)) | _=>None end.
Definition if_run bit := bind_execution (eval_instruction_in_context Index64 if_cfg if_context 8
  (eval_region_in_context 8 Index64 if_cfg if_context) if_wrapper (if_env bit) if_memory)
  (fun '(env,_)=>Returned (env 7%nat)).
Example true_branch_returns_signed_zero : if_run 1=Returned (Some (FloatingBinding (FloatBits Binary16 32768))).
Proof. vm_compute;reflexivity. Qed.
Example fallback_branch_returns_signed_zero : if_run 0=Returned (Some (FloatingBinding (FloatBits Binary16 32768))).
Proof. vm_compute;reflexivity. Qed.
Example poison_branch_condition_excluded :
  ~ defined_runtime_value Index64 (ScalarType (Integer W1)) (ScalarBinding (Poison (Integer W1))).
Proof. cbn;tauto. Qed.
