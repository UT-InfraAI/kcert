(** * Typed memref results, view aliases, mixed operands, and actual thread traces *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured MixedOperands StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch Barrier.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Definition cfg : byte_memory_config := {| config_byte_order:=LittleEndian; config_address_width:=fun _=>Index64;
  config_alignment:=fun w=>Z.of_nat (storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware |}.
Definition owner : access_context := {| context_block:=0;context_thread:=0 |}.
Definition allocation : byte_allocation := {| allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=16;
  allocation_live:=true;allocation_readable:=true;allocation_writable:=true;allocation_cells:=fun _=>None |}.
Definition memory : byte_memory := fun id=>if Nat.eqb id 7 then Some allocation else None.
Definition view : memref_descriptor := {| view_allocation:=7;view_element:=Store32;view_space:=GlobalSpace;
  view_offset:=0;view_extents:=[4];view_strides:=[1] |}.
Definition dynamic_type : memref_constraints := {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;
  constraint_offset:=None;constraint_extents:=[None];constraint_strides:=[None] |}.
Definition static_type (offset extent stride : Z) : memref_constraints := {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=GlobalSpace;
  constraint_offset:=Some offset;constraint_extents:=[Some extent];constraint_strides:=[Some stride] |}.
Definition env : runtime_environment := fun id=>match id with
  | 0%nat=>Some (ScalarBinding (Bits Index 0)) | 1%nat=>Some (ScalarBinding (Bits Index 2))
  | 2%nat=>Some (ScalarBinding (Bits Index 1)) | 3%nat=>Some (ScalarBinding (Bits (Integer W32) 42))
  | 4%nat=>Some (ScalarBinding (Bits (Integer W1) 1)) | 5%nat=>Some (MemrefBinding view)
  | _=>None end.
Definition subview := subview_descriptor view [1] [2] [1].
Definition return_values types body e m := bind_execution (eval_function 24 Index64 cfg owner types body e m)
  (fun '(values,_)=>Returned values).
Definition cast source ty := RegionDo (CastInstruction 10 source ty) (RegionEnd ReturnExit [10]%nat).
Definition slice offsets sizes steps ty := RegionDo (SubViewInstruction 10 5 offsets sizes steps ty) (RegionEnd ReturnExit [10]%nat).
Definition mt := MemrefType dynamic_type.
Example cast_returns_the_same_descriptor : return_values [mt] (cast 5 dynamic_type) env memory=Returned [MemrefBinding view].
Proof. vm_compute. reflexivity. Qed.
Example cast_static_assertion_is_checked : return_values [mt] (cast 5 (static_type 0 3 1)) env memory=Undefined "memref.cast static assertion".
Proof. vm_compute. reflexivity. Qed.
Example cast_cannot_change_memory_space : eval_view_cast Index64 env 5
  {| constraint_identity:=false;constraint_element:=Store32;constraint_space:=WorkgroupSpace;constraint_offset:=None;constraint_extents:=[None];constraint_strides:=[None] |}
  =Unsupported "memref.cast type or shape".
Proof. vm_compute. reflexivity. Qed.
Example cast_cannot_change_element_width : eval_view_cast Index64 env 5
  {| constraint_identity:=false;constraint_element:=Store16;constraint_space:=GlobalSpace;constraint_offset:=None;constraint_extents:=[None];constraint_strides:=[None] |}
  =Unsupported "memref.cast type or shape".
Proof. vm_compute. reflexivity. Qed.
Example cast_requires_memref_source : return_values [mt] (cast 3 dynamic_type) env memory=Unsupported "missing or nonmemref SSA binding".
Proof. vm_compute. reflexivity. Qed.
Example cast_result_must_be_fresh : eval_instruction Index64 cfg owner 0 no_nested_runner (CastInstruction 5 5 dynamic_type) env memory
  =Unsupported "SSA identifier already bound".
Proof. vm_compute. reflexivity. Qed.
Example static_subview_returns_an_alias : return_values [mt] (slice [StaticIndex 1] [StaticIndex 2] [StaticIndex 1] (static_type 1 2 1)) env memory
  =Returned [MemrefBinding subview].
Proof. vm_compute. reflexivity. Qed.
Example mixed_dynamic_operands_resolve_index_values : return_values [mt] (slice [DynamicIndex 2] [DynamicIndex 1] [StaticIndex 1] dynamic_type) env memory
  =Returned [MemrefBinding subview].
Proof. vm_compute. reflexivity. Qed.
Example subview_checks_result_static_assertions : return_values [mt] (slice [StaticIndex 1] [StaticIndex 2] [StaticIndex 1] (static_type 0 2 1)) env memory
  =Undefined "memref.cast static assertion".
Proof. vm_compute. reflexivity. Qed.
Example subview_rejects_out_of_range_elements : return_values [mt] (slice [StaticIndex 3] [StaticIndex 2] [StaticIndex 1] dynamic_type) env memory
  =Undefined "subview out of bounds".
Proof. vm_compute. reflexivity. Qed.
Example subview_rejects_rank_reduction : return_values [mt] (slice [] [] [] dynamic_type) env memory=Unsupported "subview shape or parameters".
Proof. vm_compute. reflexivity. Qed.
Example subview_rejects_zero_step : return_values [mt] (slice [StaticIndex 0] [StaticIndex 1] [StaticIndex 0] dynamic_type) env memory
  =Unsupported "subview shape or parameters".
Proof. vm_compute. reflexivity. Qed.
Example negative_static_offsets_are_rejected : resolve_index_operand Index64 env (StaticIndex (-1))=Returned (-1) /\
  return_values [mt] (slice [StaticIndex (-1)] [StaticIndex 1] [StaticIndex 1] dynamic_type) env memory=Unsupported "subview shape or parameters".
Proof. vm_compute. split;reflexivity. Qed.
Example dynamic_operands_cannot_be_integer_data : resolve_index_operand Index64 env (DynamicIndex 3)=Unsupported "missing, poison, or nonindex dynamic operand".
Proof. vm_compute. reflexivity. Qed.
Example dynamic_operands_cannot_be_memrefs : resolve_index_operand Index64 env (DynamicIndex 5)=Unsupported "missing, poison, or nonindex dynamic operand".
Proof. vm_compute. reflexivity. Qed.
Example dynamic_operands_must_be_present : resolve_index_operand Index64 env (DynamicIndex 99)=Unsupported "missing, poison, or nonindex dynamic operand".
Proof. vm_compute. reflexivity. Qed.
Example dynamic_operands_cannot_be_poison : resolve_index_operand Index64 (fun _=>Some (ScalarBinding (Poison Index))) (DynamicIndex 0)
  =Unsupported "missing, poison, or nonindex dynamic operand".
Proof. vm_compute. reflexivity. Qed.
Example dynamic_operands_must_be_canonical : resolve_index_operand Index32 (fun _=>Some (ScalarBinding (Bits Index 4294967296))) (DynamicIndex 0)
  =Unsupported "noncanonical dynamic index operand".
Proof. vm_compute. reflexivity. Qed.
Example empty_subview_keeps_one_past_metadata : return_values [mt] (slice [StaticIndex 4] [StaticIndex 0] [StaticIndex 1] dynamic_type) env memory
  =Returned [MemrefBinding (subview_descriptor view [4] [0] [1])].
Proof. vm_compute. reflexivity. Qed.
Example memref_results_cannot_match_scalar_types : return_values [ScalarType (Integer W32)] (cast 5 dynamic_type) env memory
  =Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.
Example scalar_results_cannot_match_memref_types : return_values [mt] (RegionEnd ReturnExit [3]%nat) env memory
  =Unsupported "region result types or values".
Proof. vm_compute. reflexivity. Qed.
Definition loop_body := RegionDo (IfInstruction 4 [22]%nat [mt] (RegionEnd YieldExit [20]%nat)
  (RegionDo (UnsupportedInstruction "untaken branch") (RegionEnd YieldExit []))) (RegionEnd YieldExit [22]%nat).
Definition program tail := RegionDo (SubViewInstruction 10 5 [DynamicIndex 2] [DynamicIndex 1] [StaticIndex 1] (static_type 1 2 1))
  (RegionDo (CastInstruction 11 10 dynamic_type)
    (RegionDo (ForInstruction 0 1 2 19 [20]%nat [11]%nat [21]%nat [mt] loop_body)
      (RegionDo (StoreInstruction 21 3 [0]%nat) (RegionDo (LoadInstruction 23 5 [2]%nat) tail)))).
Example nested_memref_carried_alias_connects_to_bytes : return_values [ScalarType (Integer W32)] (program (RegionEnd ReturnExit [23]%nat)) env memory
  =Returned [ScalarBinding (Bits (Integer W32) 42)].
Proof. vm_compute. reflexivity. Qed.
Example zero_iterations_keep_the_initial_memref : return_values [mt]
  (RegionDo (ForInstruction 1 1 2 19 [20]%nat [5]%nat [21]%nat [mt] (RegionDo (UnsupportedInstruction "body fault") (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [21]%nat)) env memory=Returned [MemrefBinding view].
Proof. vm_compute. reflexivity. Qed.
Example mixed_scalar_and_memref_carried_results : return_values [ScalarType (Integer W32);mt]
  (RegionDo (ForInstruction 0 1 2 19 [20;21]%nat [3;5]%nat [22;23]%nat [ScalarType (Integer W32);mt]
    (RegionEnd YieldExit [20;21]%nat)) (RegionEnd ReturnExit [22;23]%nat)) env memory
  =Returned [ScalarBinding (Bits (Integer W32) 42);MemrefBinding view].
Proof. vm_compute. reflexivity. Qed.
Example memref_region_locals_do_not_escape : return_values [mt]
  (RegionDo (IfInstruction 4 [11]%nat [mt] (RegionDo (CastInstruction 10 5 dynamic_type) (RegionEnd YieldExit [10]%nat)) (RegionEnd YieldExit [5]%nat)) (RegionEnd ReturnExit [10]%nat))
  env memory=Unsupported "missing SSA binding".
Proof. vm_compute. reflexivity. Qed.
Definition xyz (x y z : Z) : dimensions := {| dim_x:=x;dim_y:=y;dim_z:=z |}.
Definition shape : launch_shape := {| launch_grid:=xyz 1 1 1;launch_block:=xyz 1 1 1 |}.
Definition context : launch_context := {| context_launch:=shape;context_block_coordinates:=xyz 0 0 0;context_thread_coordinates:=xyz 0 0 0 |}.
Definition settings : interleaving_settings := {| settings_limits:=a100_launch_limits;settings_shape:=shape;settings_memory:=cfg |}.
Definition body := program (RegionEnd ReturnExit []).
Definition participants := [{| participant_context:=context;participant_environment:=env |}].
Definition traced schedule := bind_execution (initialize_barriers settings a100_barrier_capabilities body participants memory) (execute_trace schedule).
Definition event_summary event := match event with
  | MemoryEvent access => Some (event_mode access,event_allocation access,event_offset access,event_value access)
  | PublicationEvent _ => None end.
Example actual_thread_trace_records_the_aliased_accesses : bind_execution (traced (repeat (AdvanceThread 0) 12))
  (fun '(_,events)=>Returned (map event_summary events))=Returned
  [Some (WriteAccess,7%nat,4,Bits (Integer W32) 42);Some (ReadAccess,7%nat,4,Bits (Integer W32) 42)].
Proof. vm_compute. reflexivity. Qed.
Example view_instructions_have_no_access_events :
  bind_execution (initialize_barriers settings a100_barrier_capabilities body participants memory)
    (fun initial=>bind_execution (run_trace (repeat (AdvanceThread 0) 2) initial) (fun '(_,events)=>Returned events))=Returned [].
Proof. vm_compute. reflexivity. Qed.
Example incomplete_typed_thread_schedule_is_exhausted : traced (repeat (AdvanceThread 0) 11)=Exhausted.
Proof. vm_compute. reflexivity. Qed.
