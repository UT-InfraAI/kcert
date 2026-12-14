(** Ordered tiling accepts nested readonly captures and keeps an order-sensitive carry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.BoundedStraightRegion execution.StructuredBodyCorrespondence execution.StructuredFuelTransport.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility Decoded.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition nested_tile_memory:byte_memory:=fun _=>None.
Definition nested_tile_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun w=>Z.of_nat(storage_bytes w);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition nested_tile_context:thread_execution_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Definition nested_tile_env lane rows:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits Index lane))|1%nat=>Some(ScalarBinding(Bits Index rows))
 |2%nat=>Some(ScalarBinding(Bits Index 2))|3%nat=>Some(ScalarBinding(Bits Index 7))
 |4%nat=>Some(ScalarBinding(Bits(Integer W1)1))|10%nat=>Some(ScalarBinding(Bits Index 2))|_=>None end.
Definition nested_tile_index_operation code:scalar_operation:=
 {|scalar_instruction:=Binary code;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}.
Definition nested_tile_body:=
 RegionDo(ScalarInstruction 9(nested_tile_index_operation Mul)[6;10]%nat)
 (RegionDo(ScalarInstruction 11(nested_tile_index_operation Add)[9;5]%nat)
 (RegionDo(IfInstruction 4[8]%nat[ScalarType Index](RegionEnd YieldExit[11]%nat)(RegionEnd YieldExit[11]%nat))
 (RegionEnd YieldExit[8]%nat))).
Definition nested_tile_source:=ForInstruction 0 1 2 5[6]%nat[3]%nat[7]%nat[ScalarType Index]nested_tile_body.
Definition nested_tile_values fuel env instruction:=bind_execution
 (eval_instruction_in_context Index64 nested_tile_config nested_tile_context fuel
 (eval_region_in_context fuel Index64 nested_tile_config nested_tile_context)instruction env nested_tile_memory)
 (fun '(local,_)=>lookup_bindings local[7]%nat).
Definition nested_tile_candidate:=ordered_tile_runtime_instruction 100 4 2 nested_tile_source.
Definition nested_tile_case lane rows:=match nested_tile_candidate with
 |Some candidate=>nested_tile_values 256(nested_tile_env lane rows)candidate
 |None=>Unsupported "missing candidate" end.
Definition nested_tile_facts:admission_facts:=
 [(0%nat,AdmissionIndex 0 2);(1%nat,AdmissionIndex 0 20);(2%nat,AdmissionIndex 2 3);
 (3%nat,AdmissionIndex 7 8);(4%nat,AdmissionIntegerConstant W1 1);(10%nat,AdmissionIndex 2 3)].
Example a_nested_capture_has_bounded_structured_body:
 bounded_straight_value_regionb 100 nested_tile_body=false/\bounded_structured_regionb 100 nested_tile_body=true.
Proof. vm_compute;split;reflexivity. Qed.
Example source_premises_accept_a_nested_capture:
 ordered_tile_source_cap Index64 nested_tile_facts 100 4 2 nested_tile_source=Some 20.
Proof. vm_compute;reflexivity. Qed.
Example nested_tiles_cover_empty_full_and_cleanup_cases:
 map(fun p=>nested_tile_case(fst p)(snd p))[(0,0);(0,1);(1,1);(0,7);(1,8);(0,9);(1,19)]=
 map(fun p=>nested_tile_values 256(nested_tile_env(fst p)(snd p))nested_tile_source)[(0,0);(0,1);(1,1);(0,7);(1,8);(0,9);(1,19)].
Proof. vm_compute;reflexivity. Qed.
Example an_order_sensitive_carry_has_the_expected_value:
 nested_tile_case 1 9=Returned[ScalarBinding(Bits Index 149)].
Proof. vm_compute;reflexivity. Qed.
Example completed_execution_accepts_more_budget:
 nested_tile_values 16(nested_tile_env 1 19)nested_tile_source=
 nested_tile_values 256(nested_tile_env 1 19)nested_tile_source.
Proof. vm_compute;reflexivity. Qed.
Definition nested_tile_extra_env:=fun id=>if Nat.eqb id 1000 then Some(ScalarBinding(Bits Index 99))else nested_tile_env 1 19 id.
Example fresh_outer_names_do_not_change_nested_execution:
 nested_tile_values 16(nested_tile_env 1 19)nested_tile_source=
 nested_tile_values 256 nested_tile_extra_env nested_tile_source.
Proof. vm_compute;reflexivity. Qed.
Example a_bad_identity_bound_is_still_refused:
 ordered_tile_source_cap Index64 nested_tile_facts 7 4 2 nested_tile_source=None.
Proof. vm_compute;reflexivity. Qed.
Example a_bad_stride_is_still_refused:
 ordered_tile_source_cap Index64 nested_tile_facts 100 4 1 nested_tile_source=None.
Proof. vm_compute;reflexivity. Qed.
