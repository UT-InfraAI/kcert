(** Actual AWQ source/candidate operand transport with distinct values,
    uninitialized or preinitialized output storage, and exceptional operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String NArith.NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.profiles.a100_v0 Require Import Launch MemoryLayout.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames halfdot.GuardedHalfDotSyntax halfdot.FP32LocalSyntax halfdot.FP32LocalTrace.
From Kcert.Domains.halfdot Require Import FP32LocalExecution.
From Kcert.Analyses Require Import halfdot.ActualHalfProductPartition prefix.PrefixExecution admission.PairedPurePrefixAdmission admission.AdmissionCertificate.
From Kcert.Test.ir Require Import ParallelHalfDotRewriteRegression.
From Kcert.Test.ir Require Import ParallelOutputProvenanceRegression.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement.
From Kcert.Analyses Require Import halfdot.OriginalOperandLookup.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalStep.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Domains.halfdot Require Import OriginalOperandForCoupling.
From Kcert.Analyses Require Import halfdot.OriginalOperandReconstruction.
Import ListNotations.
Open Scope Z_scope.
Definition operand_original_body:=match decode_normalized_module Index64 awq_input_module with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_body(decoded_function_region function)
 |_=>RegionEnd ReturnExit[]end.
Definition operand_parameters:=match decode_normalized_module Index64 awq_input_module with
 |Some {|decoded_module_items:=[DecodedGpuItem {|decoded_gpu_functions:=[function]|}]|}=>decoded_function_parameters function
 |_=>[]end.
Fixpoint operand_find_source_dot region:=match region with
 |RegionEnd _ _=>None
 |RegionDo instruction following=>match instruction with
 |ForInstruction _ _ _ induction _ _ _ _ body=>if Nat.eqb induction 32 then Some body else
 match operand_find_source_dot body with Some found=>Some found|None=>operand_find_source_dot following end
 |_=>operand_find_source_dot following end end.
Definition operand_form:=match operand_find_source_dot operand_original_body with
 |Some body=>describe_half_dot_body 33 body|None=>None end.
Definition operand_initial_facts:admission_facts:=
 [(0%nat,AdmissionView Store32 512 true false);(1%nat,AdmissionView Store32 4 true false);
 (2%nat,AdmissionFloatingView Binary16 32 true false);(3%nat,AdmissionFloatingView Binary16 256 true false);
 (4%nat,AdmissionFloatingView Binary16 16 false true);(5%nat,AdmissionIndex 0 257);(6%nat,AdmissionIndex 0 2)].
Definition operand_parent_chain:=certify_parallel_parent_chain default_admission_rules Index64 operand_initial_facts
 output_actual_root 20 output_actual_setup 23 output_actual_dot_prefix 1 16.
Definition operand_parent_facts:=match operand_parent_chain with
 |Some checked=>parallel_chain_next_facts _ _ _ _ _ _ _ _ _ checked|None=>[]end.
Definition operand_guard_ids:guarded_half_dot_ids:=
 {|guarded_dot_valid_carry:=66;guarded_dot_negative_constant:=67;guarded_dot_positive_constant:=68;
 guarded_dot_lower_ok:=69;guarded_dot_upper_ok:=70;guarded_dot_pair_ok:=71;guarded_dot_next_ok:=72|}.
Definition operand_buffer position alignment length:buffer_requirement:=
 {|buffer_argument:=position;buffer_alignment:=alignment;buffer_readable:=true;buffer_writable:=false;
 buffer_initialized:=[{|initialized_start:=ContractViewOffset position;initialized_length:=ContractConstant length|}]|}.
Definition operand_schema:input_contract_schema:=
 {|contract_scalars:=[{|scalar_argument:=5;scalar_lower:=0;scalar_upper:=256|};{|scalar_argument:=6;scalar_lower:=0;scalar_upper:=1|}];
 contract_buffers:=[operand_buffer 0 4 2048;operand_buffer 1 4 16;operand_buffer 2 2 64;operand_buffer 3 2 512;
 {|buffer_argument:=4;buffer_alignment:=2;buffer_readable:=false;buffer_writable:=true;buffer_initialized:=[]|}];contract_separations:=[(0%nat,4%nat);(1%nat,4%nat);(2%nat,4%nat);(3%nat,4%nat)]|}.
Definition operand_factory_acceptsb form:=match
 certify_original_operand_local_transport default_admission_rules Index64 operand_parent_facts 32 256 form operand_guard_ids operand_parameters operand_schema 4 with
 |Some _=>true|None=>false end.
Example actual_source_parent_chain_checks:match operand_parent_chain with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example actual_source_operand_factory_checks:match operand_form with Some form=>operand_factory_acceptsb form|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_original_input_separation_refuses_transport:
 match operand_form with Some form=>match certify_original_operand_local_transport default_admission_rules Index64 operand_parent_facts 32 256 form operand_guard_ids operand_parameters
 {|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}4 with Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example source_iterator_bound_beyond_input_extent_is_refused:
 match operand_form with Some form=>match certify_original_operand_local_transport default_admission_rules Index64 operand_parent_facts 32 257 form operand_guard_ids operand_parameters operand_schema 4 with Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition operand_collision_ids:=
 {|guarded_dot_valid_carry:=3;guarded_dot_negative_constant:=67;guarded_dot_positive_constant:=68;
 guarded_dot_lower_ok:=69;guarded_dot_upper_ok:=70;guarded_dot_pair_ok:=71;guarded_dot_next_ok:=72|}.
Example source_input_as_new_guard_carry_is_refused:
 match operand_form with Some form=>match certify_original_operand_local_transport default_admission_rules Index64 operand_parent_facts 32 256 form operand_collision_ids operand_parameters operand_schema 4 with Some _=>true|None=>false end|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition operand_view id width extent:memref_descriptor:=
 {|view_allocation:=id;view_element:=width;view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition operand_input id base size cells:allocation_entry:=
 {|entry_identity:=id;entry_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=base;allocation_size:=size;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=cells|};entry_virtual_base:=base|}.
Definition operand_half_cells(raw:Z->Z)offset:=let bits:=raw(offset/2)in Some(if Z.eqb(offset mod 2)0 then bits mod 256 else bits/256).
Definition operand_x_raw index:=15360+64*index.
Definition operand_entries(x:Z->Z)(output_initialized:bool):=
 [operand_input 0 4096 2048(fun _=>Some 17);operand_input 1 8192 16(fun _=>Some 0);
 operand_input 2 12288 64(operand_half_cells(fun _=>15360));operand_input 3 16384 512(operand_half_cells x);
 {|entry_identity:=4;entry_allocation:={|allocation_domain:=GlobalDomain;allocation_base:=20480;allocation_size:=32;
 allocation_live:=true;allocation_readable:=false;allocation_writable:=true;
 allocation_cells:=if output_initialized then(fun _=>Some 99)else(fun _=>None)|};entry_virtual_base:=20480|}].
Definition operand_memory x output_initialized:=listed_memory(operand_entries x output_initialized).
Definition operand_initial(count:Z):runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding(operand_view 0 Store32 512))|1%nat=>Some(MemrefBinding(operand_view 1 Store32 4))
 |2%nat=>Some(FloatingMemrefBinding Binary16(operand_view 2 Store16 32))|3%nat=>Some(FloatingMemrefBinding Binary16(operand_view 3 Store16 256))
 |4%nat=>Some(FloatingMemrefBinding Binary16(operand_view 4 Store16 16))|5%nat=>Some(ScalarBinding(Bits Index count))
 |6%nat=>Some(ScalarBinding(Bits Index 1))|_=>None end.
Definition operand_physical:launch_context:=
 {|context_launch:={|launch_grid:={|dim_x:=16;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=32;dim_y:=1;dim_z:=1|}|};
 context_block_coordinates:={|dim_x:=9;dim_y:=0;dim_z:=0|};context_thread_coordinates:={|dim_x:=7;dim_y:=0;dim_z:=0|}|}.
Definition operand_context:=PhysicalContext a100_launch_limits operand_physical.
Definition operand_parent count:=match eval_instruction_prefix 25 Index64 a100_byte_memory_config operand_context output_actual_parent_prefix(operand_initial count)(operand_memory operand_x_raw false)with
 |Returned(_,(env,_))=>env|_=>operand_initial count end.
Definition operand_candidate_parent count:=match eval_instruction_prefix 32 Index64 a100_byte_memory_config operand_context
 (output_take_prefix 32 output_actual_body)(operand_initial count)(operand_memory operand_x_raw false)with
 |Returned(_,(env,_))=>env|_=>operand_initial count end.
Definition operand_source_samples count x initialized:=match operand_form with
 |Some form=>collect_original_half_dot_operand_prefixes count form 64 Index64 a100_byte_memory_config operand_context(operand_parent(Z.of_nat count))32 33 0(operand_memory x initialized)
 |None=>Unsupported "missing actual source form"%string end.
Definition operand_local_result count x initialized:=match operand_form with
 |Some form=>run_runtime_for 16 Index64 local_fp32_types(local_fp32_loop_body 64 Index64 a100_byte_memory_config operand_context(operand_candidate_parent(Z.of_nat count))32 form operand_guard_ids)
 7(Z.of_nat count)32[local_fp32_zero;guarded_dot_flag_binding true](operand_memory x initialized)
 |None=>Unsupported "missing actual source form"%string end.
Example actual_source_lookup_uses_distinct_original_operand_bits:
 match operand_source_samples 16 operand_x_raw false with
 |Returned samples=>original_operand_lookup samples 7=(FloatingBinding(FloatBits Binary16 15360),FloatingBinding(FloatBits Binary16 15808))/\
 original_operand_lookup samples 6=(FloatingBinding(FloatBits Binary16 15360),FloatingBinding(FloatBits Binary16 15744))
 |_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example zero_terms_collect_no_operands:
 operand_source_samples 0 operand_x_raw false=Returned[].
Proof. vm_compute;reflexivity. Qed.
Example zero_terms_keep_actual_local_seed_and_true_flag:
 match operand_local_result 0 operand_x_raw false with Returned(values,_)=>values=[local_fp32_zero;guarded_dot_flag_binding true]|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_lane_executes_its_distinct_source_operand:
 match operand_local_result 16 operand_x_raw false with Returned(values,_)=>values=[FloatingBinding(FloatBits Binary32 1069023232);guarded_dot_flag_binding true]|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example preinitialized_output_keeps_original_operand_lookup:
 match operand_source_samples 16 operand_x_raw true,operand_source_samples 16 operand_x_raw false with Returned first,Returned second=>first=second|_,_=>False end.
Proof. vm_compute;reflexivity. Qed.
Definition operand_nan_x index:=if Z.eqb index 7 then 32256 else operand_x_raw index.
Definition operand_inf_x index:=if Z.eqb index 7 then 31744 else operand_x_raw index.
Example actual_source_nan_operand_is_observed:
 match operand_source_samples 16 operand_nan_x false with Returned samples=>snd(original_operand_lookup samples 7)=FloatingBinding(FloatBits Binary16 32256)/\source_half_dot_finiteb samples=false|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example actual_nan_local_guard_is_false:
 match operand_local_result 16 operand_nan_x false with Returned([_;flag],_)=>flag=guarded_dot_flag_binding false|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_infinity_local_guard_is_false:
 match operand_local_result 16 operand_inf_x false with Returned([_;flag],_)=>flag=guarded_dot_flag_binding false|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Definition operand_large_x index:=if Z.eqb index 7 then 22536 else operand_x_raw index.
Example finite_cap_failure_has_finite_original_source:
 match operand_source_samples 16 operand_large_x false,operand_local_result 16 operand_large_x false with
 |Returned samples,Returned([_;flag],_)=>source_half_dot_finiteb samples=true/\flag=guarded_dot_flag_binding false|_,_=>False end.
Proof. vm_compute;split;reflexivity. Qed.

Definition operand_values count:=
 [MemrefBinding(operand_view 0 Store32 512);MemrefBinding(operand_view 1 Store32 4);
 FloatingMemrefBinding Binary16(operand_view 2 Store16 32);FloatingMemrefBinding Binary16(operand_view 3 Store16 256);
 FloatingMemrefBinding Binary16(operand_view 4 Store16 16);ScalarBinding(Bits Index count);ScalarBinding(Bits Index 1)].
Example actual_original_caller_contract_accepts_distinct_inputs_and_uninitialized_output:
 check_input_contract Index64 a100_byte_memory_config(map snd operand_parameters)operand_schema(operand_values 16)(operand_entries operand_x_raw false)=true.
Proof. vm_compute;reflexivity. Qed.
Example original_caller_contract_also_accepts_preinitialized_writable_output:
 check_input_contract Index64 a100_byte_memory_config(map snd operand_parameters)operand_schema(operand_values 16)(operand_entries operand_x_raw true)=true.
Proof. vm_compute;reflexivity. Qed.
Example original_caller_contract_keeps_nan_input_bits:
 check_input_contract Index64 a100_byte_memory_config(map snd operand_parameters)operand_schema(operand_values 16)(operand_entries operand_nan_x false)=true.
Proof. vm_compute;reflexivity. Qed.
Example original_caller_contract_keeps_infinity_input_bits:
 check_input_contract Index64 a100_byte_memory_config(map snd operand_parameters)operand_schema(operand_values 16)(operand_entries operand_inf_x false)=true.
Proof. vm_compute;reflexivity. Qed.
Example maximum_original_count_collects_all_samples:
 match operand_source_samples 256 operand_x_raw false with Returned samples=>List.length samples=256%nat|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example immutable_lookup_reconstructs_the_actual_ordered_source:
 match operand_source_samples 16 operand_x_raw false with Returned samples=>
 immutable_source_operand_samples(original_operand_lookup samples)(seq 0 16)=samples|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example actual_generated_local_body_uses_the_same_original_form:
 match operand_form,output_drop_prefix 32 output_actual_body with
 |Some form,RegionDo(ForInstruction 62 5 63 32[33%nat;66%nat][19%nat;64%nat][73%nat;74%nat]types body)_=>
 types=local_fp32_types/\body=local_fp32_form_region form operand_guard_ids
 |_,_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
