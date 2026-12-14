(** Executable source operand tracing and prefix-only context production. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeStructured FloatingOps FloatingCompute ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace prefix.PrefixExecution.
Import ListNotations.
Open Scope Z_scope.
Definition context_tail:half_dot_tail := {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;
 half_dot_left_extended:=5;half_dot_right_extended:=6;half_dot_product:=7;half_dot_next:=8;
 half_dot_multiply_operands:=[6%nat;5%nat];half_dot_add_operands:=[7%nat;0%nat]|}.
Definition context_form := {|half_dot_prefix:=[LoadInstruction 3 20 [12%nat];
 FloatingInstruction 4 (FloatConstant Binary16 15360) []];half_dot_suffix:=context_tail|}.
Definition context_body := half_dot_form_region context_form.
Definition context_cfg:byte_memory_config := {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;
 config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition context_thread := LogicalContext {|context_block:=0;context_thread:=0|}.
Definition context_view:memref_descriptor := {|view_allocation:=1;view_element:=Store16;view_space:=GlobalSpace;
 view_offset:=0;view_extents:=[3];view_strides:=[1]|}.
Definition context_parent:runtime_environment := fun id=>if Nat.eqb id 20 then Some(FloatingMemrefBinding Binary16 context_view) else None.
Definition context_cells (bytes:list Z) address := if 0<=?address then nth_error bytes (Z.to_nat address) else None.
Definition context_allocation (bytes:list Z):byte_allocation := {|allocation_domain:=GlobalDomain;allocation_base:=4096;
 allocation_size:=6;allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=context_cells bytes|}.
Definition context_memory (bytes:list Z):byte_memory := fun id=>if Nat.eqb id 1 then Some(context_allocation bytes) else None.
Definition finite_input := context_memory [0;60;0;192;1;0].
Definition exceptional_input := context_memory [0;124;0;192;1;0].
Definition nan_input := context_memory [1;124;0;192;1;0].
Definition context_samples := [(0,(FloatingBinding(FloatBits Binary16 15360),FloatingBinding(FloatBits Binary16 15360)));
 (1,(FloatingBinding(FloatBits Binary16 49152),FloatingBinding(FloatBits Binary16 15360)));
 (2,(FloatingBinding(FloatBits Binary16 1),FloatingBinding(FloatBits Binary16 15360)))].
Example source_context_description:describe_half_dot_body 0 context_body=Some context_form.
Proof. vm_compute;reflexivity. Qed.
Example source_context_loads_original_order:
 collect_original_half_dot_operand_prefixes 3 context_form 8 Index64 context_cfg context_thread context_parent 12 0 0 finite_input=
 Returned context_samples.
Proof. vm_compute;reflexivity. Qed.
Example source_context_count_norm_from_actual_loads:
 produce_original_half_dot_operand_context context_form 8 Index64 context_cfg context_thread context_parent 12 0 0 3 finite_input=
 Returned(3%nat,Some 844424946909184,true).
Proof. vm_compute;reflexivity. Qed.
Example source_context_real_fold_result:
 run_runtime_for 3 Index64 [FloatingType Binary32]
 (half_dot_source_loop_body 8 Index64 context_cfg context_thread context_parent 12 0 context_body)
 0 3 1 [source_half_dot_zero] finite_input=Returned([FloatingBinding(FloatBits Binary32 3212836863)],finite_input).
Proof. vm_compute;reflexivity. Qed.
Example source_context_actual_fold_and_prefix_match:
 exists samples result,half_dot_fold_trace Index64 context_tail source_half_dot_zero samples result /\
 map fst samples=[0;1;2] /\ source_half_dot_count samples=3%nat /\
 produce_original_half_dot_operand_context context_form 8 Index64 context_cfg context_thread context_parent 12 0 0 3 finite_input=
 Returned(3%nat,source_half_dot_norm samples,source_half_dot_finiteb samples).
Proof.
 destruct(original_half_dot_operand_context_from_execution context_body 0 context_form 3 8 Index64 context_cfg context_thread
 context_parent 12 0 3 source_half_dot_zero finite_input _ _ source_context_description ltac:(discriminate) ltac:(discriminate)
 source_context_real_fold_result) as [samples [result [_ [_ [Trace [Indices [Count Produced]]]]]]].
 exists samples,result;split;[exact Trace|]. split;[exact Indices|]. split;[exact Count|exact Produced].
Qed.
Example source_context_empty_is_finite_zero:
 produce_original_half_dot_operand_context context_form 0 Index64 context_cfg context_thread context_parent 12 0 3 3 finite_input=
 Returned(0%nat,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Example source_context_reversed_is_finite_zero:
 produce_original_half_dot_operand_context context_form 0 Index64 context_cfg context_thread context_parent 12 0 3 0 finite_input=
 Returned(0%nat,Some 0,true).
Proof. vm_compute;reflexivity. Qed.
Example source_context_infinite_operand_rejects_finite_guard:
 produce_original_half_dot_operand_context context_form 8 Index64 context_cfg context_thread context_parent 12 0 0 3 exceptional_input=
 Returned(3%nat,None,false).
Proof. vm_compute;reflexivity. Qed.
Example source_context_nan_operand_rejects_finite_guard:
 produce_original_half_dot_operand_context context_form 8 Index64 context_cfg context_thread context_parent 12 0 0 3 nan_input=
 Returned(3%nat,None,false).
Proof. vm_compute;reflexivity. Qed.
Example source_context_prefix_fuel_exhaustion:
 produce_original_half_dot_operand_context context_form 0 Index64 context_cfg context_thread context_parent 12 0 0 3 finite_input=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example source_context_norm_counts_absolute_terms:
 source_half_dot_norm context_samples=Some 844424946909184 /\
 source_half_dot_terms context_samples=Some [281474976710656;-562949953421312;16777216].
Proof. vm_compute;split;reflexivity. Qed.
Example source_context_infinity_original_domain_is_complete:
 run_runtime_for 3 Index64 [FloatingType Binary32]
 (half_dot_source_loop_body 8 Index64 context_cfg context_thread context_parent 12 0 context_body)
 0 3 1 [source_half_dot_zero] exceptional_input=Returned([FloatingBinding(FloatBits Binary32 2139095040)],exceptional_input).
Proof. vm_compute;reflexivity. Qed.
Example source_context_nan_original_domain_is_complete:
 run_runtime_for 3 Index64 [FloatingType Binary32]
 (half_dot_source_loop_body 8 Index64 context_cfg context_thread context_parent 12 0 context_body)
 0 3 1 [source_half_dot_zero] nan_input=Returned([FloatingBinding(FloatBits Binary32 2143289344)],nan_input).
Proof. vm_compute;reflexivity. Qed.
Example source_context_literal_seed_provenance:forall env memory remaining local final,
 eval_instruction_prefix 3 Index64 context_cfg context_thread
 [FloatingInstruction 25 (FloatConstant Binary32 0) []] env memory=Returned(remaining,(local,final))->
 local 25%nat=Some source_half_dot_zero.
Proof. intros;eapply source_half_dot_zero_prefix_provenance with(prefix:=[FloatingInstruction 25 (FloatConstant Binary32 0) []]);[left;reflexivity|eassumption]. Qed.
