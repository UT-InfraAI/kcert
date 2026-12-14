(** Generated loads and joins execute against actual typed byte memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR FloatingBits ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext.
From Kcert.Domains.halfdot Require Import PublishedReductionTree.
From Kcert.Analyses Require Import prefix.PrefixExecution.
Import ListNotations.
Open Scope Z_scope.
Definition published_test_config : byte_memory_config :=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>4;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition published_test_view : memref_descriptor :=
 {|view_allocation:=0;view_element:=Store32;view_space:=GlobalSpace;view_offset:=0;view_extents:=[3];view_strides:=[1]|}.
Definition published_test_cells offset := nth_error [0;0;128;63;0;0;0;64;0;0;128;64](Z.to_nat offset).
Definition published_test_memory (initialized:bool) : byte_memory := fun id=>if Nat.eqb id 0 then
 Some{|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=12;allocation_live:=true;
 allocation_readable:=true;allocation_writable:=true;allocation_cells:=if initialized then published_test_cells else fun _=>None|}else None.
Definition published_test_environment id : option runtime_binding :=
 if Nat.eqb id 4 then Some(FloatingMemrefBinding Binary32 published_test_view)else None.
Definition published_test_context := LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition execute_published_test initialized := match compile_published_tree 4 10 3 with
 |None=>None
 |Some program=>match eval_instruction_prefix 20 Index64 published_test_config published_test_context
   (published_tree_instructions program)published_test_environment(published_test_memory initialized)with
 |Returned(_,(after,_))=>after(published_tree_result program)
 |_=>None end end.
Example actual_typed_loads_join_one_two_and_four :
 execute_published_test true=Some(FloatingBinding(FloatBits Binary32 1088421888)).
Proof. vm_compute;reflexivity. Qed.
Example uninitialized_partial_cannot_complete :execute_published_test false=None.
Proof. vm_compute;reflexivity. Qed.
Example empty_publication_has_no_tree:compile_published_tree 4 10 0=None.
Proof. reflexivity. Qed.
Example four_partial_program_has_eight_load_setup_instructions_and_three_joins:
 match compile_published_tree 4 10 4 with
 |None=>False|Some program=>List.length(published_tree_instructions program)=11%nat end.
Proof. vm_compute;reflexivity. Qed.

(** The finite syntax checker reconstructs the complete fast branch and fallback. *)
From Kcert.Analyses Require Import halfdot.HalfDotForm.
From Kcert.Domains.halfdot Require Import TreeOutputSyntax CanonicalOutputSyntax LeaderDecodedSyntax.
From Kcert.Spec.ir Require Import FloatingOps FloatingCompute.
Definition tree_source_tail : half_dot_tail :=
 {|half_dot_carry:=0;half_dot_left:=3;half_dot_right:=4;half_dot_left_extended:=5;half_dot_right_extended:=6;
 half_dot_product:=7;half_dot_next:=8;half_dot_multiply_operands:=[5%nat;6%nat];half_dot_add_operands:=[0%nat;7%nat]|}.
Definition tree_source_body:=half_dot_form_region {|half_dot_prefix:=[FloatingInstruction 3(FloatConstant Binary16 15360)[];
 FloatingInstruction 4(FloatConstant Binary16 16384)[]];half_dot_suffix:=tree_source_tail|}.
Definition tree_source_original:=ForInstruction 9 10 11 12[0%nat][13%nat][14%nat][FloatingType Binary32]tree_source_body.
Definition tree_output_test_ids : canonical_output_ids :=
 {|output_leader_ids:={|leader_partial_view_id:=20;leader_flag_view_id:=21;leader_index_id:=22;leader_sum_carry_id:=23;
 leader_valid_carry_id:=24;leader_loaded_partial_id:=25;leader_loaded_flag_id:=26;leader_next_sum_id:=27;leader_next_valid_id:=28|};
 output_lower_id:=9;output_upper_id:=29;output_stride_id:=11;output_zero_id:=13;output_one_word_id:=30;
 output_leader_result_id:=31;output_leader_flag_id:=32;output_condition_id:=33;output_half_id:=34;output_fast_half_id:=35;
 output_fallback_half_id:=36;output_original_sum_id:=14|}.
Definition check_tree_output_test actual lanes fresh:=
 match certify_tree_output_syntax tree_output_test_ids tree_source_original(RegionEnd YieldExit[])actual lanes fresh with
 |Some _=>true|None=>false end.
Definition tree_output_test_candidate:=match compile_published_tree 20 100 4 with
 |Some program=>tree_output_leader tree_output_test_ids tree_source_original(RegionEnd YieldExit[])program
 |None=>RegionEnd YieldExit[]end.
Example complete_tree_output_syntax_is_accepted:
 check_tree_output_test tree_output_test_candidate 4 100=true.
Proof. vm_compute;reflexivity. Qed.
Example stale_partial_count_is_refused:
 check_tree_output_test tree_output_test_candidate 8 100=false.
Proof. vm_compute;reflexivity. Qed.
Example stale_fresh_identifiers_are_refused:
 check_tree_output_test tree_output_test_candidate 4 101=false.
Proof. vm_compute;reflexivity. Qed.
Example ordered_fast_branch_cannot_stand_for_tree:
 check_tree_output_test(canonical_output_leader tree_output_test_ids tree_source_original(RegionEnd YieldExit[]))4 100=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_original_fallback_is_refused:
 check_tree_output_test(match compile_published_tree 20 100 4 with
 |Some program=>tree_output_leader tree_output_test_ids(FloatingInstruction 14(FloatConstant Binary32 0)[])(RegionEnd YieldExit[])program
 |None=>RegionEnd YieldExit[]end)4 100=false.
Proof. vm_compute;reflexivity. Qed.

(** Immutable operand transport is checked with the full generated output. *)
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.ir Require Import SequenceAdmission.
From Kcert.Analyses Require Import admission.AdmissionCertificate.
From Kcert.Domains.halfdot Require Import TreeImmutableOutput.
Definition tree_empty_schema:input_contract_schema:={|contract_scalars:=[];contract_buffers:=[];contract_separations:=[]|}.
Definition tree_immutable_accepts facts upper:=
 match certify_tree_immutable_output default_admission_rules Index64 facts upper[]tree_empty_schema 0
 tree_output_test_ids tree_source_original(RegionEnd YieldExit[])tree_output_test_candidate 4 100 with
 |Some _=>true|None=>false end.
Example constant_operand_tree_has_checked_immutable_fallback:
 tree_immutable_accepts[]256=true.
Proof. vm_compute;reflexivity. Qed.
Example source_iterator_without_headroom_is_refused:
 tree_immutable_accepts[]9223372036854775809=false.
Proof. vm_compute;reflexivity. Qed.
Example occupied_original_carry_is_refused:
 tree_immutable_accepts[(0%nat,AdmissionFloating Binary32)]256=false.
Proof. vm_compute;reflexivity. Qed.
