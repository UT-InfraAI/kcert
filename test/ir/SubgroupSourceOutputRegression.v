(** Execute the complete nested source, exact FP32 epilogue, and guards.
    This second source body is a readonly i32 load sum, with a nonzero carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingValue.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Analyses Require Import integer.SourceI32Fold integer.SourceI32Form integer.SourceI32Load
 integer.SourceTernaryIteration integer.I32SubgroupEpilogue integer.I32SubgroupMemory
 integer.SubgroupSourceExecution integer.SubgroupSourceWrites integer.SubgroupSourceCoverage
 integer.SubgroupSourceOutput integer.SubgroupInputSnapshot integer.SubgroupEmptyProperties
 integer.SubgroupSourceRecipe integer.SubgroupSourceWord
 prefix.PrefixExecution.
Import ListNotations.
Open Scope Z_scope.
Definition source_output_constant id ty value:=ScalarInstruction id(scalar_declaration(Constant value)[]ty[]) [].
Definition source_output_add id first second:=ScalarInstruction id(scalar_declaration(Binary Add)[Index;Index]Index[])[first;second].
Definition source_output_mul id first second:=ScalarInstruction id(scalar_declaration(Binary Mul)[Index;Index]Index[])[first;second].
Definition source_output_epi:subgroup_epilogue_ids:={|epi_scales:=2;epi_zero:=5;epi_one:=6;epi_sum:=24;
 epi_scale0:=25;epi_scale1:=26;epi_converted:=27;epi_product0:=28;epi_product1:=29;
 epi_output_base:=15;epi_column:=16;epi_output_index:=30;epi_output:=3|}.
Definition source_output_form:source_i32_form:={|source_i32_prefix:=[source_output_add 21 18 19;LoadInstruction 22 1[21%nat]];
 source_i32_carry:=20;source_i32_term:=22;source_i32_next:=23|}.
Definition source_output_syntax:subgroup_source_syntax:={|
 source_root_prefix:=[source_output_constant 5 Index 0;source_output_constant 6 Index 1;
 source_output_constant 7 Index 2;source_output_constant 8 Index 3;source_output_constant 9 Index 6;
 source_output_constant 10(Integer W32)4294967295];
 source_row_prefix:=[source_output_mul 14 13 9;source_output_mul 15 13 7];
 source_column_prefix:=[source_output_mul 17 16 8;source_output_add 18 14 17];
 source_zero:=5;source_one:=6;source_groups:=4;source_columns:=7;source_count:=8;source_initial:=10;
 source_group:=13;source_column:=16;source_induction:=19;source_carry:=20;source_sum:=24;
 source_word_region:=source_i32_form_region source_output_form;source_epilogue:=source_output_epi|}.
Definition source_output_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;
 config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition source_output_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Definition source_output_view allocation extent:memref_descriptor:={|view_allocation:=allocation;view_element:=Store32;
 view_space:=GlobalSpace;view_offset:=0;view_extents:=[extent];view_strides:=[1]|}.
Definition source_output_allocation base size writable cells:byte_allocation:={|allocation_domain:=GlobalDomain;
 allocation_base:=base;allocation_size:=size;allocation_live:=true;allocation_readable:=true;
 allocation_writable:=writable;allocation_cells:=cells|}.
Definition source_output_input_cells address:=nth_error(encode_little 4 1)(Z.to_nat(address mod 4)).
Definition source_output_scale_cells address:=nth_error(encode_little 4 1065353216++encode_little 4 1056964608)(Z.to_nat address).
Definition source_output_memory:byte_memory:=fun id=>match id with
 |1%nat=>Some(source_output_allocation 8192 48 false source_output_input_cells)
 |2%nat=>Some(source_output_allocation 12288 8 false source_output_scale_cells)
 |3%nat=>Some(source_output_allocation 16384 24 true(fun _=>Some 165))|_=>None end.
Definition source_output_environment groups:runtime_environment:=fun id=>match id with
 |1%nat=>Some(MemrefBinding(source_output_view 1 12))
 |2%nat=>Some(FloatingMemrefBinding Binary32(source_output_view 2 2))
 |3%nat=>Some(FloatingMemrefBinding Binary32(source_output_view 3 4))
 |4%nat=>Some(ScalarBinding(Bits Index groups))|_=>None end.
Definition source_output_run groups:=eval_region_in_context 100 Index64 source_output_cfg source_output_context
 ReturnExit[](subgroup_source_kernel source_output_syntax)(source_output_environment groups)source_output_memory.
Definition source_output_bytes groups:=match source_output_run groups with
 |Returned([],memory)=>match memory 3%nat with Some allocation=>Some(map(allocation_cells allocation)(map Z.of_nat(seq 0 24)))|None=>None end
 |_=>None end.
Example source_output_empty_preserves_all_bytes:source_output_bytes 0=Some(repeat(Some 165)24).
Proof. vm_compute;reflexivity. Qed.
Example source_output_partial_group_and_guards:source_output_bytes 1=
 Some(map(@Some Z)([0;0;128;63;0;0;128;63]++repeat 165 16)).
Proof. vm_compute;reflexivity. Qed.
Example source_output_complete_groups_and_guards:source_output_bytes 2=
 Some(map(@Some Z)([0;0;128;63;0;0;128;63;0;0;128;63;0;0;128;63]++repeat 165 8)).
Proof. vm_compute;reflexivity. Qed.
Example source_output_input_unchanged:
 match source_output_run 2 with Returned(_,memory)=>
  match memory 1%nat with Some allocation=>map(allocation_cells allocation)(map Z.of_nat(seq 0 48))=
   map source_output_input_cells(map Z.of_nat(seq 0 48))|None=>False end|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example source_output_scale_unchanged:
 match source_output_run 2 with Returned(_,memory)=>
  match memory 2%nat with Some allocation=>map(allocation_cells allocation)(map Z.of_nat(seq 0 8))=
   map source_output_scale_cells(map Z.of_nat(seq 0 8))|None=>False end|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example source_output_readonly_form_checked:source_i32_formb source_output_form=true.
Proof. vm_compute;reflexivity. Qed.
Example source_output_actual_epilogue_observer:
 let parent:=fun id=>match id with
 |2%nat=>Some(FloatingMemrefBinding Binary32(source_output_view 2 2))
 |5%nat=>Some(ScalarBinding(Bits Index 0))|6%nat=>Some(ScalarBinding(Bits Index 1))
 |24%nat=>Some(source_i32_binding 2)|15%nat=>Some(ScalarBinding(Bits Index 0))
 |16%nat=>Some(ScalarBinding(Bits Index 0))|_=>None end in
 observe_subgroup_epilogue source_output_epi 6 source_output_cfg source_output_context parent source_output_memory=Some[0;0;128;63].
Proof. vm_compute;reflexivity. Qed.
Example source_output_short_epilogue_refuses:
 observe_subgroup_epilogue source_output_epi 5 source_output_cfg source_output_context(source_output_environment 2)source_output_memory=None.
Proof. vm_compute;reflexivity. Qed.
Example source_output_erasure_preserves_complete_kernel:
 subgroup_empty_region(subgroup_source_kernel source_output_syntax)=Some(subgroup_source_kernel source_output_syntax).
Proof. vm_compute;reflexivity. Qed.
Example source_output_no_signed_overflow_relaxation:
 subgroup_empty_instruction(ScalarInstruction 100(scalar_declaration(Binary Add)[Integer W32;Integer W32](Integer W32)[OverflowFlags true false])[20%nat;22%nat])=None.
Proof. vm_compute;reflexivity. Qed.
Example source_output_empty_flags_only:
 subgroup_empty_instruction(ScalarInstruction 100(scalar_declaration(Binary Add)[Integer W32;Integer W32](Integer W32)[OverflowFlags false false])[20%nat;22%nat])=
 Some(ScalarInstruction 100 source_i32_add_operation[20%nat;22%nat]).
Proof. vm_compute;reflexivity. Qed.

Example source_output_whole_recipe_checked:
 subgroup_source_describe(subgroup_source_kernel source_output_syntax)=Some source_output_syntax.
Proof. vm_compute;reflexivity. Qed.
Example source_output_controls_checked:subgroup_source_controls_checkb source_output_syntax 2=true.
Proof. vm_compute;reflexivity. Qed.
Example source_output_wrong_column_literal_refused:subgroup_source_controls_checkb source_output_syntax 3=false.
Proof. vm_compute;reflexivity. Qed.
Definition source_output_load_plan:subgroup_source_load_plan:={|subgroup_load_form:=source_output_form;
 subgroup_load_before:=[source_output_add 21 18 19];subgroup_load_view:=1;subgroup_load_indices:=[21%nat]|}.
Example source_output_actual_word_checked:subgroup_check_source_load source_output_syntax=Some source_output_load_plan.
Proof. vm_compute;reflexivity. Qed.
Definition source_output_word_parent:runtime_environment:=fun id=>match id with
 |1%nat=>Some(MemrefBinding(source_output_view 1 12))
 |18%nat=>Some(ScalarBinding(Bits Index 0))|_=>None end.
Example source_output_word_certificate_consumer:forall fuel,
 source_i32_iteration_summary 3(subgroup_source_fold_body source_output_syntax fuel source_output_cfg source_output_context source_output_word_parent)
  (source_i32_observed_value source_output_form 2 source_output_cfg source_output_context source_output_word_parent 19 source_output_memory)source_output_memory.
Proof.
 intros fuel;eapply subgroup_source_load_summary with(plan:=source_output_load_plan)(descriptor:=source_output_view 1 12);
 [vm_compute;reflexivity|reflexivity|reflexivity].
Qed.
