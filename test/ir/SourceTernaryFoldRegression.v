(** The source contribution observer agrees with actual decoded dot execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar NormalizedTypes NormalizedPrimitive NormalizedVector
 NormalizedTernaryDot RuntimeBinding StaticTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Analyses.integer Require Import TernaryDotExecution PackedTernaryDecode SourceI32Fold SourceTernaryFold SourceTernaryIteration.
Import ListNotations.
Open Scope Z_scope.

Definition source_dot_fixture_inputs:ternary_dot_inputs:={|dot_view:=0;
 dot_view_type:=NormalizedMemref 8 GlobalSpace[Some 16]NormalizedIdentity;
 dot_index:=1;dot_word:=2;dot_mask:=3;dot_bias:=4;dot_accumulator:=5|}.
Definition source_dot_fixture_lane offset:ternary_dot_lane:=
 let base:=(10+10*offset)%nat in
 {|dot_lane_index_constant:=base;dot_lane_shift_constant:=(base+1)%nat;
 dot_lane_index:=(base+2)%nat;dot_lane_byte:=(base+3)%nat;dot_lane_wide:=(base+4)%nat;
 dot_lane_shifted:=(base+5)%nat;dot_lane_code:=(base+6)%nat;dot_lane_signed:=(base+7)%nat;
 dot_lane_product:=(base+8)%nat;dot_lane_sum:=(base+9)%nat|}.
Definition source_dot_fixture_lanes:=map source_dot_fixture_lane(seq 0 16).
Definition source_dot_fixture:normalized_ternary_dot:={|ternary_dot_fresh_base:=200;
 ternary_dot_body:=flat_map(fun offset=>dot_lane_expansion source_dot_fixture_inputs
 (if Nat.eqb offset 0 then 5%nat else dot_lane_sum(source_dot_fixture_lane(offset-1)%nat))offset(source_dot_fixture_lane offset))(seq 0 16)|}.
Definition source_dot_fixture_types:type_environment:=fun id=>match decode_annotations Index64[
 (0%nat,dot_view_type source_dot_fixture_inputs);(1%nat,NormalizedIndex);
 (2%nat,dot_i32);(3%nat,dot_i32);(4%nat,dot_i32);(5%nat,dot_i32)]with Some types=>nth_error types id|None=>None end.
Definition source_dot_fixture_decode:=decode_normalized_primitive_sequence Index64 source_dot_fixture_types(ternary_dot_body source_dot_fixture).
Definition source_dot_fixture_instructions:=match source_dot_fixture_decode with Some(instructions,_)=>instructions|None=>[]end.
Definition source_dot_fixture_cfg:byte_memory_config:={|config_byte_order:=LittleEndian;
 config_address_width:=fun _=>Index64;config_alignment:=fun width=>Z.of_nat(storage_bytes width);config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition source_dot_fixture_context:=LogicalContext{|context_block:=0;context_thread:=0|}.
Definition source_dot_fixture_view:memref_descriptor:={|view_allocation:=0;view_element:=Store8;
 view_space:=GlobalSpace;view_offset:=0;view_extents:=[16];view_strides:=[1]|}.
Definition source_dot_fixture_cells address:=Some((37*address+128)mod 256).
Definition source_dot_fixture_memory:byte_memory:=fun id=>if Nat.eqb id 0 then
 Some{|allocation_domain:=GlobalDomain;allocation_base:=4096;allocation_size:=16;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=false;allocation_cells:=source_dot_fixture_cells|}else None.
Definition source_dot_fixture_env word initial:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding source_dot_fixture_view)
 |1%nat=>Some(ScalarBinding(Bits Index 0))
 |2%nat=>Some(source_i32_binding word)|3%nat=>Some(source_i32_binding 3)
 |4%nat=>Some(source_i32_binding 2)|5%nat=>Some(source_i32_binding initial)|_=>None end.
Definition source_dot_fixture_check word initial:=match
 eval_region_in_context 162 Index64 source_dot_fixture_cfg source_dot_fixture_context YieldExit[ScalarType(Integer W32)]
 (source_dot_region source_dot_fixture source_dot_fixture_instructions source_dot_fixture_inputs source_dot_fixture_lanes)
 (source_dot_fixture_env word initial)source_dot_fixture_memory,
 source_dot_read_bytes 16 source_dot_fixture_cfg source_dot_fixture_context source_dot_fixture_memory source_dot_fixture_view 0 0 with
 |Returned([ScalarBinding(Bits(Integer W32)actual)],_),Some bytes=>
 Z.eqb actual(subgroup_i32_add initial(ternary_i32_fold(dot_source_terms word 0 bytes)0))
 |_,_=>false end.
Example source_dot_fixture_recognized:
 decode_ternary_dot source_dot_fixture=Some(source_dot_fixture_inputs,source_dot_fixture_lanes).
Proof. vm_compute;reflexivity. Qed.
Example source_dot_fixture_decodes_160:
 match source_dot_fixture_decode with Some(instructions,_)=>Nat.eqb(List.length instructions)160|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_all_four_codes:
 forallb(fun word=>source_dot_fixture_check word 4294967295)[0;1431655765;2863311530;4294967295]=true.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_mixed_word:source_dot_fixture_check 2033208021 2147483648=true.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_arbitrary_initial_bits:
 forallb(source_dot_fixture_check 2033208021)[0;1;13;2147483647;2147483648;4294967295]=true.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_byte_observer_guards_bounds:
 source_dot_read_bytes 16 source_dot_fixture_cfg source_dot_fixture_context source_dot_fixture_memory source_dot_fixture_view 1 0=None.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_region_proof_consumer:forall word initial values final,
 0<=word<4294967296 ->0<=initial<4294967296 ->
 eval_region_in_context 162 Index64 source_dot_fixture_cfg source_dot_fixture_context YieldExit[ScalarType(Integer W32)]
 (source_dot_region source_dot_fixture source_dot_fixture_instructions source_dot_fixture_inputs source_dot_fixture_lanes)
 (source_dot_fixture_env word initial)source_dot_fixture_memory=Returned(values,final) ->
 exists bytes,source_dot_read_bytes 16 source_dot_fixture_cfg source_dot_fixture_context source_dot_fixture_memory source_dot_fixture_view 0 0=Some bytes /\
 values=[source_i32_binding(subgroup_i32_add initial(ternary_i32_fold(dot_source_terms word 0 bytes)0))] /\final=source_dot_fixture_memory.
Proof.
 intros word initial values final Word Initial Run.
 eapply source_dot_region_value with(types:=source_dot_fixture_types)(decoded:=match source_dot_fixture_decode with Some(_,types)=>types|None=>empty_type_environment end);
  try exact Run;try exact Word;try exact Initial;try reflexivity;try (vm_compute;reflexivity);lia.
Qed.

Definition source_dot_word_view:memref_descriptor:={|view_allocation:=1;view_element:=Store32;
 view_space:=GlobalSpace;view_offset:=0;view_extents:=[1];view_strides:=[1]|}.
Definition source_dot_iteration_parent:runtime_environment:=fun id=>match id with
 |0%nat=>Some(MemrefBinding source_dot_fixture_view)
 |3%nat=>Some(source_i32_binding 3)|4%nat=>Some(source_i32_binding 2)
 |6%nat=>Some(MemrefBinding source_dot_word_view)
 |7%nat=>Some(ScalarBinding(Bits Index 0))|8%nat=>Some(ScalarBinding(Bits Index 16))|_=>None end.
Definition source_dot_iteration_memory:byte_memory:=fun id=>if Nat.eqb id 1 then
 Some{|allocation_domain:=GlobalDomain;allocation_base:=8192;allocation_size:=4;
 allocation_live:=true;allocation_readable:=true;allocation_writable:=false;
 allocation_cells:=fun address=>nth_error(encode_little 4 2033208021)(Z.to_nat address)|}else source_dot_fixture_memory id.
Definition source_dot_iteration_prefix:=source_ternary_prefix source_dot_fixture_inputs 501 7 500 6 8.
Definition source_dot_iteration_body:=source_ternary_loop_body source_dot_fixture source_dot_fixture_inputs source_dot_fixture_lanes
 source_dot_fixture_instructions source_dot_iteration_prefix 166 source_dot_fixture_cfg source_dot_fixture_context source_dot_iteration_parent 501.
Example source_dot_iteration_summary_consumer:
 source_i32_iteration_summary 1 source_dot_iteration_body
 (source_ternary_term source_dot_fixture_inputs source_dot_iteration_prefix 166 source_dot_fixture_cfg source_dot_fixture_context
 source_dot_iteration_parent 501 source_dot_fixture_view source_dot_iteration_memory)source_dot_iteration_memory.
Proof.
 apply source_ternary_iteration_summary with(types:=source_dot_fixture_types)
 (decoded:=match source_dot_fixture_decode with Some(_,types)=>types|None=>empty_type_environment end)(wordview:=source_dot_word_view);
 try reflexivity;try (vm_compute;reflexivity);try (vm_compute;discriminate);lia.
Qed.
Example source_dot_iteration_observer_executes:
 observe_source_ternary_term source_dot_fixture_inputs source_dot_iteration_prefix 166 source_dot_fixture_cfg source_dot_fixture_context
 source_dot_iteration_parent 501 source_dot_fixture_view 0 source_dot_iteration_memory=
 Some(ternary_i32_fold(dot_source_terms 2033208021 0(map(fun index=>(37*Z.of_nat index+128)mod 256)(seq 0 16)))0).
Proof. vm_compute;reflexivity. Qed.
Example source_dot_iteration_actual_nonzero_initial:
 match source_dot_iteration_body 0[source_i32_binding 2147483648]source_dot_iteration_memory with
 |Returned([ScalarBinding(Bits(Integer W32)actual)],_)=>Z.eqb actual
 (subgroup_i32_add 2147483648(source_ternary_term source_dot_fixture_inputs source_dot_iteration_prefix 166
 source_dot_fixture_cfg source_dot_fixture_context source_dot_iteration_parent 501 source_dot_fixture_view source_dot_iteration_memory 0))
 |_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example source_dot_empty_iteration_fold:
 run_runtime_for 1 Index64[ScalarType(Integer W32)]source_dot_iteration_body 0 0 1
 [source_i32_binding 2147483648]source_dot_iteration_memory=Returned([source_i32_binding 2147483648],source_dot_iteration_memory).
Proof. vm_compute;reflexivity. Qed.
