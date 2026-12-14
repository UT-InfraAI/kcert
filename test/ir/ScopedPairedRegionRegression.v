(** Run the generated SCF bodies and reject malformed scope descriptions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.ScopedRegionApplication execution.ScopedRegionChecks execution.ScopedPairedRegion execution.StructuredFuelMonotonicity readonly.ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition scoped_test_config:byte_memory_config:=
 {|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition scoped_test_memory:byte_memory:=fun _=>None.
Definition scoped_test_context:=LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition scoped_test_add:scalar_operation:=
 {|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition scoped_test_env:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits(Integer W32)1))
 |10%nat=>Some(ScalarBinding(Bits(Integer W1)1))
 |11%nat=>Some(ScalarBinding(Bits(Integer W32)4))
 |12%nat=>Some(FloatingBinding(FloatBits Binary16 32341))
 |13%nat=>Some(ScalarBinding(Bits(Integer W32)9))
 |14%nat=>Some(ScalarBinding(Bits Index 0))
 |15%nat=>Some(ScalarBinding(Bits Index 3))
 |16%nat=>Some(ScalarBinding(Bits Index 1))
 |_=>None end.
Definition scoped_test_first:=RegionDo(ScalarInstruction 2 scoped_test_add[1;0]%nat)(RegionEnd YieldExit[2]%nat).
Definition scoped_test_second:=RegionDo(ScalarInstruction 2 scoped_test_add[1;0]%nat)(RegionEnd YieldExit[2]%nat).
Definition scoped_test_pair:=scoped_paired_region 10
 [1]%nat[ScalarType(Integer W32)][11]%nat[20]%nat[ScalarType(Integer W32)]scoped_test_first[11]%nat
 [1]%nat[ScalarType(Integer W32)][13]%nat[21]%nat[ScalarType(Integer W32)]scoped_test_second[13]%nat.
Definition scoped_test_run fuel body types:=eval_region_in_context fuel Index64 scoped_test_config scoped_test_context YieldExit types body scoped_test_env scoped_test_memory.
Example overlapping_local_names_have_distinct_scoped_results:
 scoped_test_run 8 scoped_test_pair[ScalarType(Integer W32);ScalarType(Integer W32)]=
 Returned([ScalarBinding(Bits(Integer W32)5);ScalarBinding(Bits(Integer W32)10)],scoped_test_memory).
Proof. vm_compute;reflexivity. Qed.
Definition scoped_test_nan_pair:=scoped_paired_region 10
 [1]%nat[ScalarType(Integer W32)][11]%nat[20]%nat[ScalarType(Integer W32)]scoped_test_first[11]%nat
 [1]%nat[FloatingType Binary16][12]%nat[21]%nat[FloatingType Binary16](RegionEnd YieldExit[1]%nat)[12]%nat.
Example paired_region_preserves_nan_payload_bits:
 scoped_test_run 8 scoped_test_nan_pair[ScalarType(Integer W32);FloatingType Binary16]=
 Returned([ScalarBinding(Bits(Integer W32)5);FloatingBinding(FloatBits Binary16 32341)],scoped_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example one_scoped_call_keeps_local_aliases_out_of_parent:
 match eval_instruction_in_context Index64 scoped_test_config scoped_test_context 7
 (eval_region_in_context 7 Index64 scoped_test_config scoped_test_context)
 (scoped_region_application 10[1]%nat[ScalarType(Integer W32)][11]%nat[20]%nat[ScalarType(Integer W32)]scoped_test_first[11]%nat)
 scoped_test_env scoped_test_memory with
 |Returned(after,_)=>[after 1%nat;after 2%nat;after 20%nat;after 11%nat]
 |_=>[]end=[None;None;Some(ScalarBinding(Bits(Integer W32)5));Some(ScalarBinding(Bits(Integer W32)4))].
Proof. vm_compute;reflexivity. Qed.
Example too_little_scoped_body_fuel_is_exhausted:
 scoped_test_run 2 scoped_test_pair[ScalarType(Integer W32);ScalarType(Integer W32)]=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Example more_scoped_body_fuel_preserves_the_complete_result:
 scoped_test_run 8 scoped_test_pair[ScalarType(Integer W32);ScalarType(Integer W32)]=
 scoped_test_run 40 scoped_test_pair[ScalarType(Integer W32);ScalarType(Integer W32)].
Proof. vm_compute;reflexivity. Qed.
Definition scoped_test_loop_body:=scoped_paired_region 10
 [1]%nat[ScalarType(Integer W32)][31]%nat[40]%nat[ScalarType(Integer W32)]scoped_test_first[31]%nat
 [1]%nat[ScalarType(Integer W32)][32]%nat[41]%nat[ScalarType(Integer W32)]scoped_test_second[32]%nat.
Definition scoped_test_loop:=ForInstruction 14 15 16 30[31;32]%nat[11;13]%nat[50;51]%nat
 [ScalarType(Integer W32);ScalarType(Integer W32)]scoped_test_loop_body.
Example ordinary_scf_loop_executes_both_scoped_carries:
 scoped_test_run 18(RegionDo scoped_test_loop(RegionEnd YieldExit[50;51]%nat))[ScalarType(Integer W32);ScalarType(Integer W32)]=
 Returned([ScalarBinding(Bits(Integer W32)7);ScalarBinding(Bits(Integer W32)12)],scoped_test_memory).
Proof. vm_compute;reflexivity. Qed.
Example nested_loop_completion_survives_more_fuel:
 scoped_test_run 18(RegionDo scoped_test_loop(RegionEnd YieldExit[50;51]%nat))[ScalarType(Integer W32);ScalarType(Integer W32)]=
 scoped_test_run 80(RegionDo scoped_test_loop(RegionEnd YieldExit[50;51]%nat))[ScalarType(Integer W32);ScalarType(Integer W32)].
Proof. vm_compute;reflexivity. Qed.
Definition scope_check bound condition arguments types results out body:=
 match certify_scoped_application bound condition arguments types results out body with Some _=>true|None=>false end.
Example finite_scope_check_accepts_original_local_region:
 scope_check 10 10[1]%nat[ScalarType(Integer W32)][20]%nat[ScalarType(Integer W32)]scoped_test_first=true.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_escaping_body_identity:
 scope_check 2 10[1]%nat[ScalarType(Integer W32)][20]%nat[ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_duplicate_aliases:
 scope_check 10 10[1;1]%nat[ScalarType(Integer W32);ScalarType(Integer W32)][20]%nat[ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_result_in_original_scope:
 scope_check 10 10[1]%nat[ScalarType(Integer W32)][2]%nat[ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_condition_as_result:
 scope_check 10 10[1]%nat[ScalarType(Integer W32)][10]%nat[ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_duplicate_results:
 scope_check 10 10[1]%nat[ScalarType(Integer W32)][20;20]%nat[ScalarType(Integer W32);ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_bad_alias_arity:
 scope_check 10 10[1]%nat[][20]%nat[ScalarType(Integer W32)]scoped_test_first=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_scope_check_rejects_writes:
 scope_check 10 10[1]%nat[ScalarType(Integer W32)][20]%nat[]
 (RegionDo(StoreInstruction 3 1[4]%nat)(RegionEnd YieldExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
From Kcert.Analyses Require Import execution.CheckedScopedPairedRegion.
Definition pair_scope_check first_results second_results:=match certify_scoped_pair 10 10
 [1]%nat[ScalarType(Integer W32)]first_results[ScalarType(Integer W32)]scoped_test_first
 [1]%nat[ScalarType(Integer W32)]second_results[ScalarType(Integer W32)]scoped_test_second with Some _=>true|None=>false end.
Example finite_pair_check_accepts_distinct_outer_results:pair_scope_check[20]%nat[21]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example finite_pair_check_rejects_cross_region_result_collision:pair_scope_check[20]%nat[20]%nat=false.
Proof. vm_compute;reflexivity. Qed.
