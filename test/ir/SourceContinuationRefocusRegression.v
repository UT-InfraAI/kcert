(** A continuation can omit unused earlier SSA results and keep all used facts. *)
From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext.
From Kcert.Analyses Require Import scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution correspondence.SourceContinuationRefocus prefix.PrefixExecution.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition refocus_config:byte_memory_config:={|config_byte_order:=LittleEndian;config_address_width:=fun _=>Index64;config_alignment:=fun _=>1;config_hardware:=HardwareArithmetic.fp32_witness_hardware|}.
Definition refocus_context:=LogicalContext{|context_block:=0%N;context_thread:=0%N|}.
Definition refocus_memory:byte_memory:=fun _=>None.
Definition refocus_add:scalar_operation:={|scalar_instruction:=Binary Add;scalar_operands:=[Integer W32;Integer W32];scalar_result:=Integer W32;scalar_properties:=[]|}.
Definition refocus_setup:runtime_environment:=fun id=>match id with
 |0%nat=>Some(ScalarBinding(Bits(Integer W32)7))
 |2%nat=>Some(ScalarBinding(Bits Index 0))|3%nat=>Some(ScalarBinding(Bits Index 3))|4%nat=>Some(ScalarBinding(Bits Index 1))
 |5%nat=>Some(ScalarBinding(Bits(Integer W32)1))|_=>None end.
Definition refocus_constant result:=ScalarInstruction result{|scalar_instruction:=Constant 42;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[].
Definition refocus_prefix:=[refocus_constant 99].
Definition refocus_after:runtime_environment:=fun id=>if Nat.eqb id 99 then Some(ScalarBinding(Bits(Integer W32)42))else refocus_setup id.
Definition refocus_body:=RegionDo(ScalarInstruction 1 refocus_add[0;0]%nat)(RegionEnd YieldExit[1]%nat).
Example finite_continuation_check_excludes_the_unused_prefix_result:
 continuation_independent_of_prefixb refocus_prefix refocus_body=true.
Proof. vm_compute;reflexivity. Qed.
Example finite_continuation_check_rejects_a_changed_read:
 continuation_independent_of_prefixb[refocus_constant 0]refocus_body=false.
Proof. vm_compute;reflexivity. Qed.
Example finite_continuation_check_retains_freshness_of_future_definitions:
 continuation_independent_of_prefixb[refocus_constant 1]refocus_body=false.
Proof. vm_compute;reflexivity. Qed.
Example unused_earlier_result_can_be_omitted_from_the_continuation_entry:
 eval_region_in_context 6 Index64 refocus_config refocus_context YieldExit[ScalarType(Integer W32)]refocus_body refocus_after refocus_memory=
 eval_region_in_context 6 Index64 refocus_config refocus_context YieldExit[ScalarType(Integer W32)]refocus_body refocus_setup refocus_memory.
Proof. vm_compute;reflexivity. Qed.
Definition refocus_loop_body:=RegionDo(ScalarInstruction 13 refocus_add[11;5]%nat)(RegionEnd YieldExit[13]%nat).
Definition refocus_loop:=RegionDo(ForInstruction 2 3 4 10[11]%nat[0]%nat[12]%nat[ScalarType(Integer W32)]refocus_loop_body)
 (RegionEnd YieldExit[12]%nat).
Example nested_loop_is_independent_of_the_unused_prefix_result:
 continuation_independent_of_prefixb refocus_prefix refocus_loop=true.
Proof. vm_compute;reflexivity. Qed.
Example nested_loop_completion_keeps_its_exact_result_with_a_smaller_entry_environment:
 eval_region_in_context 20 Index64 refocus_config refocus_context YieldExit[ScalarType(Integer W32)]refocus_loop refocus_after refocus_memory=
 Returned([ScalarBinding(Bits(Integer W32)10)],refocus_memory)/\
 eval_region_in_context 20 Index64 refocus_config refocus_context YieldExit[ScalarType(Integer W32)]refocus_loop refocus_setup refocus_memory=
 Returned([ScalarBinding(Bits(Integer W32)10)],refocus_memory).
Proof. vm_compute;split;reflexivity. Qed.
Example generic_refocus_rule_applies_to_every_completed_loop_execution:forall prefix_fuel remaining fuel iw cfg context setup after memory published values final,
 eval_instruction_prefix prefix_fuel iw cfg context refocus_prefix setup memory=Returned(remaining,(after,published))->
 eval_region_in_context fuel iw cfg context YieldExit[ScalarType(Integer W32)]refocus_loop after published=Returned(values,final)->
 eval_region_in_context fuel iw cfg context YieldExit[ScalarType(Integer W32)]refocus_loop setup published=Returned(values,final).
Proof.
 intros;eapply source_continuation_refocus_complete with(prefix:=refocus_prefix);[vm_compute;reflexivity|exact H|exact H0].
Qed.
From Kcert.Analyses Require Import execution.RegionExitTransport.
Example source_kernel_return_moves_to_a_local_yield_scope:
 eval_region_in_context 20 Index64 refocus_config refocus_context ReturnExit[ScalarType(Integer W32)]
 (region_with_exit ReturnExit refocus_loop)refocus_after refocus_memory=
 eval_region_in_context 20 Index64 refocus_config refocus_context YieldExit[ScalarType(Integer W32)]
 (region_with_exit YieldExit(region_with_exit ReturnExit refocus_loop))refocus_after refocus_memory.
Proof. vm_compute;reflexivity. Qed.
Example capture_refocus_remains_valid_after_other_threads_change_memory:forall prefix_fuel remaining fuel iw cfg context setup after memory published later_memory values final,
 eval_instruction_prefix prefix_fuel iw cfg context refocus_prefix setup memory=Returned(remaining,(after,published))->
 eval_region_in_context fuel iw cfg context YieldExit[ScalarType(Integer W32)]refocus_loop after later_memory=Returned(values,final)->
 eval_region_in_context fuel iw cfg context YieldExit[ScalarType(Integer W32)]refocus_loop setup later_memory=Returned(values,final).
Proof.
 intros;eapply source_continuation_refocus_complete with(prefix:=refocus_prefix);[vm_compute;reflexivity|exact H|exact H0].
Qed.
