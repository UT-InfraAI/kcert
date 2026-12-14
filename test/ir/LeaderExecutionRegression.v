(** Actual decoded MLIR regressions include complete, empty, exceptional, and lazy paths. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import execution.StructuredBindingFrame.
From Kcert.Analyses Require Import halfdot.FP32LocalTrace.
From Kcert.Test.ir Require Import FP32LocalRegression.
From Kcert.Test.ir Require Import LocalPartitionRegression.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Domains.halfdot Require Import PublishedLeaderReads.
From Kcert.Domains.halfdot Require Import PublishedLeaderFold.
From Kcert.Test.ir Require Import LeaderCouplingRegression.
From Kcert.Domains.halfdot Require Import LeaderDecodedSyntax.
From Kcert.Domains.halfdot Require Import LeaderDecodedExecution.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop.
From Kcert.Domains.halfdot Require Import LeaderDecodedFor.
From Kcert.Domains.halfdot Require Import LeaderGuardedDispatch.
Import ListNotations.
Open Scope Z_scope.
Definition decoded_leader_ids : leader_region_ids :=
 {|leader_partial_view_id:=0;leader_flag_view_id:=1;leader_index_id:=2;
 leader_sum_carry_id:=3;leader_valid_carry_id:=4;leader_loaded_partial_id:=5;
 leader_loaded_flag_id:=6;leader_next_valid_id:=7;leader_next_sum_id:=8|}.
Definition decoded_leader_parent(upper:Z):runtime_environment := fun id=>
 if Nat.eqb id 0 then Some(FloatingMemrefBinding Binary32 leader_partial_view)else
 if Nat.eqb id 1 then Some(MemrefBinding leader_flag_view)else
 if Nat.eqb id 9 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 10 then Some(ScalarBinding(Bits Index upper))else
 if Nat.eqb id 11 then Some(ScalarBinding(Bits Index 1))else
 if Nat.eqb id 12 then Some local_fp32_zero else
 if Nat.eqb id 13 then Some(leader_flag_binding true)else None.
Definition decoded_leader_instruction := leader_decoded_for 9 10 11 12 13 14 15 decoded_leader_ids.
Definition decoded_leader_execute fuel upper memory :=
 eval_instruction_in_context Index64 local_cfg(LogicalContext leader_owner)fuel
 (eval_region_in_context fuel Index64 local_cfg(LogicalContext leader_owner))decoded_leader_instruction(decoded_leader_parent upper)memory.
Definition decoded_leader_after upper result flag :runtime_environment :=fun id=>
 if Nat.eqb id 15 then Some(leader_flag_binding flag)else
 if Nat.eqb id 14 then Some result else decoded_leader_parent upper id.
Example decoded_actual_four_lane_for :
 decoded_leader_execute 16 4 leader_memory=Returned(decoded_leader_after 4 local_float_four true,leader_memory).
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_empty_for :
 decoded_leader_execute 0 0 leader_memory=Returned(decoded_leader_after 0 local_fp32_zero true,leader_memory).
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_complete_slots :
 leader_slots_from Index64 local_cfg leader_memory leader_partial_view leader_flag_view 0 leader_actual_published.
Proof.
 cbn[leader_slots_from leader_actual_published];split;[exact leader_actual_slot_zero|].
 split;[exact leader_actual_slot_one|];split;[exact leader_actual_slot_two|];split;[exact leader_actual_slot_three|exact I].
Qed.
Example decoded_actual_for_derives_full_publication_trace :
 published_leader_fold_trace Index64 local_cfg leader_owner leader_memory leader_partial_view leader_flag_view 4 0 local_fp32_zero true
 leader_actual_published local_float_four true.
Proof.
 destruct(actual_decoded_leader_for_complete_trace Index64 local_cfg(LogicalContext leader_owner)16(decoded_leader_parent 4)leader_memory
 9 10 11 12 13 14 15 decoded_leader_ids leader_partial_view leader_flag_view leader_actual_published local_fp32_zero true
 (decoded_leader_after 4 local_float_four true)leader_memory leader_partial_dense_access leader_flag_dense_access
 ltac:(vm_compute;reflexivity)decoded_actual_complete_slots eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl decoded_actual_four_lane_for)
 as(result&flag&Memory&Bind&Trace).
 vm_compute in Bind;inversion Bind.
 assert(Result:result=local_float_four).
 { apply(f_equal(fun env=>env 14%nat))in H0;cbn in H0;injection H0 as Equal;exact Equal. }
 assert(Flag:flag=true).
 { apply(f_equal(fun env=>env 15%nat))in H0.
   change(Some(leader_flag_binding flag)=Some(leader_flag_binding true))in H0.
   injection H0 as Equal;destruct flag;[reflexivity|discriminate]. }
 subst;exact Trace.
Qed.
Example decoded_actual_partial_round_for :
 match decoded_leader_execute 16 3 leader_memory with
 |Returned(local,memory)=>local 14%nat=Some local_float_four /\local 15%nat=Some(leader_flag_binding true)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example decoded_actual_one_lane_for :
 match decoded_leader_execute 16 1 leader_memory with
 |Returned(local,memory)=>local 14%nat=Some local_float_two /\local 15%nat=Some(leader_flag_binding true)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example decoded_actual_failed_flag_for :
 match decoded_leader_execute 16 4(leader_test_memory[1073741824;1073741824;0;0][1;0;1;1])with
 |Returned(local,memory)=>local 14%nat=Some local_float_four /\local 15%nat=Some(leader_flag_binding false)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example decoded_actual_nan_false_for :
 match decoded_leader_execute 16 4(leader_test_memory[2143289399;0;0;0][0;1;1;1])with
 |Returned(local,memory)=>local 14%nat=Some(FloatingBinding(FloatBits Binary32 2143289344)) /\local 15%nat=Some(leader_flag_binding false)|_=>False end.
Proof. vm_compute;split;reflexivity. Qed.
Example decoded_actual_uninitialized_for_refused :
 leader_returnedb(decoded_leader_execute 16 4(leader_test_memory[][]))=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_extent_overrun_refused :
 leader_returnedb(decoded_leader_execute 16 5 leader_memory)=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_short_body_fuel_refused :
 leader_returnedb(decoded_leader_execute 4 4 leader_memory)=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_zero_loop_fuel_refused :
 decoded_leader_execute 0 4 leader_memory=Exhausted.
Proof. vm_compute;reflexivity. Qed.
Definition decoded_flag_environment(flag:bool):runtime_environment :=fun id=>
 if Nat.eqb id 0 then Some(guarded_dot_flag_binding flag)else
 if Nat.eqb id 1 then Some(leader_flag_binding true)else None.
Definition decoded_cast flag :=eval_instruction_in_context Index64 local_cfg(LogicalContext leader_owner)4
 (eval_region_in_context 4 Index64 local_cfg(LogicalContext leader_owner))
 (ScalarInstruction 2 leader_flag_extend_operation[0%nat])(decoded_flag_environment flag)leader_memory.
Example decoded_actual_unsigned_true_cast :match decoded_cast true with Returned(local,_)=>local 2%nat=Some(leader_flag_binding true)|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_unsigned_false_cast :match decoded_cast false with Returned(local,_)=>local 2%nat=Some(leader_flag_binding false)|_=>False end.
Proof. vm_compute;reflexivity. Qed.
Definition decoded_dispatch_environment flag:runtime_environment :=fun id=>
 if Nat.eqb id 0 then Some(leader_flag_binding flag)else
 if Nat.eqb id 1 then Some(leader_flag_binding true)else
 if Nat.eqb id 2 then Some(ScalarBinding(Bits(Integer W32)7))else None.
Definition decoded_working_branch:=RegionEnd YieldExit[2%nat].
Definition decoded_unavailable_branch:=RegionEnd YieldExit[99%nat].
Definition decoded_dispatch flag yes no :=eval_region_in_context 8 Index64 local_cfg(LogicalContext leader_owner)YieldExit[ScalarType(Integer W32)]
 (RegionDo(ScalarInstruction 3 leader_flag_test_operation[0%nat;1%nat])
  (RegionDo(IfInstruction 3[4%nat][ScalarType(Integer W32)]yes no)(RegionEnd YieldExit[4%nat])))
 (decoded_dispatch_environment flag)leader_memory.
Example decoded_actual_true_dispatch_is_lazy :decoded_dispatch true decoded_working_branch decoded_unavailable_branch=
 Returned([ScalarBinding(Bits(Integer W32)7)],leader_memory).
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_false_dispatch_is_lazy :decoded_dispatch false decoded_unavailable_branch decoded_working_branch=
 Returned([ScalarBinding(Bits(Integer W32)7)],leader_memory).
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_true_selected_failure_is_kept :
 leader_returnedb(decoded_dispatch true decoded_unavailable_branch decoded_working_branch)=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_actual_false_selected_failure_is_kept :
 leader_returnedb(decoded_dispatch false decoded_working_branch decoded_unavailable_branch)=false.
Proof. vm_compute;reflexivity. Qed.
Example decoded_leader_parent_bounds_are_signed_checked :signed_bits Index64 Index 4=4.
Proof. apply leader_index_signed_small;change(0<=4<9223372036854775808);lia. Qed.
Example decoded_original_caller_bindings_survive :forall id value,
 decoded_leader_parent 4 id=Some value ->decoded_leader_after 4 local_float_four true id=Some value.
Proof.
 intros id value Known;eapply(bind_runtime_values_preserves_existing [14%nat;15%nat](decoded_leader_parent 4)
 [local_float_four;leader_flag_binding true](decoded_leader_after 4 local_float_four true)).
 - vm_compute;reflexivity.
 - exact Known.
Qed.
