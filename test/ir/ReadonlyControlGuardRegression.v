(** Runtime guard selection, source-control provenance, and exact fallback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix.
From Kcert.Test.ir Require Import ReadonlyFusionRegression.
From Kcert.Analyses Require Import readonly.ReadonlyControlGuard readonly.ReadonlyGuardTotality.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Definition guard_pairs:=[(10%nat,20%nat);(11%nat,21%nat);(12%nat,22%nat)].
Definition guard_program:=fst(index_control_guard_program 100 120 guard_pairs).
Definition guard_output:=snd(index_control_guard_program 100 120 guard_pairs).
Definition guard_environment upper stride(seed:bool):runtime_environment:=fun id=>
 if Nat.eqb id 10 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 11 then Some(ScalarBinding(Bits Index 2))else
 if Nat.eqb id 12 then Some(ScalarBinding(Bits Index 1))else
 if Nat.eqb id 20 then Some(ScalarBinding(Bits Index 0))else
 if Nat.eqb id 21 then Some(ScalarBinding(Bits Index upper))else
 if Nat.eqb id 22 then Some(ScalarBinding(Bits Index stride))else
 if Nat.eqb id 30 then Some(ScalarBinding(Bits(Integer W32)7))else
 if Nat.eqb id 31 then Some(ScalarBinding(Bits(Integer W32)9))else
 if Nat.eqb id 100 then Some(ScalarBinding(guard_boolean_bits seed))else F.fusion_environment false id.
Definition observe_guard upper stride seed:=bind_execution
 (eval_instruction_prefix 8 Index64 F.fusion_config F.fusion_context guard_program(guard_environment upper stride seed)F.fusion_memory)
 (fun '(remaining,(local,memory))=>lookup_scalar local guard_output).
Example generated_guard_checks_three_controls_and_returns_the_last_conjunction:
 length guard_program=6%nat/\guard_output=125%nat.
Proof. vm_compute;split;reflexivity. Qed.
Example matching_controls_select_fusion:observe_guard 2 1 true=Returned(Bits(Integer W1)1).
Proof. vm_compute;reflexivity. Qed.
Example different_upper_bounds_select_fallback:observe_guard 3 1 true=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example different_strides_select_fallback:observe_guard 2 2 true=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example a_false_seed_remains_false:observe_guard 2 1 false=Returned(Bits(Integer W1)0).
Proof. vm_compute;reflexivity. Qed.
Example noncanonical_index_bits_are_refused:
 match observe_guard 18446744073709551616 1 true with Unsupported _=>true|_=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example source_guard_operands_are_retained:
 bind_execution(eval_instruction_prefix 8 Index64 F.fusion_config F.fusion_context guard_program(guard_environment 2 1 true)F.fusion_memory)
 (fun '(remaining,(local,memory))=>lookup_scalars local[10;11;12;20;21;22]%nat)=
 Returned[Bits Index 0;Bits Index 2;Bits Index 1;Bits Index 0;Bits Index 2;Bits Index 1].
Proof. vm_compute;reflexivity. Qed.
Definition guard_yes:=RegionDo(StoreInstruction 1 30[2]%nat)(RegionEnd YieldExit[]).
Definition guard_no:=RegionDo(StoreInstruction 1 31[2]%nat)(RegionEnd YieldExit[]).
Definition guard_full:=fold_right RegionDo
 (RegionDo(IfInstruction guard_output[][]guard_yes guard_no)(RegionEnd ReturnExit[]))guard_program.
Definition observe_choice upper stride seed:=bind_execution
 (eval_region_in_context 20 Index64 F.fusion_config F.fusion_context ReturnExit[]guard_full(guard_environment upper stride seed)F.fusion_memory)
 (fun '(values,memory)=>eval_memref_load Index64 F.fusion_config F.fusion_owner memory(F.fusion_view 1 WorkgroupSpace)[Bits Index 0]).
Example actual_fast_branch_has_its_exact_store:observe_choice 2 1 true=Returned(Bits(Integer W32)7).
Proof. vm_compute;reflexivity. Qed.
Example actual_fallback_has_its_exact_store:observe_choice 3 1 true=Returned(Bits(Integer W32)9).
Proof. vm_compute;reflexivity. Qed.
Example a_false_seed_uses_the_exact_fallback:observe_choice 2 1 false=Returned(Bits(Integer W32)9).
Proof. vm_compute;reflexivity. Qed.

Example actual_guard_truth_proves_all_three_control_values_equal:forall fuel iw cfg context environment memory remaining local final raw,
 eval_instruction_prefix fuel iw cfg context guard_program environment memory=Returned(remaining,(local,final))->
 lookup_scalar local guard_output=Returned(Bits(Integer W1)raw)->raw<>0->
 lookup_scalars local[10;11;12]%nat=lookup_scalars local[20;21;22]%nat.
Proof.
 intros fuel iw cfg context environment memory remaining local final raw Execute Selected Nonzero.
 eapply actual_guard_establishes_common_controls with(instructions:=guard_program)(output:=guard_output)(previous:=100%nat)(pairs:=guard_pairs).
 - eapply generated_index_control_guard_checked with(base:=120%nat);[reflexivity|auto].
 - reflexivity.
 - intros pair Member;exact Member.
 - exact Execute.
 - exact Selected.
 - exact Nonzero.
Qed.

Example generated_guard_totality_constructs_an_actual_completed_prefix:exists local,
 eval_pure_prefix Index64 F.fusion_context guard_program(guard_environment 2 1 true)=Returned local/\
 lookup_scalar local guard_output=Returned(Bits(Integer W1)1).
Proof.
 eapply generated_index_guard_total with(pairs:=guard_pairs)(previous:=100%nat)(base:=120%nat)(seed:=true).
 - reflexivity.
 - lia.
 - reflexivity.
 - intros id Range;unfold guard_environment,F.fusion_environment.
   repeat match goal with|-context[Nat.eqb id ?value]=>rewrite(proj2(Nat.eqb_neq id value)ltac:(lia))end.
   destruct id as[|id];[lia|].
   destruct id as[|id];[lia|].
   destruct id as[|id];[lia|].
   destruct id as[|id];[lia|].
   destruct id as[|id];[lia|].
   destruct id as[|id];[lia|].
   reflexivity.
 - repeat constructor;cbn;lia.
 - intros pair Member;cbn[guard_pairs]in Member;destruct Member as[<-|[<-|[<-|[]]]];
   [exists 0,0|exists 2,2|exists 1,1];repeat split;try reflexivity;vm_compute;discriminate.
 - reflexivity.
Qed.
