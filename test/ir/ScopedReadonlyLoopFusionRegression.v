(** Actual scoped SCF fusion, finite refusals, and exact FP16 bit transport. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.ScopedPairedRegion execution.ScopedRegionApplication execution.CheckedScopedPairedRegion readonly.ReadonlyPairedCarriedLoops execution.RuntimeResultReadFrames base.BoundedEnvironment.
From Kcert.Test.ir Require Import ReadonlyFusionRegression.
From Kcert.Analyses Require Import execution.ScopedReadonlyLoopFusion.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.
Module F:=ReadonlyFusionRegression.
Definition scoped_root:runtime_environment:=fun id=>
 if Nat.eqb id 70 then Some(ScalarBinding(Bits(Integer W32)0))
 else if Nat.eqb id 71 then Some(ScalarBinding(Bits(Integer W32)3))else F.fusion_environment false id.
Definition scoped_parent:runtime_environment:=fun id=>if Nat.eqb id 100 then Some(ScalarBinding(Bits(Integer W1)1))else scoped_root id.
Definition scoped_types:=[ScalarType(Integer W32)].
Definition scoped_region:=scoped_paired_region 100
 [10;11]%nat[ScalarType Index;ScalarType(Integer W32)][101;102]%nat[104]%nat scoped_types F.fusion_body[102]%nat
 [10;11]%nat[ScalarType Index;ScalarType(Integer W32)][101;103]%nat[105]%nat scoped_types F.fusion_body[103]%nat.
Definition scoped_loop:=ForInstruction 2 3 4 101[102;103]%nat[70;71]%nat[108;109]%nat
 (scoped_types++scoped_types)scoped_region.
Definition scoped_observe instruction:=bind_execution
 (eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)instruction scoped_parent F.fusion_memory)
 (fun '(environment,memory)=>bind_execution(lookup_bindings environment[108;109]%nat)(fun values=>Returned(values,memory))).
Definition scoped_checked first_joint second_joint first_results second_results:=
 scoped_joint_loop_checksb 100 100 101[10;11]%nat[10;11]%nat first_joint second_joint first_results second_results
 [][]scoped_types scoped_types F.fusion_body F.fusion_body.
Example actual_scoped_joint_plan_is_checked:scoped_checked[102]%nat[103]%nat[104]%nat[105]%nat=true.
Proof. vm_compute;reflexivity. Qed.
Example missing_carry_is_refused:scoped_checked[][103]%nat[104]%nat[105]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_joint_binders_are_refused:scoped_checked[102]%nat[102]%nat[104]%nat[105]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example inner_results_cannot_replace_joint_carries:scoped_checked[102]%nat[103]%nat[102]%nat[105]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example joint_binders_cannot_replace_original_source_names:scoped_checked[11]%nat[103]%nat[104]%nat[105]%nat=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_scf_for_runs_both_nested_reductions:
 scoped_observe scoped_loop=Returned(F.fusion_seed 28++F.fusion_seed 31,F.fusion_memory).
Proof. vm_compute;reflexivity. Qed.
Example actual_zero_iteration_joint_loop_retains_both_initial_values:
 scoped_observe(ForInstruction 2 2 4 101[102;103]%nat[70;71]%nat[108;109]%nat
 (scoped_types++scoped_types)scoped_region)=Returned(F.fusion_seed 0++F.fusion_seed 3,F.fusion_memory).
Proof. vm_compute;reflexivity. Qed.

Example shared_instruction_theorem_constructs_the_actual_loop:exists after,
 bind_runtime_values scoped_parent[108;109]%nat(F.fusion_seed 28++F.fusion_seed 31)=Returned after/\
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)scoped_loop scoped_parent F.fusion_memory=Returned(after,F.fusion_memory).
Proof.
 unfold scoped_loop,scoped_region.
 eapply checked_scoped_joint_instruction with(fuel:=30%nat)(bound:=100%nat)
 (condition:=100%nat)(joint_induction:=101%nat)(candidate_parent:=scoped_parent)
 (first_joint_arguments:=[102]%nat)(second_joint_arguments:=[103]%nat)(first_types:=scoped_types)(second_types:=scoped_types)
 (first_body:=F.fusion_body)(second_body:=F.fusion_body)
 (first_parent:=scoped_root)(second_parent:=scoped_root)(first_static_values:=[])(second_static_values:=[])
 (first_static_types:=[])(second_static_types:=[])(first_static_operands:=[])(second_static_operands:=[])
 (first_arguments:=[10;11]%nat)(second_arguments:=[10;11]%nat)
 (first_results:=[104]%nat)(second_results:=[105]%nat)(first_fallback:=[102]%nat)(second_fallback:=[103]%nat)
 (lower:=Bits Index 0)(upper:=Bits Index 2)(step:=Bits Index 1)
 (left_output:=F.fusion_seed 28)(right_output:=F.fusion_seed 31)
 (left:=F.fusion_seed 0)(right:=F.fusion_seed 3)(left_final:=F.fusion_memory)(right_final:=F.fusion_memory).
 - vm_compute;reflexivity.
 - reflexivity.
 - intros id Below;unfold scoped_parent;destruct(Nat.eqb id 100)eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity].
 - intros id Below;unfold scoped_parent;destruct(Nat.eqb id 100)eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity].
 - reflexivity.
 - reflexivity.
 - repeat constructor;cbn;intuition congruence.
 - repeat constructor;lia.
 - intros id Member;cbn in Member;destruct Member as[<-|[<-|[<-|[]]]];reflexivity.
 - intros id Member;cbn in Member;destruct Member as[<-|[<-|[]]];reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - repeat constructor;cbn;intuition congruence.
 - intros id Member;cbn in Member;destruct Member as[<-|[<-|[]]];reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.

Definition nan_root:runtime_environment:=fun id=>
 if Nat.eqb id 70 then Some(FloatingBinding(FloatBits Binary16 32341))
 else if Nat.eqb id 71 then Some(FloatingBinding(FloatBits Binary16 32768))else F.fusion_environment false id.
Definition nan_parent:runtime_environment:=fun id=>if Nat.eqb id 100 then Some(ScalarBinding(Bits(Integer W1)1))else nan_root id.
Definition nan_types:=[FloatingType Binary16].
Definition nan_region:=scoped_paired_region 100
 [10;11]%nat[ScalarType Index;FloatingType Binary16][101;102]%nat[104]%nat nan_types(RegionEnd YieldExit[11]%nat)[102]%nat
 [10;11]%nat[ScalarType Index;FloatingType Binary16][101;103]%nat[105]%nat nan_types(RegionEnd YieldExit[11]%nat)[103]%nat.
Example actual_scoped_loop_copies_nan_payload_and_negative_zero:
 bind_execution(eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)
 (ForInstruction 2 3 4 101[102;103]%nat[70;71]%nat[108;109]%nat(nan_types++nan_types)nan_region)nan_parent F.fusion_memory)
 (fun '(environment,memory)=>lookup_bindings environment[108;109]%nat)=
 Returned[FloatingBinding(FloatBits Binary16 32341);FloatingBinding(FloatBits Binary16 32768)].
Proof. vm_compute;reflexivity. Qed.
