(** Execute both guard outcomes and check exact private-scope restoration. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext.
From Kcert.Spec.profiles.a100_v0 Require Import Launch.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch prefix.PrefixExecution execution.StructuredInstructionChain fusion.FusedSourceDecode.
From Kcert.Test.ir Require Import FusedSourceDecodeRegression CoarsenedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedSetupExports fusion.FusedPhaseProgram.
From Kcert.Forms.fuse_readonly_members Require Import FusedMemberExports.
From Kcert.Analyses Require Import fusion.FusedSetupExportExecution.
Import ListNotations.
Open Scope nat_scope.
Module P:=CoarsenedPhaseProgramRegression.
Definition program_test_phase:fusion_source_phase.
Proof.
 let checked:=eval vm_compute in(certify_fusion_source_phase 128 decode_test_source)in
 lazymatch checked with Some ?plan=>exact(checked_fusion_phase _ _ plan)end.
Defined.
Definition program_test_parent:runtime_environment :=fun id=>
 if Nat.eqb id 100 then Some(ScalarBinding(Bits(Integer W1)1%Z))else
 if Nat.eqb id 8 then Some(MemrefBinding(P.planned_view 1 GlobalSpace))else None.
Definition program_test_context:=PhysicalContext a100_launch_limits
 (P.planned_context(coarsened_launch 2 decode_test_shape)0).
Definition program_test_run instruction := bind_execution
 (eval_instruction_in_context Index64 P.planned_config program_test_context 512
 (eval_region_in_context 512 Index64 P.planned_config program_test_context)instruction program_test_parent P.planned_memory)
 (fun '(after,memory)=>bind_execution(eval_byte_load Index64 P.planned_config
 {|context_block:=0;context_thread:=0|}memory 1 0 Store32)
 (fun value=>Returned(value,after 0,after 100,after 128))).
Example the_source_plan_checks_the_generated_joint_program:
 fusion_phase_program_checkb 128 program_test_phase=true.
Proof. vm_compute;reflexivity. Qed.
Example the_generated_fused_prefix_runs_and_restores_the_exact_parent_observations:
 program_test_run(fusion_phase_private_prefix 128 program_test_phase)=
 Returned(Bits(Integer W32)9%Z,None,Some(ScalarBinding(Bits(Integer W1)1%Z)),None).
Proof. vm_compute;reflexivity. Qed.
Example the_generated_fused_prefix_matches_the_actual_source_prefix:
 program_test_run(fusion_phase_private_prefix 128 program_test_phase)=
 program_test_run(private_void_scope 100(fusion_phase_fallback program_test_phase)).
Proof. vm_compute;reflexivity. Qed.
Definition program_test_upper member upper:fusion_source_member :=
 {|fusion_member_outer_setup:=fusion_member_outer_setup member;fusion_member_inner_setup:=fusion_member_inner_setup member;
 fusion_member_lower:=fusion_member_lower member;fusion_member_upper:=upper;fusion_member_step:=fusion_member_step member;
 fusion_member_induction:=fusion_member_induction member;fusion_member_arguments:=fusion_member_arguments member;
 fusion_member_initial:=fusion_member_initial member;fusion_member_results:=fusion_member_results member;
 fusion_member_types:=fusion_member_types member;fusion_member_body:=fusion_member_body member;fusion_member_suffix:=fusion_member_suffix member|}.
Definition program_test_unequal:fusion_source_phase :=
 {|fusion_phase_truth:=fusion_phase_truth program_test_phase;fusion_phase_first:=fusion_phase_first program_test_phase;
 fusion_phase_second:=program_test_upper(fusion_phase_second program_test_phase)0;
 fusion_phase_barrier:=fusion_phase_barrier program_test_phase;fusion_phase_after:=fusion_phase_after program_test_phase|}.
Definition program_test_guard phase := bind_execution
 (eval_instruction_prefix 512 Index64 P.planned_config program_test_context(fusion_phase_setup 128 phase)
 program_test_parent P.planned_memory)(fun '(_,(after,_))=>lookup_scalar after(snd(fusion_phase_guard 128 phase))).
Example equal_source_controls_select_the_joint_loop:
 program_test_guard program_test_phase=Returned(Bits(Integer W1)1%Z).
Proof. vm_compute;reflexivity. Qed.
Example unequal_source_controls_select_the_original_members:
 program_test_guard program_test_unequal=Returned(Bits(Integer W1)0%Z).
Proof. vm_compute;reflexivity. Qed.
Example the_original_member_fallback_runs_with_unequal_controls:
 program_test_run(fusion_phase_private_prefix 128 program_test_unequal)=
 Returned(Bits(Integer W32)1%Z,None,Some(ScalarBinding(Bits(Integer W1)1%Z)),None).
Proof. vm_compute;reflexivity. Qed.
Example the_unequal_control_candidate_matches_its_actual_source:
 program_test_run(fusion_phase_private_prefix 128 program_test_unequal)=
 program_test_run(private_void_scope 100(fusion_phase_fallback program_test_unequal)).
Proof. vm_compute;reflexivity. Qed.
Example generated_aliases_cannot_use_an_earlier_source_identity_bound:
 fusion_phase_program_checkb 100 program_test_phase=false.
Proof. vm_compute;reflexivity. Qed.
Definition program_test_load_setup member:fusion_source_member :=
 {|fusion_member_outer_setup:=fusion_member_outer_setup member;
 fusion_member_inner_setup:=LoadInstruction 15 8[0]::fusion_member_inner_setup member;
 fusion_member_lower:=fusion_member_lower member;fusion_member_upper:=fusion_member_upper member;fusion_member_step:=fusion_member_step member;
 fusion_member_induction:=fusion_member_induction member;fusion_member_arguments:=fusion_member_arguments member;
 fusion_member_initial:=fusion_member_initial member;fusion_member_results:=fusion_member_results member;
 fusion_member_types:=fusion_member_types member;fusion_member_body:=fusion_member_body member;fusion_member_suffix:=fusion_member_suffix member|}.
Definition program_test_read_setup_phase:fusion_source_phase :=
 {|fusion_phase_truth:=fusion_phase_truth program_test_phase;fusion_phase_first:=program_test_load_setup(fusion_phase_first program_test_phase);
 fusion_phase_second:=fusion_phase_second program_test_phase;fusion_phase_barrier:=fusion_phase_barrier program_test_phase;
 fusion_phase_after:=fusion_phase_after program_test_phase|}.
Example the_initial_export_builder_refuses_a_load_setup:
 fusion_phase_program_checkb 128 program_test_read_setup_phase=false.
Proof. vm_compute;reflexivity. Qed.
