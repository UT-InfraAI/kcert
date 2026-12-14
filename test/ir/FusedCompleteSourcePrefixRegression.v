(** Apply the complete source adapter to both generated guard outcomes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedSetupFrames execution.BoundedStructured readonly.ReadonlyFixedViews prefix.InferredPrefixTrail scheduling.ThreadFragmentContext.
From Kcert.Test.ir Require Import FusedPhaseProgramRegression.
From Kcert.Analyses Require Import fusion.FusedReplaceableJoint.
Import ListNotations.
Definition complete_test_member phase member memory:=
 eval_instruction_in_context Index64 P.planned_config program_test_context 512
 (eval_region_in_context 512 Index64 P.planned_config program_test_context)
 (fusion_member_instruction(fusion_phase_truth phase)member)program_test_parent memory.
Definition complete_test_memory(outcome:execution_outcome(runtime_environment*byte_memory)):=match outcome with Returned(_,memory)=>memory|_=>P.planned_memory end.
Definition complete_test_middle phase:=complete_test_memory(complete_test_member phase(fusion_phase_first phase)P.planned_memory).
Definition complete_test_final phase:=complete_test_memory(complete_test_member phase(fusion_phase_second phase)(complete_test_middle phase)).
Definition complete_test_paths phase:=exists source_events candidate_events,
 write_trail source_events=write_trail candidate_events /\
 (forall expected types following rest,observed_thread_path Index64 P.planned_config program_test_context
 (ThreadRunning expected types(fold_right RegionDo following(fusion_phase_prefix phase))program_test_parent rest)P.planned_memory
 (ThreadRunning expected types following program_test_parent rest)(complete_test_final phase)source_events) /\
 (forall expected types following rest,observed_thread_path Index64 P.planned_config program_test_context
 (ThreadRunning expected types(RegionDo(fusion_phase_private_prefix 128 phase)following)program_test_parent rest)P.planned_memory
 (ThreadRunning expected types following program_test_parent rest)(complete_test_final phase)candidate_events).
Lemma complete_test_parent_bounded:fusion_environment_bounded 128 program_test_parent.
Proof.
 intros id Above;unfold program_test_parent.
 destruct(Nat.eqb id 100)eqn:First;[apply Nat.eqb_eq in First;lia|].
 destruct(Nat.eqb id 8)eqn:Second;[apply Nat.eqb_eq in Second;lia|reflexivity].
Qed.
Example equal_controls_have_complete_source_derived_fusion_paths:complete_test_paths program_test_phase.
Proof.
 eapply completed_fusion_source_prefix with(first_fuel:=512)(second_fuel:=512)(views:=[]).
 - vm_compute;reflexivity.
 - apply fusion_setup_layout_sound;vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - assert(Check:structured_identity_bound_check 128
   (RegionDo(fusion_member_instruction(fusion_phase_truth program_test_phase)(fusion_phase_first program_test_phase))(RegionEnd YieldExit[]))=true)by(vm_compute;reflexivity).
   apply structured_identity_bound_check_spec in Check;apply bounded_structured_do in Check;exact(proj1 Check).
 - assert(Check:structured_identity_bound_check 128
   (RegionDo(fusion_member_instruction(fusion_phase_truth program_test_phase)(fusion_phase_second program_test_phase))(RegionEnd YieldExit[]))=true)by(vm_compute;reflexivity).
   apply structured_identity_bound_check_spec in Check;apply bounded_structured_do in Check;exact(proj1 Check).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - intros id binding view Member;contradiction.
 - vm_compute;reflexivity.
 - intros[|[|id]]allocation Lookup;cbn[P.planned_memory]in Lookup;try discriminate;injection Lookup as <-;exact I.
 - vm_compute;reflexivity.
 - exact complete_test_parent_bounded.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.

Example unequal_controls_have_complete_source_derived_fallback_paths:complete_test_paths program_test_unequal.
Proof.
 eapply completed_fusion_source_prefix with(first_fuel:=512)(second_fuel:=512)(views:=[]).
 - vm_compute;reflexivity.
 - apply fusion_setup_layout_sound;vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - assert(Check:structured_identity_bound_check 128
   (RegionDo(fusion_member_instruction(fusion_phase_truth program_test_unequal)(fusion_phase_first program_test_unequal))(RegionEnd YieldExit[]))=true)by(vm_compute;reflexivity).
   apply structured_identity_bound_check_spec in Check;apply bounded_structured_do in Check;exact(proj1 Check).
 - assert(Check:structured_identity_bound_check 128
   (RegionDo(fusion_member_instruction(fusion_phase_truth program_test_unequal)(fusion_phase_second program_test_unequal))(RegionEnd YieldExit[]))=true)by(vm_compute;reflexivity).
   apply structured_identity_bound_check_spec in Check;apply bounded_structured_do in Check;exact(proj1 Check).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - intros id binding view Member;contradiction.
 - vm_compute;reflexivity.
 - intros[|[|id]]allocation Lookup;cbn[P.planned_memory]in Lookup;try discriminate;injection Lookup as <-;exact I.
 - vm_compute;reflexivity.
 - exact complete_test_parent_bounded.
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
Qed.
