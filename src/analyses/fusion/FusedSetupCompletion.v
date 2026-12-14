(** The complete generated setup gives typed captures and common controls. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedGeneratedSetup fusion.FusedControlTypes fusion.FusedSetupFrames execution.StructuredInstructionChain readonly.ReadonlyControlGuard readonly.ReadonlyGuardTotality prefix.PrefixExecution base.BoundedEnvironment.
Import ListNotations.
Theorem completed_fusion_guard_common : forall fuel bound phase iw cfg context parent memory prepared,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(Bits(Integer W1)1%Z)->
 Forall(equal_control_bindings prepared)(fusion_phase_control_pairs bound phase).
Proof.
 intros fuel bound phase iw cfg context parent memory prepared Context Chain Guard.
 assert(Checked:checked_index_guard_chain(fusion_phase_setup bound phase)
 (fusion_ids_truth(fusion_phase_ids bound phase))(snd(fusion_phase_guard bound phase))(fusion_phase_control_pairs bound phase)).
 { eapply generated_index_control_guard_checked;[apply surjective_pairing|].
   intros instruction Member;unfold fusion_phase_setup;apply in_or_app;right;exact Member. }
 exact(proj2(actual_index_guard_chain_equal _ _ _ _ Checked (fuel+length(fusion_phase_setup bound phase)) iw cfg context parent memory fuel prepared memory 1%Z
 (completed_instruction_chain_prefix _ _ _ _ _ _ _ _ _ Context Chain)Guard ltac:(discriminate))).
Qed.

Theorem completed_fusion_setup : forall bound phase first_fuel second_fuel iw cfg context parent first_memory second_memory memory first_local second_local,
 check_execution_context iw context=Returned tt->
 lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 fusion_environment_bounded bound parent->fusion_setup_layout_facts bound phase->
 forallb PurePrefix.pure_prefix_instruction(fusion_member_setup(fusion_phase_first phase))=true->
 forallb PurePrefix.pure_prefix_instruction(fusion_member_setup(fusion_phase_second phase))=true->
 completed_instruction_chain first_fuel iw cfg context(fusion_member_setup(fusion_phase_first phase))parent first_memory first_local first_memory->
 completed_instruction_chain second_fuel iw cfg context(fusion_member_setup(fusion_phase_second phase))parent second_memory second_local second_memory->
 Forall(fusion_canonical_control iw first_local)(fusion_member_controls(fusion_phase_first phase))->
 Forall(fusion_canonical_control iw second_local)(fusion_member_controls(fusion_phase_second phase))->
 exists fuel prepared first_static second_static selected,
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory/\
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_first phase))first_static=Returned first_local/\
 bind_runtime_values parent(fusion_member_capture_ids(fusion_phase_second phase))second_static=Returned second_local/\
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_first phase))first_static=true/\
 runtime_arguments_check iw(fusion_member_capture_types(fusion_phase_second phase))second_static=true/\
 lookup_bindings prepared(fusion_ids_first_exports(fusion_phase_ids bound phase))=Returned first_static/\
 lookup_bindings prepared(fusion_ids_second_exports(fusion_phase_ids bound phase))=Returned second_static/\
 environments_agree_below bound parent prepared/\
 (forall id,In id(fusion_reserved_ids bound phase)->prepared id=None)/\
 lookup_scalar prepared(fusion_ids_truth(fusion_phase_ids bound phase))=Returned(Bits(Integer W1)1%Z)/\
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(guard_boolean_bits selected).
Proof.
 intros bound phase first_fuel second_fuel iw cfg context parent first_memory second_memory memory first_local second_local
 Context Truth Bounded Layout FirstPure SecondPure First Second FirstControls SecondControls.
 destruct Layout;eapply generated_fusion_setup;eassumption.
Qed.
