(** The generated private program uses the complete-prefix execution laws.
    The source-derived joint evaluation and publications supply its path. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence AccessEvents.
From Kcert.Analyses Require Import prefix.PurePrefix fusion.FusedSourceDecode execution.StructuredInstructionChain readonly.ReadonlyRegion execution.ScopedPairedRegion execution.CheckedScopedPairedRegion execution.ScopedReadonlyLoopFusion execution.ScopedRegionChecks readonly.ReadonlyControlGuard scheduling.ThreadFragmentContext prefix.PendingPrefixInitialization prefix.InferredPrefixTrail prefix.CompleteFusedPrefix scheduling.GuardedObservedPaths.
From Kcert.Analyses Require Import fusion.FusedPhaseProgram.
Import ListNotations.
Lemma fusion_readonly_fold:forall instructions tail,
 forallb readonly_instructionb instructions=true->readonly_regionb tail=true->
 readonly_regionb(fold_right RegionDo tail instructions)=true.
Proof.
 induction instructions as[|head tail IH];intros final Read Last;[exact Last|].
 cbn[forallb]in Read;apply Bool.andb_true_iff in Read as[Head Tail].
 change(readonly_instructionb head&&readonly_regionb(fold_right RegionDo final tail)=true).
 rewrite Head,(IH _ Tail Last);reflexivity.
Qed.
Lemma fusion_pure_setup_readonly:forall instructions,
 forallb pure_prefix_instruction instructions=true->forallb readonly_instructionb instructions=true.
Proof.
 intros instructions Pure;apply forallb_forall;intros instruction Member.
 apply forallb_forall with(x:=instruction)in Pure;[|exact Member].
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;reflexivity.
Qed.
Lemma fusion_export_readonly:forall truth member exported,
 forallb pure_prefix_instruction(fusion_member_setup member)=true->
 readonly_instructionb(fusion_setup_export truth member exported)=true.
Proof.
 intros truth member exported Pure;unfold fusion_setup_export;cbn[readonly_instructionb];
 assert(Read:readonly_regionb(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids member))
 (fusion_member_setup member))=true).
 { apply fusion_readonly_fold;[apply fusion_pure_setup_readonly;exact Pure|reflexivity]. }
 rewrite Read;reflexivity.
Qed.
Lemma fusion_guard_instructions_readonly:forall pairs previous base,
 forallb readonly_instructionb(fst(index_control_guard_program previous base pairs))=true.
Proof.
 induction pairs as[|[first second]tail IH];intros previous base;[reflexivity|].
 cbn[index_control_guard_program].
 destruct(index_control_guard_program(S base)(S(S base))tail)as[following output]eqn:Program.
 specialize(IH(S base)(S(S base)));rewrite Program in IH;exact IH.
Qed.
Theorem checked_fusion_program_setup_readonly:forall bound phase,
 fusion_phase_program_checkb bound phase=true->
 readonly_regionb(fold_right RegionDo(RegionEnd YieldExit[])(fusion_phase_setup bound phase))=true.
Proof.
 intros bound phase Check;unfold fusion_phase_program_checkb in Check;repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[First Second]Joint]Left]Right].
 apply fusion_readonly_fold;[|reflexivity].
 unfold fusion_phase_setup;rewrite forallb_app;cbn[forallb readonly_instructionb fusion_source_truth].
 rewrite(fusion_export_readonly _ _ _ First),(fusion_export_readonly _ _ _ Second);cbn.
 reflexivity.
Qed.
Theorem checked_fusion_program_joint_readonly:forall bound phase,
 fusion_phase_program_checkb bound phase=true->readonly_instructionb(fusion_joint_instruction bound phase)=true.
Proof.
 intros bound phase Check;unfold fusion_phase_program_checkb in Check;repeat rewrite Bool.andb_true_iff in Check.
 destruct Check as[[[[First Second]Joint]Left]Right].
 unfold scoped_joint_loop_checksb,scoped_pair_checksb,scoped_application_checksb in Joint;
 repeat rewrite Bool.andb_true_iff in Joint;apply fusion_joint_instruction_readonly;tauto.
Qed.
Theorem generated_fusion_fast_observed:forall setup_fuel joint_fuel bound phase iw cfg context parent prepared local memory final trails,
 fusion_phase_program_checkb bound phase=true->
 check_execution_context iw context=Returned tt->lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain setup_fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context joint_fuel(eval_region_in_context joint_fuel iw cfg context)
 (fusion_joint_instruction bound phase)prepared memory=Returned(local,memory)->
 source_publication_sequence bound(fusion_phase_truth phase)iw cfg context local(fusion_phase_publications bound phase)memory final trails->
 exists events,write_trail events=initial_pending_publications trails/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_phase_private_prefix bound phase)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final events.
Proof.
 intros setup_fuel joint_fuel bound phase iw cfg context parent prepared local memory final trails Check Context Truth Setup Guard Joint Publications.
 unfold fusion_phase_private_prefix,fusion_phase_fast_region,fusion_phase_fallback.
 eapply completed_guarded_fused_prefix_events;[exact Context|exact Truth| |exact Setup|exact Guard| |exact Joint|exact Publications].
 - apply checked_fusion_program_setup_readonly;exact Check.
 - apply checked_fusion_program_joint_readonly;exact Check.
Qed.
Theorem generated_fusion_fallback_observed:forall fuel bound phase iw cfg context parent prepared memory final events,
 fusion_phase_program_checkb bound phase=true->
 check_execution_context iw context=Returned tt->lookup_scalar parent(fusion_phase_truth phase)=Returned(Bits(Integer W1)1%Z)->
 completed_instruction_chain fuel iw cfg context(fusion_phase_setup bound phase)parent memory prepared memory->
 lookup_scalar prepared(snd(fusion_phase_guard bound phase))=Returned(Bits(Integer W1)0%Z)->
 observed_thread_path iw cfg context(ThreadRunning YieldExit[](fusion_phase_fallback phase)prepared FinishThread)memory ThreadFinished final events->
 exists actual,write_trail actual=write_trail events/\forall expected types following rest,
 observed_thread_path iw cfg context
 (ThreadRunning expected types(RegionDo(fusion_phase_private_prefix bound phase)following)parent rest)memory
 (ThreadRunning expected types following parent rest)final actual.
Proof.
 intros fuel bound phase iw cfg context parent prepared memory final events Check Context Truth Setup Guard Fallback.
 unfold fusion_phase_private_prefix,fusion_phase_fast_region.
 eapply completed_guarded_fallback_events;[exact Context|exact Truth| |exact Setup|exact Guard| |exact Fallback].
 - apply checked_fusion_program_setup_readonly;exact Check.
 - unfold fusion_phase_fallback;apply fragment_void_root_fold;reflexivity.
Qed.
