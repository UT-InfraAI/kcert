(** The shared local fusion law uses source admission and caller input frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedSetupFrames readonly.ReadonlyObservedPaths readonly.ReadonlyRegion base.BoundedEnvironment execution.BoundedStructured prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames prefix.StructuredPrefixThreads collective.ObservedPrefixCollective readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.CollectiveStructuredFrame execution.StructuredBindingFrame collective.CollectivePostReplay prefix.PendingPrefixInitialization admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import fusion.FusedCompleteSourcePrefix fusion.FusedPrefixMembers fusion.FusedPrefixInputFrame prefix.MatchedPrefixInitialization.
Import ListNotations.
From Kcert.Analyses Require Import fusion.FusedAdmittedPrefix.
From Kcert.Analyses Require Import fusion.FusedReplaceableJoint.
From Kcert.Forms.fuse_readonly_flat_members Require Import FlatFusionJoint.

Definition flat_fusion_candidate_prefix_instructions bound phase(plan:checked_flat_fusion_joint bound phase):=
 [fusion_source_truth(fusion_phase_truth phase);fusion_prefix_with_joint bound phase(flat_fusion_joint _ _ plan)].
Definition flat_fusion_phase_candidate_region bound phase(plan:checked_flat_fusion_joint bound phase):=
 fold_right RegionDo(RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase))
 (flat_fusion_candidate_prefix_instructions bound phase plan).
Section Local.
Variable bound:nat.
Variable phase:fusion_source_phase.
Variable plan:checked_flat_fusion_joint bound phase.
Variable parameters:list(nat*runtime_type).
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list allocation_entry.
Variable owned views:list nat.
Variable origin:runtime_environment.
Variable initial:barrier_state.
Variable settings:interleaving_settings.
Hypothesis Settings:collective_settings initial=settings.
Hypothesis Contract:input_contract_valid(launch_index_width(settings_limits settings))(settings_memory settings)(map snd parameters)schema values entries.
Hypothesis Parameters:parameter_environment parameters values origin.
Hypothesis Direct:direct_read_view_parametersb parameters views=true.
Hypothesis Separate:inferred_read_write_separationb parameters schema views(inferred_parameter_write_ids parameters(fusion_phase_source_region phase))=true.
Hypothesis Writes:inferred_write_origin_checkb parameters owned(fusion_phase_source_region phase)=true.
Hypothesis Frames:collective_structured_frame(fusion_phase_source_region phase)(inferred_write_environment parameters values owned)initial.
Hypothesis Caller:caller_allocations_present entries(collective_memory initial).
Hypothesis Nonprivate:memory_nonprivate_domains(collective_memory initial).
Hypothesis Program:fusion_phase_program_checkb bound phase=true.
Hypothesis Layout:fusion_setup_layout_facts bound phase.
Hypothesis FirstCheck:fusion_member_checkb bound(fusion_phase_first phase)=true.
Hypothesis SecondCheck:fusion_member_checkb bound(fusion_phase_second phase)=true.
Hypothesis FirstBound:bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase)).
Hypothesis SecondBound:bounded_structured_instruction bound(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase)).
Hypothesis FirstScoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_first phase))=true.
Hypothesis SecondScoped:workgroup_scoped_checkb bound(seq 0 bound)(fusion_member_suffix(fusion_phase_second phase))=true.
Hypothesis Fixed:fixed_views_instructionb views(fusion_member_loop(fusion_phase_second phase))=true.
Hypothesis Unchanged:result_ids_disjointb views(runtime_prefix_result_ids(fusion_member_setup(fusion_phase_second phase)))=true.

Theorem admitted_flat_fusion_prefix_adapter:forall state context env index fuel final,
 reachable_collective initial state->collective_settings state=settings->
 check_bound_launch_context(settings_limits settings)(settings_shape settings)context=Returned tt->
 fusion_prefix_entry_environment parameters values bound env->
 nth_error(collective_threads state)index=Some(source_prefix_thread(fusion_source_prefix_instructions phase)
 (fusion_phase_barrier phase)(fusion_phase_after phase)context env)->
 eval_region_in_context fuel(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)ReturnExit[]
 (fold_right RegionDo(RegionEnd ReturnExit[])(fusion_source_prefix_instructions phase))env(collective_memory state)=Returned([],final)->
 exists local source_events candidate_events,
 write_trail candidate_events=write_trail source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)(fusion_source_prefix_instructions phase)context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)(fusion_source_prefix_instructions phase)context env local))final source_events /\
 observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (prefix_initial_control(local_prefix_plan(settings_limits settings)(flat_fusion_candidate_prefix_instructions bound phase plan)context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)(flat_fusion_candidate_prefix_instructions bound phase plan)context env local))final candidate_events.
Proof.
 eapply admitted_fusion_prefix_adapter_with_joint with(joint:=flat_fusion_joint _ _ plan);try eassumption.
 - exact(flat_fusion_joint_readonly _ _ plan).
 - intros iw cfg context Checked setup_fuel old_fuel original prepared after memory NewBound NewSetup NewTruth NewActual.
   eapply flat_fusion_joint_from_completed_setup;[exact Checked|exact NewBound|exact NewSetup|exact NewTruth|exact NewActual].
Qed.
End Local.
