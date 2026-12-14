(** The shared local fusion law uses source admission and caller input frames. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace Progress.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import fusion.FusedSourceDecode fusion.FusedPhaseProgram fusion.FusedSetupLayout fusion.FusedSetupFrames readonly.ReadonlyObservedPaths readonly.ReadonlyRegion base.BoundedEnvironment execution.BoundedStructured prefix.InferredPrefixTrail scheduling.ScopedObservedPaths scheduling.WorkgroupScopedThread scheduling.WorkgroupMemoryContext scheduling.ThreadFragmentContext readonly.ReadonlyFixedViews execution.RuntimeResultReadFrames prefix.StructuredPrefixThreads collective.ObservedPrefixCollective readonly.ReadonlyViewInference execution.InferredReadWriteFrames memory.InferredWriteOrigins execution.IterationControl collective.CollectiveStructuredFrame execution.StructuredBindingFrame collective.CollectivePostReplay prefix.PendingPrefixInitialization admission.MappedCollectiveAdmission.
From Kcert.Analyses Require Import fusion.FusedReplaceableJoint fusion.FusedPrefixMembers fusion.FusedPrefixInputFrame prefix.MatchedPrefixInitialization.
From Kcert.Analyses Require Import execution.StructuredInstructionChain.
Import ListNotations.
Definition fusion_source_prefix_instructions phase:=fusion_source_truth(fusion_phase_truth phase)::fusion_phase_prefix phase.
Definition fusion_candidate_prefix_instructions bound phase:=[fusion_source_truth(fusion_phase_truth phase);fusion_phase_private_prefix bound phase].
Definition fusion_prefix_entry_environment parameters values bound env:=
 parameter_environment parameters values env /\ fusion_environment_bounded bound env.
Definition fusion_joint_candidate_prefix_instructions bound phase joint:=
 [fusion_source_truth(fusion_phase_truth phase);fusion_prefix_with_joint bound phase joint].
(** A replacement joint reproduces every completed fused-joint result in a checked context. *)
Definition fusion_joint_replays bound phase joint:=forall iw cfg context,check_execution_context iw context=Returned tt->
 forall setup_fuel old_fuel original prepared after state,
 fusion_environment_bounded bound original->
 completed_instruction_chain setup_fuel iw cfg context(fusion_phase_setup bound phase)original state prepared state->
 lookup_scalar prepared(fusion_ids_truth(fusion_phase_ids bound phase))=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context old_fuel(eval_region_in_context old_fuel iw cfg context)
 (fusion_joint_instruction bound phase)prepared state=Returned(after,state)->
 exists candidate_fuel,eval_instruction_in_context iw cfg context candidate_fuel(eval_region_in_context candidate_fuel iw cfg context)
 joint prepared state=Returned(after,state).

Section Local.
Variable bound:nat.
Variable phase:fusion_source_phase.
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

Section Joint.
Variable joint:structured_instruction.
Hypothesis ReadJoint:readonly_instructionb joint=true.
Hypothesis Replays:fusion_joint_replays bound phase joint.

Theorem admitted_fusion_prefix_adapter_with_joint:forall state context env index fuel final,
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
 (prefix_initial_control(local_prefix_plan(settings_limits settings)(fusion_joint_candidate_prefix_instructions bound phase joint)context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)(fusion_joint_candidate_prefix_instructions bound phase joint)context env local))final candidate_events.
Proof.
 intros state context env index fuel final Reach StateSettings Context[Env Bounded]Selected Execute.
 assert(Checked:check_execution_context(launch_index_width(settings_limits settings))(PhysicalContext(settings_limits settings)context)=Returned tt).
 { eapply bound_context_execution;exact Context. }
 destruct(completed_fusion_prefix_members _ _ _ _ _ _ _ _ _ Checked Bounded(fsl_old_truth _ _ Layout)Execute)
 as[seed_fuel[first_fuel[second_fuel[parent[middle[Seed[Truth[ParentBound[First Second]]]]]]]]].
 destruct(completed_readonly_instruction_events seed_fuel (launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)(fusion_source_truth(fusion_phase_truth phase))env(collective_memory state)parent Checked eq_refl Seed)
 as[seed_events[SeedWrites SeedPath]].
 assert(ParentParameters:parameter_environment parameters values parent).
 { eapply parameter_environment_preserved;[eapply structured_instruction_preserves_existing;exact Seed|exact Env]. }
 pose proof(actual_instruction_thread_execution first_fuel _ _ _ ReturnExit[]
 (fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_first phase))
 (RegionDo(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))
 (RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase)))parent(collective_memory state)FinishThread parent middle Checked First)as FirstExecution.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ FirstExecution)as[first_events FirstPath].
 assert(Partial:observed_thread_path(launch_index_width(settings_limits settings))(settings_memory settings)
 (PhysicalContext(settings_limits settings)context)
 (ThreadRunning ReturnExit[](fusion_phase_source_region phase)env FinishThread)(collective_memory state)
 (ThreadRunning ReturnExit[](RegionDo(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))
 (RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase)))parent FinishThread)middle(seed_events++first_events)).
 { unfold fusion_phase_source_region;cbn[fusion_phase_prefix fold_right];eapply observed_path_append;[apply SeedPath|exact FirstPath]. }
 assert(At:nth_error(collective_threads state)index=Some(nonwaiting_thread context 0
 (ThreadRunning ReturnExit[](fusion_phase_source_region phase)env FinishThread))).
 { exact Selected. }
 destruct(observed_ordinary_prefix_collective settings(collective_capabilities state)context 0 _ _ _ _ _ Partial Context state index
 StateSettings eq_refl eq_refl At)as[schedule Run].
 pose(cut:=nonwaiting_update state index context 0
 (ThreadRunning ReturnExit[](RegionDo(fusion_member_instruction(fusion_phase_truth phase)(fusion_phase_second phase))
 (RegionDo(BarrierInstruction(fusion_phase_barrier phase)[])(fusion_phase_after phase)))parent FinishThread)middle).
 assert(CutReach:reachable_collective initial cut).
 { eapply run_trace_reachable;[exact Reach|exact Run]. }
 assert(Inputs:fixed_views_memory_agree views parent middle(collective_memory state)).
 { change(fixed_views_memory_agree views parent(collective_memory cut)(collective_memory state)).
   eapply fusion_reachable_input_agreement with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
   (owned:=owned)(root:=fusion_phase_source_region phase)(origin:=origin)(initial:=initial);
   [rewrite Settings;exact Contract|exact Parameters|exact ParentParameters|exact Direct|exact Separate|exact Writes|exact Frames|exact Caller|exact CutReach|exact Reach]. }
 destruct(completed_fusion_source_prefix_with_joint bound phase first_fuel second_fuel _ _ _ parent(collective_memory state)middle final views
 joint ReadJoint(Replays _ _ _ Checked)
 Program Layout FirstCheck SecondCheck FirstBound SecondBound FirstScoped SecondScoped Fixed Unchanged Inputs Checked
 ltac:(eapply fusion_reachable_nonprivate;[exact Nonprivate|exact Reach])Truth ParentBound First Second)
 as[source_events[candidate_events[Same[Source Candidate]]]].
 exists parent,(seed_events++source_events),(seed_events++candidate_events);split.
 - rewrite !CompleteFusedPrefix.write_trail_append,SeedWrites;cbn;symmetry;exact Same.
 - split.
   + cbn[local_prefix_plan prefix_initial_control prefix_terminal_control fusion_source_prefix_instructions fold_right].
     eapply observed_path_append;[apply SeedPath|apply Source].
   + cbn[local_prefix_plan prefix_initial_control prefix_terminal_control fusion_joint_candidate_prefix_instructions fold_right].
     eapply observed_path_append;[apply SeedPath|apply Candidate].
Qed.
End Joint.

Theorem admitted_fusion_prefix_adapter:forall state context env index fuel final,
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
 (prefix_initial_control(local_prefix_plan(settings_limits settings)(fusion_candidate_prefix_instructions bound phase)context env local))(collective_memory state)
 (prefix_terminal_control(local_prefix_plan(settings_limits settings)(fusion_candidate_prefix_instructions bound phase)context env local))final candidate_events.
Proof.
 assert(Read:readonly_instructionb(fusion_joint_instruction bound phase)=true).
 { pose proof FirstCheck as FirstFacts;pose proof SecondCheck as SecondFacts.
   unfold fusion_member_checkb in FirstFacts,SecondFacts;repeat rewrite Bool.andb_true_iff in FirstFacts,SecondFacts.
   apply fusion_joint_instruction_readonly;tauto. }
 exact(admitted_fusion_prefix_adapter_with_joint(fusion_joint_instruction bound phase)Read
 (fun _ _ _ _ _ old_fuel _ _ _ _ _ _ _ Joint=>ex_intro _ old_fuel Joint)).
Qed.
End Local.
