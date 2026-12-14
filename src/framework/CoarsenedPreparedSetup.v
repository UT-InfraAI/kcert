(** Actual compiler initialization supplies all source setup entries. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier Trace Progress OperationalConfluence
 Invocation LaunchCoverage AttributedInvocation StaticAttributions NormalizedInvocation.
From Kcert.Analyses Require Import coalesce.CoalescedPoolInitialization coalesce.CoalescedPoolStepFacts prefix.PurePrefix admission.PoolSetupAdmission coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode.
From Kcert.Framework Require Import SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
Import ListNotations.

Theorem attributed_initial_bound_contexts:forall settings caps body contexts parameters values caller declarations instances initial,
 initialize_attributed_invocation settings caps body contexts parameters values caller declarations instances=Returned initial ->
 Forall(fun thread=>check_bound_launch_context(settings_limits settings)(settings_shape settings)
 (thread_context(collective_thread thread))=Returned tt)(collective_threads initial).
Proof.
 intros settings caps body contexts parameters values caller declarations instances initial Actual.
 destruct(attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Actual)as[_[_[_[_[arguments[participants[_[_[_ Launch]]]]]]]]].
 destruct(initialize_full_launch_origin _ _ _ _ _ _ Launch)as[Barriers[Settings Rest]].
 pose proof(initialize_barriers_valid _ _ _ _ _ _ Barriers)as[[Limits[Valid[Pool Owners]]]Other].
 unfold project_collective in Pool;cbn[machine_threads machine_settings]in Pool;rewrite Settings in Pool.
 unfold pool_bound in Pool;rewrite Forall_map in Pool;apply Forall_impl with(P:=fun t=>context_launch(thread_context(collective_thread t))=settings_shape settings /\
 launch_context_valid(settings_limits settings)(thread_context(collective_thread t)));[|exact Pool].
 intros thread[Shape Context];apply coalesced_valid_bound_context;assumption.
Qed.

Theorem attributed_initial_setup_entries:forall settings caps prefix following contexts parameters values caller declarations instances initial,
 initialize_attributed_invocation settings caps(fold_right RegionDo following prefix)contexts parameters values caller declarations instances=Returned initial ->
 Forall(pure_pool_setup_entry settings prefix following)(collective_threads initial).
Proof.
 intros settings caps prefix following contexts parameters values caller declarations instances initial Actual.
 pose proof(attributed_initial_bound_contexts _ _ _ _ _ _ _ _ _ _ Actual)as Contexts.
 apply Forall_forall;intros thread Member.
 pose proof(proj1(Forall_forall _ _)Contexts thread Member)as Context.
 destruct(coalesced_attributed_thread_entry _ _ _ _ _ _ _ _ _ _ _ Actual Member)as[arguments[_[_[Control[Waiting Generation]]]]].
 exists(thread_context(collective_thread thread)),0%N,ReturnExit,[],(coalesced_entry_environment thread),FinishThread.
 split;[|exact Context];destruct thread as[[physical state]generation wait];destruct state;cbn in Control,Waiting,Generation|-*;try discriminate;inversion Control;subst;reflexivity.
Qed.

Theorem coarsened_prepared_source_setup:forall target source selector shape
 (before:owned_source_preparation target source selector shape)factor
 (preparation:checked_coarsened_owned_preparation target source selector shape before factor)
 input invocation(certificate:operational_source_certificate(prepared_initial invocation)),
 owned_source_prepare _ _ _ _ before input=Returned invocation ->
 let phase:=checked_source_phase _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation)in
 let following:=fold_right RegionDo(RegionDo(BarrierInstruction(coarsened_phase_barrier phase)[])(coarsened_phase_after phase))(coarsened_phase_before phase)in
 exists staged schedule,
 Forall2(pure_pool_setup_pair(collective_settings(prepared_initial invocation))(coarsened_phase_setup phase)following)
 (collective_threads(prepared_initial invocation))staged /\
 run_trace schedule(prepared_initial invocation)=Returned
 (with_collective(prepared_initial invocation)staged(collective_memory(prepared_initial invocation))(collective_publications(prepared_initial invocation)),[]) /\
 reachable_collective(prepared_initial invocation)
 (with_collective(prepared_initial invocation)staged(collective_memory(prepared_initial invocation))(collective_publications(prepared_initial invocation))).
Proof.
 intros target source selector shape before factor preparation input invocation certificate Prepared phase following.
 destruct(owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared)as[Finite[Global Actual]].
 unfold initialize_owned_candidate,initialize_owned_invocation in Actual.
 fold(owned_preparation_kernel target source selector shape before)in Actual.
 pose proof(coarsened_preparation_original_body _ _ _ _ _ _ preparation)as Body.
 change(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ before))=
 fold_right RegionDo following(coarsened_phase_setup phase))in Body.
 rewrite Body in Actual.
 assert(Settings:collective_settings(prepared_initial invocation)=baseline_settings target shape).
 { exact(proj1(proj2(attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Actual))). }
 eapply admitted_complete_pool_setup;[exact certificate|apply ReachInitial| |].
 - destruct(coarsened_phase_plan_facts _ _ _ _ _ _(checked_source_phase_plan _ _ _ _ _ _(cop_phase _ _ _ _ _ _ preparation)))as[_[_[Prefix _]]].
   apply forallb_forall;intros instruction Member;apply forallb_forall with(x:=instruction)in Prefix;[|exact Member].
   destruct instruction;cbn[CoarsenedPrefixTransport.coarsened_prefix_instruction_checkb PurePrefixCorrespondence.bounded_scalar_prefix_instructionb]in Prefix;
   try discriminate;try reflexivity;first[destruct operands;discriminate||reflexivity|apply Bool.andb_true_iff in Prefix as[Prefix _];exact Prefix].
 - rewrite Settings;eapply attributed_initial_setup_entries;exact Actual.
Qed.
