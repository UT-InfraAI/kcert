(** Actual setup and source parent facts determine the worker's initial carry,
    true bookkeeping value, group limit, and stride. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments NormalizedInvocation LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.mapping Require Import SerialOutputFoldForm SerialRectangularForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.correspondence Require Import ObservedParentBindings.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Analyses.correspondence Require Import OriginalSourceControls.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceParents IndependentCarrySourceColumns IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryWorkerControls.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualInitial.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let groups:=carry_decoded_groups _ (carry_site_column _ _ _ _ _ site)(carry_site_full_tiles _ _ _ _ _ site).

Theorem actual_independent_source_parent_seed:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry local fuel remaining parent final,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 parent(carry_column_seed column)=Some source_half_dot_zero.
Proof.
 intros input focus row column_entry local fuel remaining parent final Row Column Bound Prefix.
 eapply independent_source_root_binding_at_parent;[exact Row|exact Column|exact Bound|exact Prefix|].
 eapply source_half_dot_zero_prefix_provenance;[apply root_half_dot_zero_sound;exact(independent_names_seed _ _ _ _ _ _ _ _ names)|
   exact(independent_source_prefix _ _ _ _ _ _ _ focus)].
Qed.

Theorem actual_independent_worker_initial_values:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry local fuel remaining parent final
 context base origin setup,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 environments_agree_on(map fst facts)parent setup->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context context)base
   (independent_front_facts _ _ _ _ _ _ _ front)setup->
 eval_pure_prefix(source_contract_index target)context(protocol_setup syntax)origin=Returned setup->
 lookup_bindings setup[protocol_partial_initial syntax;protocol_validity_initial syntax]=
   Returned[source_half_dot_zero;ScalarBinding(Bits(Integer W1)1)]/\
 setup(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index groups))/\
 setup(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(carry_site_lanes _ _ _ _ _ site)))).
Proof.
 intros input focus row column_entry local fuel remaining parent final context base origin setup
 Row Column Bound Prefix Agree WorkerModels Actual.
 destruct(actual_complete_independent_worker_controls target session bound rows columns site source candidate context origin setup Actual)
   as[Induction[Carry[Bookkeeping[Seed[Upper Valid]]]]].
 change(protocol_partial_initial syntax=carry_column_seed column)in Seed.
 change(setup(protocol_validity_initial syntax)=Some(ScalarBinding(Bits(Integer W1)1)))in Valid.
 pose proof(actual_independent_source_parent_seed input focus row column_entry local fuel remaining parent final Row Column Bound Prefix)as SourceSeed.
 pose proof(independent_source_reached_parent_model target session bound rows columns site input focus row column_entry local
   fuel parent final remaining Row Column Bound Prefix)as SourceModels.
 assert(WorkerSeed:setup(protocol_partial_initial syntax)=Some source_half_dot_zero).
 { rewrite Seed;eapply actual_admitted_parent_binding_agrees;[exact SourceModels|exact Agree|exact SourceSeed]. }
 assert(Stride:setup(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(carry_site_lanes _ _ _ _ _ site))))).
 { specialize(WorkerModels(protocol_stride_id syntax)).
   pose proof(independent_candidate_stride _ _ _ _ _ _ _ candidate)as StrideFact.
   change(admission_lookup(independent_front_facts _ _ _ _ _ _ _ front)(protocol_stride_id syntax)=Some(AdmissionIndex(Z.of_nat(carry_site_lanes _ _ _ _ _ site))(Z.of_nat(carry_site_lanes _ _ _ _ _ site)+1)))in StrideFact.
   rewrite StrideFact in WorkerModels.
   destruct WorkerModels as[binding[Known[bits[Same[Wellformed Range]]]]].
   assert(bits=Z.of_nat(carry_site_lanes _ _ _ _ _ site))by lia;subst bits binding;exact Known. }
 split.
 - cbn[lookup_bindings];rewrite WorkerSeed,Valid;reflexivity.
 - split;[exact Upper|exact Stride].
Qed.
End ActualInitial.

End OutputProfile.
