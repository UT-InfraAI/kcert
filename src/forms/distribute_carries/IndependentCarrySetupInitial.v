(** The copied source zero literal is present in the actual complete worker
    setup. No source-result comparison is needed to recover this seed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixHistory.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceColumns IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarrySetupOrigin IndependentCarryWorkerControls.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SetupInitial.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let groups:=carry_decoded_groups _ (carry_site_column _ _ _ _ _ site)(carry_site_full_tiles _ _ _ _ _ site).

Theorem actual_independent_setup_seed:forall context origin setup,
 check_execution_context(source_contract_index target)context=Returned tt->
 eval_pure_prefix(source_contract_index target)context(protocol_setup syntax)origin=Returned setup->
 setup(carry_column_seed column)=Some source_half_dot_zero.
Proof.
 intros context origin setup Context Actual.
 pose proof(independent_candidate_setup_origin _ _ _ _ _ _ _ front)as Origin.
 change(protocol_setup syntax=independent_candidate_parent target session bound rows columns site++
   skipn(length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax))in Origin.
 assert(Member:In(FloatingInstruction(carry_column_seed column)(FloatConstant Binary32 0)[])(protocol_setup syntax)).
 { rewrite Origin;apply in_or_app;left.
   unfold independent_candidate_parent,canonical_parallel_parent_prefix;apply in_or_app;left.
   apply root_half_dot_zero_sound;exact(independent_names_seed _ _ _ _ _ _ _ _ names). }
 pose proof(pure_prefix_history_actual_prefix(protocol_setup syntax)(source_contract_index target)(source_contract_memory target)
   context origin setup(fun _=>None)0(protocol_setup_pure_checked _ _ _ _ _ _(readonly_phase_protocol _ _ _ _ phase))Context Actual)as Prefix.
 eapply source_half_dot_zero_prefix_provenance;[exact Member|exact Prefix].
Qed.

Theorem actual_independent_setup_initial_values:forall context base origin setup,
 check_execution_context(source_contract_index target)context=Returned tt->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context context)base
   (independent_front_facts _ _ _ _ _ _ _ front)setup->
 eval_pure_prefix(source_contract_index target)context(protocol_setup syntax)origin=Returned setup->
 lookup_bindings setup[protocol_partial_initial syntax;protocol_validity_initial syntax]=
   Returned[source_half_dot_zero;ScalarBinding(Bits(Integer W1)1)]/\
 setup(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index groups))/\
 setup(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(carry_site_lanes _ _ _ _ _ site)))).
Proof.
 intros context base origin setup Context Models Actual.
 destruct(actual_complete_independent_worker_controls target session bound rows columns site source candidate context origin setup Actual)
   as[Induction[Carry[Bookkeeping[Seed[Upper Valid]]]]].
 change(protocol_partial_initial syntax=carry_column_seed column)in Seed.
 change(setup(protocol_validity_initial syntax)=Some(ScalarBinding(Bits(Integer W1)1)))in Valid.
 pose proof(actual_independent_setup_seed context origin setup Context Actual)as SourceSeed.
 rewrite <-Seed in SourceSeed.
 assert(Stride:setup(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(carry_site_lanes _ _ _ _ _ site))))).
 { specialize(Models(protocol_stride_id syntax)).
   pose proof(independent_candidate_stride _ _ _ _ _ _ _ candidate)as StrideFact.
   change(admission_lookup(independent_front_facts _ _ _ _ _ _ _ front)(protocol_stride_id syntax)=Some(AdmissionIndex(Z.of_nat(carry_site_lanes _ _ _ _ _ site))(Z.of_nat(carry_site_lanes _ _ _ _ _ site)+1)))in StrideFact.
   rewrite StrideFact in Models;destruct Models as[binding[Known[bits[Same[Wellformed Range]]]]].
   assert(bits=Z.of_nat(carry_site_lanes _ _ _ _ _ site))by lia;subst bits binding;exact Known. }
 split;[cbn[lookup_bindings];rewrite SourceSeed,Valid;reflexivity|split;[exact Upper|exact Stride]].
Qed.
End SetupInitial.

End OutputProfile.
