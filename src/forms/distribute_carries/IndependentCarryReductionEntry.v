(** Check the reduction's sparse entry partition against the actual tail
    facts and admitted leader guard. The leader's 32 real loads supply the
    carry bindings; shared names must come from the original parent. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Forms.distribute_carries Require Import CheckedCarryEntry.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix.
From Kcert.Analyses.correspondence Require Import OwnedPostDispatch CanonicalPostFactory.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import CarryEntryBindings IndependentCarryPublicationReads.
From Kcert.Framework Require Import SourceApi.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryTailObserver IndependentCarryReduction.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma independent_equal_lookups_pairwise:forall ids source worker values,
 lookup_bindings source ids=Returned values->lookup_bindings worker ids=Returned values->
 Forall(fun pair=>source(fst pair)=worker(snd pair))(map(fun id=>(id,id))ids).
Proof.
 induction ids as[|id following IH];intros source worker values Source Worker;[constructor|].
 cbn[lookup_bindings]in Source,Worker.
 destruct(source id)as[first|]eqn:First;[|discriminate].
 destruct(worker id)as[second|]eqn:Second;[|discriminate].
 destruct(lookup_bindings source following)as[left|reason| |reason|reason]eqn:Left;
 cbn[bind_execution]in Source;try discriminate.
 destruct(lookup_bindings worker following)as[right|reason| |reason|reason]eqn:Right;
 cbn[bind_execution]in Worker;try discriminate.
 injection Source as <-;injection Worker as Same Rest;subst second right.
 constructor;[cbn;congruence|eapply IH;[exact Left|exact Right]].
Qed.

Section ReductionEntry.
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
Let reduction:=independent_front_reduction _ _ _ _ _ _ _ front.
Let ids:=independent_candidate_final_ids target session bound rows columns site.
Definition independent_leader_partial_reads:=independent_partial_read_program(protocol_partial_view_id syntax)
 (protocol_partial_view_id syntax+64)%nat 0 ids.
Definition independent_reduction_source_facts:=contextual_prefix_facts _ _ _ _
 (independent_tail_prefix _ _ _ _ _ _ _(independent_names_tail _ _ _ _ _ _ _ _ names)).
Definition independent_reduction_worker_facts:=contextual_prefix_facts _ _ _ _
 (postrelease_prefix_certificate _ _ _ _(canonical_dispatch _ _ _ _ _ _ _(readonly_phase_post _ _ _ _ phase))).
Definition independent_reduction_computed:=map(fun id=>(id,id))ids.
Let observations:=independent_parent_observations target session bound rows columns site.
Record checked_independent_reduction_entry:={
 independent_reduction_partition:checked_carry_entry(inferred_scoped_support(independent_reduction_fragment reduction))(fun id=>id)
   independent_reduction_source_facts independent_reduction_worker_facts[][][]independent_leader_partial_reads independent_reduction_computed;
 independent_reduction_shared_parent:forallb(fun id=>entry_identity_memberb id observations)
   (carry_entry_shared _ _ _ _ _ _ _ _ _ independent_reduction_partition)=true
}.
Definition certify_independent_reduction_entry:option checked_independent_reduction_entry.
Proof.
 destruct(certify_carry_entry(inferred_scoped_support(independent_reduction_fragment reduction))(fun id=>id)
   independent_reduction_source_facts independent_reduction_worker_facts[][][]independent_leader_partial_reads independent_reduction_computed)
   as[Entry|];[|exact None].
 destruct(forallb(fun id=>entry_identity_memberb id observations)(carry_entry_shared _ _ _ _ _ _ _ _ _ Entry))eqn:Shared;[|exact None].
 exact(Some{|independent_reduction_partition:=Entry;independent_reduction_shared_parent:=Shared|}).
Defined.

Theorem actual_independent_loaded_reduction_entry:forall(checked:checked_independent_reduction_entry)
 iw cfg source_context worker_context source_base worker_base source_parent worker_parent(source_memory:byte_memory)worker_memory
 worker_fuel worker_remaining worker_after worker_final values,
 admission_environment_models iw cfg(execution_access_context source_context)source_base independent_reduction_source_facts source_parent->
 admission_environment_models iw cfg(execution_access_context worker_context)worker_base independent_reduction_worker_facts worker_parent->
 environments_agree_on observations source_parent worker_parent->
 lookup_bindings source_parent ids=Returned values->lookup_bindings worker_after ids=Returned values->
 eval_instruction_prefix worker_fuel iw cfg worker_context independent_leader_partial_reads worker_parent worker_memory=
   Returned(worker_remaining,(worker_after,worker_final))->
 scoped_renamed_environment(fun id=>In id(inferred_scoped_support(independent_reduction_fragment reduction)))(fun id=>id)source_parent worker_after.
Proof.
 intros checked iw cfg source_context worker_context source_base worker_base source_parent worker_parent source_memory worker_memory
 worker_fuel worker_remaining worker_after worker_final values SourceModel WorkerModel Shared SourceValues WorkerValues Reads.
 eapply(checked_actual_carry_entry _ _ _ _ _ _ _ _ _(independent_reduction_partition checked)
   iw cfg source_context worker_context source_base worker_base source_parent worker_parent[][]source_parent worker_parent
   source_parent worker_after 0 worker_fuel 0 worker_remaining source_memory worker_memory source_memory worker_final);
 [exact SourceModel|exact WorkerModel| |reflexivity|reflexivity|reflexivity|exact Reads|].
 - intros id Member;apply Shared.
   pose proof(independent_reduction_shared_parent checked)as Provenance.
   apply forallb_forall with(x:=id)in Provenance;[|exact Member].
   eapply entry_identity_memberb_sound;exact Provenance.
 - eapply independent_equal_lookups_pairwise;[exact SourceValues|exact WorkerValues].
Qed.
End ReductionEntry.

End OutputProfile.
