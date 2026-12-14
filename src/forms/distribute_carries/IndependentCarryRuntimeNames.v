(** Source-derived names needed by the complete worker comparison. These
    checks establish freshness and shared-name provenance for every full and
    tail component. They do not accept an execution-equivalence witness. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR SequenceAdmission NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import StaticAttributions SerialInvocation.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.admission Require Import PairedPurePrefixAdmission.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Analyses.contextual Require Import ContextualValuePrefix ContextualAdmission.
From Kcert.Analyses.correspondence Require Import CanonicalPostSyntax.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarryCandidateCoordinates IndependentCarryCandidate IndependentCarryParentNames IndependentCarrySourceColumns IndependentCarryTailObserver.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section RuntimeNames.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let worker_facts:=independent_front_facts _ _ _ _ _ _ _ front.
Let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site).
Let root:=independent_candidate_root target session bound rows columns site.
Let row:=independent_candidate_row target session bound rows columns site.
Let setup:=independent_candidate_row_setup target session bound rows columns site.
Let col:=independent_candidate_column target session bound rows columns site.
Let prefix:=independent_candidate_prefix target session bound rows columns site.
Let facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Definition independent_parent_observations:=map fst facts.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _(carry_site_column _ _ _ _ _ site)).
Let tail_count:=List.length tail_ids.
Let tail_body:=fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column).
Let tail_facts:=independent_candidate_tail_facts _ _ _ _ _ _ _ candidate.
Let views:=independent_candidate_input_views target session.
Let extra:=skipn(List.length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax).
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)).

Record checked_independent_runtime_names:={
 independent_names_seed:independent_source_seedb target session bound rows columns site=true;
 independent_names_full_instruction:contextual_instruction_admission(source_contract_index target)(launch_context_scope serial_launch_shape)
   facts(carry_column_instruction column);
 independent_names_full_facts:contextual_instruction_next _ _ _ _ independent_names_full_instruction=tail_facts;
 independent_names_tail:checked_independent_tail_observer target session bound rows columns site tail_facts;
 independent_names_full:checked_independent_parent_family bound views root(carry_column_loop_body column)
   (carry_column_induction column)(carry_column_arguments column)(protocol_local_body syntax)roles facts worker_facts
   (carry_column_induction column::carry_column_arguments column)independent_parent_observations(carry_site_lanes _ _ _ _ _ site);
 independent_names_static_tail:checked_independent_parent_family bound views root tail_body
   (carry_column_upper column)(firstn tail_count(carry_column_results column))(protocol_local_body syntax)roles tail_facts worker_facts
   []independent_parent_observations tail_count;
 independent_names_attributed:result_ids_disjointb(paired_nested_entry_ids root row setup col prefix independent_parent_observations)
   (map attribution_identity declarations)=true;
 independent_names_extra:result_ids_disjointb independent_parent_observations(runtime_prefix_result_ids extra)=true;
 independent_names_tid:result_ids_disjointb[protocol_tid_id syntax]
   (runtime_prefix_result_ids(independent_capture_program _ _ _ _ _ _ _ front))=true
}.

Definition certify_independent_runtime_names:option checked_independent_runtime_names.
Proof.
 destruct(independent_source_seedb target session bound rows columns site)eqn:Seed;[|exact None].
 destruct(certify_contextual_value_instruction(source_contract_index target)serial_launch_shape facts(carry_column_instruction column))as[FullInstruction|];[|exact None].
 destruct(admission_facts_eq_dec(contextual_instruction_next _ _ _ _ FullInstruction)tail_facts)as[FullFacts|Different];[|exact None].
 destruct(certify_independent_tail_observer target session bound rows columns site tail_facts)as[Tail|];[|exact None].
 destruct(certify_independent_parent_family bound views root(carry_column_loop_body column)
   (carry_column_induction column)(carry_column_arguments column)(protocol_local_body syntax)roles facts worker_facts
   (carry_column_induction column::carry_column_arguments column)independent_parent_observations(carry_site_lanes _ _ _ _ _ site))as[Full|];[|exact None].
 destruct(certify_independent_parent_family bound views root tail_body
   (carry_column_upper column)(firstn tail_count(carry_column_results column))(protocol_local_body syntax)roles tail_facts worker_facts
   []independent_parent_observations tail_count)as[StaticTail|];[|exact None].
 destruct(result_ids_disjointb(paired_nested_entry_ids root row setup col prefix independent_parent_observations)
   (map attribution_identity declarations))eqn:Attributed;[|exact None].
 destruct(result_ids_disjointb independent_parent_observations(runtime_prefix_result_ids extra))eqn:Extra;[|exact None].
 destruct(result_ids_disjointb[protocol_tid_id syntax]
   (runtime_prefix_result_ids(independent_capture_program _ _ _ _ _ _ _ front)))eqn:Tid;[|exact None].
 exact(Some{|independent_names_seed:=Seed;independent_names_full_instruction:=FullInstruction;independent_names_full_facts:=FullFacts;
   independent_names_tail:=Tail;independent_names_full:=Full;
   independent_names_static_tail:=StaticTail;independent_names_attributed:=Attributed;independent_names_extra:=Extra;
   independent_names_tid:=Tid|}).
Defined.
End RuntimeNames.

End OutputProfile.
