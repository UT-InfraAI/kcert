(** A finite worker entry retains attribution freshness for the original operands. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
From Kcert.Analyses Require Import admission.PairedPurePrefixAdmission execution.RuntimeResultReadFrames.
From Kcert.Framework Require Import SourceApi SourceFamily.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotContextInitialization OriginalParallelSyntax OriginalParallelLocalChecks OriginalParallelCandidate ParallelPhaseCandidate OriginalParallelEntryFreshness CheckedParallelWorker.
Section WorkerEntry.
Context {product_cap:half_product_cap}.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Variable phase:checked_parallel_phase_candidate target session bound initialized lanes source.
Let site:=initialized_nested_site _ _ _ initialized.
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(phase_candidate_preparation _ _ _ _ _ _ phase)).
Record checked_parallel_worker_entry := {
 worker_entry_checked:checked_parallel_worker(product_cap:=product_cap)target session bound initialized lanes source phase;
 worker_entry_attributions:checked_parallel_entry_attributions(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)(parallel_source_readset site)declarations
}.
Definition certify_parallel_worker_entry:option checked_parallel_worker_entry.
Proof.
 destruct(certify_parallel_worker(product_cap:=product_cap)target session bound initialized lanes source phase)as[worker|];[|exact None].
 destruct(certify_parallel_entry_attributions(parallel_original_root site)(parallel_original_row site)
 (parallel_original_row_setup site)(parallel_original_column site)(nested_dot_prefix _ _ _ _ site)(parallel_source_readset site)declarations)as[attributions|];[|exact None].
 exact(Some{|worker_entry_checked:=worker;worker_entry_attributions:=attributions|}).
Defined.
Theorem worker_entry_exact_attribution_disjointness:forall(entry:checked_parallel_worker_entry),
 result_ids_disjointb(paired_nested_entry_ids(parallel_original_root site)(parallel_original_row site)(parallel_original_row_setup site)
 (parallel_original_column site)(nested_dot_prefix _ _ _ _ site)(parallel_source_readset site))
 (map attribution_identity declarations)=true.
Proof. intros entry;exact(checked_parallel_entry_attribution_disjoint _ _ _ _ _ _ _(worker_entry_attributions entry)). Qed.
End WorkerEntry.
Definition original_parallel_worker_entry {product_cap:half_product_cap}target session bound initialized lanes source
 (entry:checked_original_parallel_entry(product_cap:=product_cap)target session bound initialized lanes source):
 checked_parallel_worker_entry(product_cap:=product_cap)target session bound initialized lanes source
 (original_parallel_phase_candidate target session bound initialized lanes source(original_entry_candidate _ _ _ _ _ _ entry)):=
 {|worker_entry_checked:=original_parallel_worker target session bound initialized lanes source(original_entry_candidate _ _ _ _ _ _ entry);
 worker_entry_attributions:=original_entry_attributions _ _ _ _ _ _ entry|}.
