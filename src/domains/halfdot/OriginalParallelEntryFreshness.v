(** Finite entry/readset framing retains every original live and absent SSA
    role, including the original loop upper, across owned scratch attachment. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.machine Require Import StaticAttributions.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement admission.PairedPurePrefixAdmission correspondence.OwnedOriginalEntryAgreement execution.RuntimeResultReadFrames.
From Kcert.Framework Require Import SourceApi SourceFamily.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotContextInitialization.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelLocalChecks.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelOwnedStage.
Import ListNotations.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_candidate := (checked_original_parallel_candidate (product_cap:=product_cap)).
Local Notation parallel_candidate_preparation := (parallel_candidate_preparation (product_cap:=product_cap)).
Local Notation prepare_original_parallel_candidate := (prepare_original_parallel_candidate (product_cap:=product_cap)).
Definition parallel_entry_attribution_disjointb root row setup column dot observed declarations:=
 result_ids_disjointb(paired_nested_entry_ids root row setup column dot observed)(map attribution_identity declarations).
Record checked_parallel_entry_attributions root row setup column dot observed declarations:={
 checked_parallel_entry_attribution_disjoint:parallel_entry_attribution_disjointb root row setup column dot observed declarations=true
}.
Definition certify_parallel_entry_attributions root row setup column dot observed declarations:
 option(checked_parallel_entry_attributions root row setup column dot observed declarations).
Proof.
 destruct(parallel_entry_attribution_disjointb root row setup column dot observed declarations)eqn:Checked;[|exact None].
 exact(Some{|checked_parallel_entry_attribution_disjoint:=Checked|}).
Defined.
Section OriginalEntry.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable initialized:compiled_halfdot_initialization target session bound.
Variable lanes:Z.
Variable source:normalized_module.
Let site:=initialized_nested_site _ _ _ initialized.
Let root:=parallel_original_root site.
Let row:=parallel_original_row site.
Let setup:=parallel_original_row_setup site.
Let column:=parallel_original_column site.
Let dot:=nested_dot_prefix _ _ _ _ site.
Let observed:=parallel_source_readset site.
Record checked_original_parallel_entry:={
 original_entry_candidate:checked_original_parallel_candidate target session bound initialized lanes source;
 original_entry_attributions:checked_parallel_entry_attributions root row setup column dot observed
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ original_entry_candidate)))
}.
Definition certify_original_parallel_entry(candidate:checked_original_parallel_candidate target session bound initialized lanes source):option checked_original_parallel_entry.
Proof.
 destruct(certify_parallel_entry_attributions root row setup column dot observed
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _ candidate))))as[checked|];[|exact None].
 exact(Some{|original_entry_candidate:=candidate;original_entry_attributions:=checked|}).
Defined.
Theorem original_entry_has_exact_attribution_disjointness:forall checked,
 result_ids_disjointb(paired_nested_entry_ids root row setup column dot observed)
 (map attribution_identity(decoded_function_attributions(owned_preparation_kernel _ _ _ _(parallel_candidate_preparation _ _ _ _ _ _(original_entry_candidate checked)))))=true.
Proof. intros;exact(checked_parallel_entry_attribution_disjoint _ _ _ _ _ _ _(original_entry_attributions checked)). Qed.
End OriginalEntry.
Definition prepare_original_parallel_entry target session bound(initialized:compiled_halfdot_initialization target session bound)lanes:
 option{source:normalized_module &checked_original_parallel_entry target session bound initialized lanes source}.
Proof.
 destruct(prepare_original_parallel_candidate target session bound initialized lanes)as[[source candidate]|];[|exact None].
 destruct(certify_original_parallel_entry target session bound initialized lanes source candidate)as[checked|];[|exact None].
 exact(Some(existT _ source checked)).
Defined.

End CapacityProductCap.
