(** A finite request constructs the candidate from immutable source MLIR. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi SourceFamily SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotContextInitialization.
From Kcert.Framework Require Import TrackedExecutionHistory SourceCatalog.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate OriginalParallelSyntax.
From Kcert.Core Require Import OriginalParallelProposalSchema.
From Kcert.Domains.halfdot Require Import TreeParallelEntry.
From Kcert.Domains.halfdot Require Import BalancedHalfDotRewrite.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Open Scope string_scope.
Definition tree_parallel_entry_name:string:="parallel-half-dot-fp16-tree".
Definition tree_parallel_entry_version:nat:=1.
Definition tree_parallel_entry_description:source_catalog_entry:=
 {|catalog_entry_name:=tree_parallel_entry_name;catalog_entry_version:=tree_parallel_entry_version;catalog_entry_stage:=NormalizedGpuStage|}.
Section TreeProposal.
Context{product_cap:half_product_cap}{target:baseline_target}{session:source_session target}{bound:nat}
 (initialized:compiled_halfdot_initialization target session bound)
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition tree_parallel_catalog_proposal(current:tracked_execution_handle context)(parameters:pass_parameters):
 option{lanes:Z &{source:normalized_module &checked_tree_parallel_entry(product_cap:=product_cap)target session bound initialized lanes source}}.
Proof.
 destruct(tracked_execution_exact context current)as[history|];[|exact None].
 destruct(original_parallel_fp16_policyb(bound_numerical_policy _ _ _ _ _ policy))eqn:Policy;[|exact None].
 destruct(decode_original_parallel_parameters(nested_original_half_dot_path(initialized_nested_site _ _ _ initialized))parameters)as[lanes|];[|exact None].
 destruct(launch_validb(baseline_launch(selected_contract target))(original_parallel_shape target session bound initialized lanes))eqn:Launch;[|exact None].
 destruct(balanced_half_dot_source(product_cap:=product_cap)lanes(original_parallel_columns _ _ _ initialized)(original_parallel_rows _ _ _ initialized)
 (nested_original_half_dot_path(initialized_nested_site _ _ _ initialized))(session_original _ session))as[[source fresh]|];[|exact None].
 destruct(certify_tree_parallel_entry(product_cap:=product_cap)target session bound initialized lanes source fresh)as[entry|];[|exact None].
 exact(Some(existT _ lanes(existT _ source entry))).
Defined.
Theorem tree_parallel_proposal_refuses_missing_exact_history:forall current parameters,
 tracked_execution_exact context current=None->tree_parallel_catalog_proposal current parameters=None.
Proof. intros;unfold tree_parallel_catalog_proposal;rewrite H;reflexivity. Qed.
Theorem tree_parallel_proposal_refuses_other_policy:forall current parameters,
 original_parallel_fp16_policyb(bound_numerical_policy _ _ _ _ _ policy)=false->tree_parallel_catalog_proposal current parameters=None.
Proof. intros;unfold tree_parallel_catalog_proposal;destruct(tracked_execution_exact context current);[rewrite H;reflexivity|reflexivity]. Qed.
End TreeProposal.
