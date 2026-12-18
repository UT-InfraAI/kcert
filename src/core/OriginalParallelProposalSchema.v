(** The fixed pass request contains the original source site and a lane count.
    A trusted exact-history tag and finite checks produce the typed proposal.
    Numerical registration follows the complete actual output proof. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface NumericalProfiles.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourcePass.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceNumericalPolicy SourceNumericalContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotContextInitialization.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
From Kcert.Domains.halfdot Require Import OriginalParallelCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelOwnedStage.
Import ListNotations.
Open Scope string_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation checked_original_parallel_candidate := (checked_original_parallel_candidate (product_cap:=product_cap)).
Local Notation original_parallel_proposal := (original_parallel_proposal (product_cap:=product_cap)).
Local Notation parallel_candidate_original_proposal := (parallel_candidate_original_proposal (product_cap:=product_cap)).
Local Notation prepare_original_parallel_candidate := (prepare_original_parallel_candidate (product_cap:=product_cap)).
Definition original_parallel_entry_name:string:="parallel-half-dot-fp16".
Definition original_parallel_entry_version:nat:=1.
Definition original_parallel_entry_description:source_catalog_entry:=
 {|catalog_entry_name:=original_parallel_entry_name;catalog_entry_version:=original_parallel_entry_version;catalog_entry_stage:=NormalizedGpuStage|}.
Definition original_parallel_parameters path lanes:pass_parameters:=
 {|parameter_sites:=path;parameter_integers:=[lanes];parameter_strings:=[]|}.
Definition decode_original_parallel_parameters path parameters:option Z:=
 match parameter_integers parameters,parameter_strings parameters with
 |[lanes],[]=>if list_eq_dec Nat.eq_dec(parameter_sites parameters)path then Some lanes else None
 |_,_=>None end.
Theorem decoded_original_parallel_request_is_exact:forall path parameters lanes,
 decode_original_parallel_parameters path parameters=Some lanes->parameters=original_parallel_parameters path lanes.
Proof.
 intros path[sites integers strings]lanes Accepted.
 destruct integers as[|value integers];[discriminate|].
 destruct integers as[|other rest];[|discriminate].
 destruct strings as[|text rest];[|discriminate].
 change ((if list_eq_dec Nat.eq_dec sites path then Some value else None)=Some lanes) in Accepted.
 destruct(list_eq_dec Nat.eq_dec sites path)as[Site|Different];[|discriminate].
 inversion Accepted;subst;reflexivity.
Qed.
Definition original_parallel_fp16_policyb policy:=match policy with SourceDotPolicy DotFP16=>true|_=>false end.
Theorem original_parallel_fp16_policyb_sound:forall policy,
 original_parallel_fp16_policyb policy=true->policy=SourceDotPolicy DotFP16.
Proof. intros[|[]| |];discriminate||reflexivity. Qed.
Section FixedProposal.
Context{target:baseline_target}{session:source_session target}{bound:nat}
 (initialized:compiled_halfdot_initialization target session bound)
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition original_parallel_catalog_proposal(current:tracked_execution_handle context)(parameters:pass_parameters):
 option{lanes:Z &{source:normalized_module &checked_original_parallel_candidate target session bound initialized lanes source}}.
Proof.
 destruct(tracked_execution_exact context current)as[history|];[|exact None].
 destruct(original_parallel_fp16_policyb(bound_numerical_policy _ _ _ _ _ policy))eqn:Policy;[|exact None].
 destruct(decode_original_parallel_parameters(nested_original_half_dot_path(initialized_nested_site _ _ _ initialized))parameters)as[lanes|];[|exact None].
 destruct(prepare_original_parallel_candidate target session bound initialized lanes)as[[source candidate]|];[|exact None].
 exact(Some(existT _ lanes(existT _ source candidate))).
Defined.
Theorem original_parallel_catalog_proposal_refuses_missing_exact_history:forall current parameters,
 tracked_execution_exact context current=None->original_parallel_catalog_proposal current parameters=None.
Proof. intros;unfold original_parallel_catalog_proposal;rewrite H;reflexivity. Qed.
Theorem original_parallel_catalog_proposal_refuses_other_policy:forall current parameters,
 original_parallel_fp16_policyb(bound_numerical_policy _ _ _ _ _ policy)=false->original_parallel_catalog_proposal current parameters=None.
Proof. intros;unfold original_parallel_catalog_proposal;destruct(tracked_execution_exact context current);[rewrite H;reflexivity|reflexivity]. Qed.
Theorem original_parallel_catalog_proposal_uses_immutable_original:forall current parameters lanes source candidate,
 original_parallel_catalog_proposal current parameters=Some(existT _ lanes(existT _ source candidate))->
 original_parallel_proposal target session bound initialized lanes=Some source.
Proof. intros;exact(parallel_candidate_original_proposal _ _ _ _ _ _ candidate). Qed.
End FixedProposal.

End CapacityProductCap.
