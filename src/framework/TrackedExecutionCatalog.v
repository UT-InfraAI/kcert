(** Internal catalog preserves exact proof tags through exact entries and erases tags for numerical entries. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceApi.
From Kcert.Framework Require Import SourceCatalog.
From Kcert.Framework Require Import SourceProposal.
From Kcert.Framework Require Import SourcePass SourceNumericalPolicy SourceNumericalContext NumericalExecutionHandle.
From Kcert.Framework Require Import NumericalExecutionCatalog.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Framework Require Import OwnedStageRepresentation.
Import ListNotations.
Unset Implicit Arguments.
Section TrackedCatalog.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Record tracked_execution_step(current:tracked_execution_handle context):={
 tracked_step_core:numerical_execution_transition context(tracked_execution_core context current);
 tracked_step_exact:option(retained_exact_execution_history context
  (compose_numerical_execution_transition context(tracked_execution_core context current)tracked_step_core))
}.
Definition compose_tracked_execution_step current(step:tracked_execution_step current):tracked_execution_handle context:=
 {|tracked_execution_core:=compose_numerical_execution_transition context(tracked_execution_core context current)(tracked_step_core _ step);
 tracked_execution_exact:=tracked_step_exact _ step|}.
Definition lift_tracked_exact_step current
 (step:exact_execution_step(execution_handle_source context(tracked_execution_core context current))(execution_handle_checked context(tracked_execution_core context current)))
 :tracked_execution_step current:=
 {|tracked_step_core:=exact_execution_transition context(tracked_execution_core context current)step;
 tracked_step_exact:=match tracked_execution_exact context current with
 |Some history=>Some(preserve_exact_execution_history context(tracked_execution_core context current)step history)|None=>None end|}.
Definition lift_tracked_numerical_step current(transition:numerical_execution_transition context(tracked_execution_core context current)):
 tracked_execution_step current:={|tracked_step_core:=transition;tracked_step_exact:=None|}.
Theorem exact_tracked_composition_is_existing_core:forall current step,
 compose_tracked_execution_step current(lift_tracked_exact_step current step)=tracked_exact_transition context current step.
Proof. reflexivity. Qed.
Theorem numerical_tracked_composition_drops_history:forall current transition,
 compose_tracked_execution_step current(lift_tracked_numerical_step current transition)=tracked_numerical_transition context current transition.
Proof. reflexivity. Qed.
Record tracked_execution_extension:={
 tracked_extension_name:string;tracked_extension_version:nat;tracked_extension_stage:compiler_stage;
 tracked_extension_apply:forall current:tracked_execution_handle context,pass_parameters->option(tracked_execution_step current)
}.
Definition lift_tracked_legacy_exact_extension(extension:source_extension target(session_selector _ session)(session_schema _ session)):
 tracked_execution_extension:=
 {|tracked_extension_name:=source_extension_name _ _ _ extension;tracked_extension_version:=source_extension_version _ _ _ extension;
 tracked_extension_stage:=source_extension_stage _ _ _ extension;
 tracked_extension_apply:=fun current parameters=>match lift_legacy_exact_constructor extension
  (execution_handle_source context(tracked_execution_core context current))(execution_handle_checked context(tracked_execution_core context current))parameters with
 |Some step=>Some(lift_tracked_exact_step current step)|None=>None end|}.
Definition tracked_extension_entry extension:source_catalog_entry:=
 {|catalog_entry_name:=tracked_extension_name extension;catalog_entry_version:=tracked_extension_version extension;catalog_entry_stage:=tracked_extension_stage extension|}.
Definition apply_tracked_execution_extension extension current generation request:=
 if Nat.eqb generation(execution_handle_generation context(tracked_execution_core context current))then
 route_pass_request(tracked_extension_name extension)(tracked_extension_version extension)(tracked_extension_stage extension)NormalizedGpuStage request
 (fun parameters=>match tracked_extension_apply extension current parameters with
 |Some step=>ExtensionAccepted(compose_tracked_execution_step current step)|None=>ExtensionRejected UnprovedPassPremise end)
 else ExtensionRejected StalePassCandidate.
Fixpoint lookup_tracked_execution_extension extensions name:=match extensions with
 |[]=>None|extension::following=>if String.eqb name(tracked_extension_name extension)then Some extension else lookup_tracked_execution_extension following name end.
Definition apply_tracked_execution_catalog extensions current proposal:=
 match lookup_tracked_execution_extension extensions(requested_pass(source_proposal_request proposal))with
 |Some extension=>apply_tracked_execution_extension extension current(source_proposal_generation proposal)(source_proposal_request proposal)
 |None=>ExtensionRejected UnknownPass end.
Fixpoint replay_tracked_execution_catalog extensions current schedule:=match schedule with
 |[]=>ExtensionAccepted current|proposal::following=>match apply_tracked_execution_catalog extensions current proposal with
 |ExtensionAccepted next=>replay_tracked_execution_catalog extensions next following|ExtensionRejected reason=>ExtensionRejected reason end end.
Theorem tracked_exact_entry_manifest_unchanged:forall extension,
 tracked_extension_entry(lift_tracked_legacy_exact_extension extension)=source_catalog_entry_of _ _ _ extension.
Proof. reflexivity. Qed.
Theorem tracked_catalog_stale_rejected:forall extension current generation request,
 generation<>execution_handle_generation context(tracked_execution_core context current)->
 apply_tracked_execution_extension extension current generation request=ExtensionRejected StalePassCandidate.
Proof. intros;unfold apply_tracked_execution_extension;destruct(Nat.eqb _ _)eqn:Equal;[apply Nat.eqb_eq in Equal;contradiction|reflexivity]. Qed.
Theorem tracked_catalog_unknown_rejected:forall extensions current proposal,
 lookup_tracked_execution_extension extensions(requested_pass(source_proposal_request proposal))=None ->
 apply_tracked_execution_catalog extensions current proposal=ExtensionRejected UnknownPass.
Proof. intros;unfold apply_tracked_execution_catalog;rewrite H;reflexivity. Qed.
Definition project_tracked_result(result:extension_result(tracked_execution_handle context)):=match result with
 |ExtensionAccepted handle=>ExtensionAccepted(tracked_execution_core context handle)|ExtensionRejected reason=>ExtensionRejected reason end.
Theorem tracked_legacy_apply_has_unchanged_core_result:forall extension current generation request,
 project_tracked_result(apply_tracked_execution_extension(lift_tracked_legacy_exact_extension extension)current generation request)=
 apply_numerical_execution_extension context(lift_legacy_exact_execution_extension context extension)
 (tracked_execution_core context current)generation request.
Proof.
 intros;unfold apply_tracked_execution_extension,apply_numerical_execution_extension.
 destruct(Nat.eqb generation(execution_handle_generation context(tracked_execution_core context current)));[|reflexivity].
 cbn[lift_tracked_legacy_exact_extension lift_legacy_exact_execution_extension tracked_extension_name tracked_extension_version tracked_extension_stage
 execution_extension_name execution_extension_version execution_extension_stage].
 unfold route_pass_request.
 destruct(String.eqb _ _);[|reflexivity];destruct(Nat.eqb _ _);[|reflexivity].
 destruct(compiler_stage_eqb _ _&&compiler_stage_eqb _ _);[|reflexivity].
 cbn[lift_tracked_legacy_exact_extension lift_legacy_exact_execution_extension tracked_extension_apply execution_extension_apply].
 destruct(lift_legacy_exact_constructor _ _ _ _);reflexivity.
Qed.
Theorem tracked_legacy_apply_retains_exact_evidence:forall extension current generation request after history,
 tracked_execution_exact context current=Some history ->
 apply_tracked_execution_extension(lift_tracked_legacy_exact_extension extension)current generation request=ExtensionAccepted after ->
 exists next,tracked_execution_exact context after=Some next.
Proof.
 intros extension current generation request after history History Applied.
 unfold apply_tracked_execution_extension in Applied;destruct(Nat.eqb _ _);[|discriminate].
 cbn[lift_tracked_legacy_exact_extension tracked_extension_name tracked_extension_version tracked_extension_stage]in Applied.
 unfold route_pass_request in Applied;destruct(String.eqb _ _);[|discriminate];destruct(Nat.eqb _ _);[|discriminate].
 destruct(compiler_stage_eqb _ _&&compiler_stage_eqb _ _);[|discriminate].
 cbn[lift_tracked_legacy_exact_extension tracked_extension_apply]in Applied.
 destruct(lift_legacy_exact_constructor _ _ _ _)as[step|];[|discriminate].
 inversion Applied;subst after;cbn[compose_tracked_execution_step lift_tracked_exact_step tracked_execution_exact tracked_step_exact].
 rewrite History;eexists;reflexivity.
Qed.
Theorem tracked_mapped_exact_lookup:forall extensions name,
 lookup_tracked_execution_extension(map lift_tracked_legacy_exact_extension extensions)name=
 option_map lift_tracked_legacy_exact_extension(lookup_source_extension _ _ _ extensions name).
Proof.
 induction extensions as[|extension following IH];intros name;cbn;[reflexivity|].
 destruct(String.eqb name(source_extension_name _ _ _ extension));[reflexivity|apply IH].
Qed.
Theorem tracked_mapped_exact_catalog_retains_evidence:forall extensions current proposal after history,
 tracked_execution_exact context current=Some history ->
 apply_tracked_execution_catalog(map lift_tracked_legacy_exact_extension extensions)current proposal=ExtensionAccepted after ->
 exists next,tracked_execution_exact context after=Some next.
Proof.
 intros extensions current proposal after history History Applied;unfold apply_tracked_execution_catalog in Applied.
 rewrite tracked_mapped_exact_lookup in Applied;destruct(lookup_source_extension _ _ _ _ _)as[extension|];[|discriminate].
 cbn[option_map]in Applied;eapply tracked_legacy_apply_retains_exact_evidence;eassumption.
Qed.
Theorem tracked_exact_replay_retains_evidence:forall extensions schedule current after history,
 tracked_execution_exact context current=Some history ->
 replay_tracked_execution_catalog(map lift_tracked_legacy_exact_extension extensions)current schedule=ExtensionAccepted after ->
 exists next,tracked_execution_exact context after=Some next.
Proof.
 intros extensions schedule;induction schedule as[|proposal following IH];intros current after history History Replayed.
 - cbn[replay_tracked_execution_catalog]in Replayed;inversion Replayed;subst;exists history;exact History.
 - cbn[replay_tracked_execution_catalog]in Replayed.
   destruct(apply_tracked_execution_catalog _ _ _)as[next|reason]eqn:Applied;[|discriminate].
   destruct(tracked_mapped_exact_catalog_retains_evidence _ _ _ _ _ History Applied)as[next_history Next].
   eapply IH;[exact Next|exact Replayed].
Qed.
(** An owned-stage rule handles candidates that a numerical pass already owns.
    The wrapped extension keeps every existing source stage. *)
Definition owned_stage_rule:=forall current:tracked_execution_handle context,pass_parameters->option(tracked_execution_step current).
Definition with_owned_stage_rule(extension:tracked_execution_extension)(owned:owned_stage_rule):tracked_execution_extension:=
 {|tracked_extension_name:=tracked_extension_name extension;tracked_extension_version:=tracked_extension_version extension;
 tracked_extension_stage:=tracked_extension_stage extension;
 tracked_extension_apply:=fun current parameters=>
  match execution_handle_checked context(tracked_execution_core context current)with
  |ExistingExecutionStage _=>tracked_extension_apply extension current parameters
  |OwnedExecutionStage _ _ _ _ _=>owned current parameters end|}.
Theorem owned_stage_rule_description_preserved:forall extension owned,
 tracked_extension_entry(with_owned_stage_rule extension owned)=tracked_extension_entry extension.
Proof. reflexivity. Qed.
(** A tracked pass whose every step is an exact step on the current stage.
    The step function decides applicability; the extension keeps the exact
    history when one is retained and never creates one. *)
Definition exact_step_rule:=forall source(checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session)),
 pass_parameters->option(@exact_execution_step target session source checked).
Definition exact_step_extension name version(prepare:exact_step_rule):tracked_execution_extension:=
 {|tracked_extension_name:=name;tracked_extension_version:=version;tracked_extension_stage:=NormalizedGpuStage;
 tracked_extension_apply:=fun current parameters=>match prepare
 (execution_handle_source context(tracked_execution_core context current))(execution_handle_checked context(tracked_execution_core context current))parameters with
 |Some step=>Some(lift_tracked_exact_step current step)|None=>None end|}.
Theorem exact_step_extension_refusal:forall name version prepare current parameters,
 prepare(execution_handle_source context(tracked_execution_core context current))
 (execution_handle_checked context(tracked_execution_core context current))parameters=None->
 tracked_extension_apply(exact_step_extension name version prepare)current parameters=None.
Proof. intros name version prepare current parameters Refused;cbn[exact_step_extension tracked_extension_apply];rewrite Refused;reflexivity. Qed.
Theorem exact_step_extension_keeps_numerical_history:forall name version prepare current parameters step,
 tracked_execution_exact context current=None->
 tracked_extension_apply(exact_step_extension name version prepare)current parameters=Some step->
 tracked_execution_exact context(compose_tracked_execution_step current step)=None.
Proof.
 intros name version prepare current parameters step History Applied;cbn[exact_step_extension tracked_extension_apply]in Applied.
 destruct(prepare _ _ _)as[exact_step|];[|discriminate];inversion Applied;subst step.
 cbn[compose_tracked_execution_step lift_tracked_exact_step tracked_execution_exact tracked_step_exact];rewrite History;reflexivity.
Qed.
Theorem exact_step_extension_preserves_exact_history:forall name version prepare current parameters step history,
 tracked_execution_exact context current=Some history->
 tracked_extension_apply(exact_step_extension name version prepare)current parameters=Some step->
 exists after,tracked_execution_exact context(compose_tracked_execution_step current step)=Some after.
Proof.
 intros name version prepare current parameters step history History Applied;cbn[exact_step_extension tracked_extension_apply]in Applied.
 destruct(prepare _ _ _)as[exact_step|];[|discriminate];inversion Applied;subst step.
 cbn[compose_tracked_execution_step lift_tracked_exact_step tracked_execution_exact tracked_step_exact];rewrite History;eexists;reflexivity.
Qed.
End TrackedCatalog.
