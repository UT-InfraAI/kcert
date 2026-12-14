(** Internal assembly only. A registered constructor must derive this package
    from its own finite checks and actual execution proofs. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
From Kcert.Framework Require Import TrackedExecutionHistory.
From Kcert.Core Require Import TrackedOriginalPolicyStep.
From Kcert.Framework Require Import TrackedExecutionCatalog.
Unset Implicit Arguments.
Section OriginalCatalogAssembly.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Record internally_checked_original_fp16_candidate:={
 original_fp16_source:normalized_module;
 original_fp16_checked:checked_execution_stage target original_fp16_source(session_selector _ session)(session_schema _ session);
 original_fp16_signature:execution_stage_parameters _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))=
  execution_stage_parameters _ _ _ _ original_fp16_checked;
 original_fp16_refinement:numerical_execution_refines(source_context_premise context)(source_context_order context)(source_context_slots context)(original_selected_limit_budget context)
  _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))original_fp16_checked
}.
Definition prepare_tracked_original_fp16_entry(current:tracked_execution_handle context)
 (candidate:internally_checked_original_fp16_candidate):option(tracked_execution_step context current):=
 match tracked_execution_exact context current with
 |None=>None
 |Some history=>match prepare_guarded_fp16_transition context(tracked_execution_core context current)
  (current_policy_step_from_original context(tracked_execution_core context current)history
   (original_fp16_source candidate)(original_fp16_checked candidate)(original_fp16_signature candidate)(original_fp16_refinement candidate))
  (fun input slot=>eq_refl)with
  |Some transition=>Some(lift_tracked_numerical_step context current transition)|None=>None end
 end.
Theorem prepared_original_entry_composes_to_checked_handle:forall current candidate,
 option_map(compose_tracked_execution_step context current)(prepare_tracked_original_fp16_entry current candidate)=
 tracked_fp16_step_from_original context current(original_fp16_source candidate)(original_fp16_checked candidate)
 (original_fp16_signature candidate)(original_fp16_refinement candidate).
Proof.
 intros;unfold prepare_tracked_original_fp16_entry,tracked_fp16_step_from_original.
 destruct(tracked_execution_exact context current)as[history|];[|reflexivity].
 destruct(prepare_guarded_fp16_transition _ _ _ _)as[transition|];reflexivity.
Qed.
Theorem prepared_original_entry_refuses_missing_exact_tag:forall current candidate,
 tracked_execution_exact context current=None ->prepare_tracked_original_fp16_entry current candidate=None.
Proof. intros;unfold prepare_tracked_original_fp16_entry;rewrite H;reflexivity. Qed.
Theorem prepared_original_entry_drops_exact_tag:forall current candidate step,
 prepare_tracked_original_fp16_entry current candidate=Some step ->
 tracked_execution_exact context(compose_tracked_execution_step context current step)=None.
Proof.
 intros current candidate step Applied;unfold prepare_tracked_original_fp16_entry in Applied.
 destruct(tracked_execution_exact context current)as[history|];[|discriminate].
 destruct(prepare_guarded_fp16_transition _ _ _ _)as[transition|];[|discriminate].
 inversion Applied;reflexivity.
Qed.
(** This parameterized internal lemma is not an exported or registered pass.
    Its eventual specialization must use the finite syntax/admission constructor. *)
Definition unregistered_original_fp16_entry name version stage
 (construct:tracked_execution_handle context->pass_parameters->option internally_checked_original_fp16_candidate):
 tracked_execution_extension context:=
 {|tracked_extension_name:=name;tracked_extension_version:=version;tracked_extension_stage:=stage;
 tracked_extension_apply:=fun current parameters=>match construct current parameters with
 |Some candidate=>prepare_tracked_original_fp16_entry current candidate|None=>None end|}.
Theorem unregistered_original_entry_finite_refusal:forall name version stage construct current parameters,
 construct current parameters=None ->
 tracked_extension_apply context(unregistered_original_fp16_entry name version stage construct)current parameters=None.
Proof. intros;cbn[unregistered_original_fp16_entry tracked_extension_apply];rewrite H;reflexivity. Qed.
Theorem unregistered_original_entry_requires_exact_evidence:forall name version stage construct current parameters,
 tracked_execution_exact context current=None ->
 tracked_extension_apply context(unregistered_original_fp16_entry name version stage construct)current parameters=None.
Proof.
 intros;cbn[unregistered_original_fp16_entry tracked_extension_apply].
 destruct(construct current parameters)as[candidate|];[apply prepared_original_entry_refuses_missing_exact_tag;exact H|reflexivity].
Qed.
End OriginalCatalogAssembly.
