(** An internally retained exact history lifts original-source numerical laws to the current stage. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
From Kcert.Framework Require Import ExactStageOutcomeTransport.
From Kcert.Framework Require Import TrackedExecutionHistory.
Unset Implicit Arguments.
Section OriginalPolicyStep.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition original_policy_refinement_to_current(handle:numerical_execution_handle context)
 (history:retained_exact_execution_history context handle)candidate
 (after:checked_execution_stage target candidate(session_selector _ session)(session_schema _ session))
 (Original:numerical_execution_refines(source_context_premise context)(source_context_order context)(source_context_slots context)(original_selected_limit_budget context)
 _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))after):=
 original_numerical_refinement_transports_to_exact_current(source_context_premise context)(source_context_order context)(source_context_slots context)(original_selected_limit_budget context)
 target(session_original _ session)(execution_handle_source context handle)candidate(session_selector _ session)(session_schema _ session)
 (session_admission _ session)(execution_handle_checked context handle)after(execution_handle_signature context handle)
 (retained_execution_exact context handle history)Original.
Definition current_policy_step_from_original(handle:numerical_execution_handle context)
 (history:retained_exact_execution_history context handle)candidate
 (after:checked_execution_stage target candidate(session_selector _ session)(session_schema _ session))
 (Signature:execution_stage_parameters _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))=execution_stage_parameters _ _ _ _ after)
 (Original:numerical_execution_refines(source_context_premise context)(source_context_order context)(source_context_slots context)(original_selected_limit_budget context)
 _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))after):
 numerical_execution_step(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
 (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle):=
 {|numerical_execution_step_source:=candidate;numerical_execution_step_checked:=after;
 numerical_execution_step_parameters:=eq_trans(eq_sym(execution_handle_signature context handle))Signature;
 numerical_execution_step_budget:=original_selected_limit_budget context;
 numerical_execution_step_refinement:=original_policy_refinement_to_current handle history candidate after Original|}.
(** The candidate stage and original law must come from the compiled finite pass constructor. *)
Definition tracked_fp16_step_from_original(current:tracked_execution_handle context)candidate after Signature Original:
 option(tracked_execution_handle context):=
 match tracked_execution_exact context current with
 |None=>None
 |Some history=>match prepare_guarded_fp16_transition context(tracked_execution_core context current)
   (current_policy_step_from_original(tracked_execution_core context current)history candidate after Signature Original)
   (fun input slot=>eq_refl)with
  |Some transition=>Some(tracked_numerical_transition context current transition)|None=>None end
 end.
Theorem tracked_fp16_step_requires_retained_exact_history:forall current candidate after Signature Original,
 tracked_execution_exact context current=None ->tracked_fp16_step_from_original current candidate after Signature Original=None.
Proof. intros;unfold tracked_fp16_step_from_original;rewrite H;reflexivity. Qed.
Theorem tracked_fp16_step_never_relabels_approximate_as_exact:forall current candidate after Signature Original result,
 tracked_fp16_step_from_original current candidate after Signature Original=Some result ->tracked_execution_exact context result=None.
Proof.
 intros current candidate after Signature Original result Applied;unfold tracked_fp16_step_from_original in Applied.
 destruct(tracked_execution_exact context current)as[history|];[|discriminate].
 destruct(prepare_guarded_fp16_transition _ _ _ _)as[transition|];[|discriminate].
 inversion Applied;reflexivity.
Qed.
Theorem tracked_fp16_step_refuses_other_profiles:forall current candidate after Signature Original,
 fp16_policy_assemblyb(bound_numerical_policy _ _ _ _ _ policy)=false ->
 tracked_fp16_step_from_original current candidate after Signature Original=None.
Proof.
 intros current candidate after Signature Original Unsupported;unfold tracked_fp16_step_from_original.
 destruct(tracked_execution_exact context current)as[history|];[|reflexivity].
 rewrite(guarded_fp16_assembly_rejects_other_policy context _ _ _ Unsupported);reflexivity.
Qed.
Theorem tracked_fp16_step_accepts_proved_original_law:forall current candidate after Signature Original history,
 tracked_execution_exact context current=Some history ->fp16_policy_assemblyb(bound_numerical_policy _ _ _ _ _ policy)=true ->
 exists result,tracked_fp16_step_from_original current candidate after Signature Original=Some result /\tracked_execution_exact context result=None.
Proof.
 intros current candidate after Signature Original history History Supported;unfold tracked_fp16_step_from_original;rewrite History.
 destruct(guarded_fp16_assembly_accepts_proved_zero_budget_step context(tracked_execution_core context current)
 (current_policy_step_from_original(tracked_execution_core context current)history candidate after Signature Original)
 (fun input slot=>eq_refl)Supported(retained_execution_zero_recipe context _ history))as[transition Applied].
 rewrite Applied;eexists;split;reflexivity.
Qed.
End OriginalPolicyStep.
