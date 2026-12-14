(** Final output laws assemble a raw execution step. Intermediate read frames are separate. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourceNumericalPolicy SourceNumericalContext NumericalBudgetRecipe OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Framework Require Import GuardedFP16ExecutionAssembly.
Import ListNotations.
Open Scope Z_scope.
Unset Implicit Arguments.
Section FinalOutputAssembly.
Context {target:baseline_target}{session:source_session target}
 {policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)}
 {relations:source_numerical_context_relations}(context:source_numerical_context target session policy relations).
Definition final_policy_output_coupling(handle:numerical_execution_handle context)candidate
 (after:checked_execution_stage target candidate(session_selector _ session)(session_schema _ session)):=
 forall input actual,execution_stage_callers _ _ _ _(execution_handle_checked context handle)input ->
 execution_stage_outcome _ _ _ _ after input actual ->exists reference,
 execution_stage_outcome _ _ _ _(execution_handle_checked context handle)input reference /\
 memory_headers_equiv reference actual /\memory_framing(source_context_slots context input)reference actual /\
 forall slot,In slot(source_context_slots context input)->exists first second,
 floating_slot_value(source_context_order context)reference slot=Some first /\
 floating_slot_value(source_context_order context)actual slot=Some second /\
 floating_budget_equiv(output_format slot)(original_selected_limit_budget context input slot)first second.
Theorem final_policy_outputs_derive_execution_refinement :forall handle candidate after,
 final_policy_output_coupling handle candidate after ->
 numerical_execution_refines(source_context_premise context)(source_context_order context)(source_context_slots context)(original_selected_limit_budget context)
 target(execution_handle_source context handle)candidate(session_selector _ session)(session_schema _ session)
 (execution_handle_checked context handle)after.
Proof.
 intros handle candidate after Coupled input actual Caller _ Outcome.
 destruct(Coupled input actual Caller Outcome)as[reference[Reference[Headers[Frame Slots]]]].
 exists reference;split;[exact Reference|].
 split.
 - intros slot Slot.
   assert(Original:source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input).
   { apply(proj2(execution_stage_same_signature _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))
   (execution_handle_checked context handle)(execution_handle_signature context handle)input));exact Caller. }
   destruct(@source_context_limit_total _ _ _ _ context input slot Original Slot)as[value[Evaluated Meaning]].
   unfold original_selected_limit_budget,numerical_recipe_value;rewrite Evaluated.
   eapply evaluated_numerical_recipe_nonnegative;exact Evaluated.
 - right;split;[exact Headers|];split;[exact Frame|exact Slots].
Qed.
Definition raw_execution_step_from_final_policy_outputs(handle:numerical_execution_handle context)candidate
 (after:checked_execution_stage target candidate(session_selector _ session)(session_schema _ session))
 (Signature:execution_stage_parameters _ _ _ _(execution_handle_checked context handle)=execution_stage_parameters _ _ _ _ after)
 (Coupled:final_policy_output_coupling handle candidate after)
 :numerical_execution_step(source_context_premise context)(source_context_order context)(source_context_slots context)target(execution_handle_source context handle)
 (session_selector _ session)(session_schema _ session)(execution_handle_checked context handle):=
 {|numerical_execution_step_source:=candidate;numerical_execution_step_checked:=after;numerical_execution_step_parameters:=Signature;
 numerical_execution_step_budget:=original_selected_limit_budget context;
 numerical_execution_step_refinement:=final_policy_outputs_derive_execution_refinement handle candidate after Coupled|}.
Theorem raw_final_policy_step_has_source_indexed_budget :forall handle candidate after Signature Coupled input slot,
 numerical_execution_step_budget _ _ _ _ _ _ _ _(raw_execution_step_from_final_policy_outputs handle candidate after Signature Coupled)input slot=
 original_selected_limit_budget context input slot.
Proof. reflexivity. Qed.
(** Internal theorem. The public constructor must derive after, Signature and Coupled from checked syntax and execution. *)
Definition unregistered_guarded_fp16_output_transition(handle:numerical_execution_handle context)candidate after Signature Coupled:=
 prepare_guarded_fp16_transition context handle(raw_execution_step_from_final_policy_outputs handle candidate after Signature Coupled)
 (fun input slot=>eq_refl).
End FinalOutputAssembly.
