(** The complete source/candidate caller-byte proof is an exact admitted
    execution transition. Caller allocations remain exact after scratch retirement. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome NormalizedDeclarations.
From Kcert.Spec.machine Require Import Barrier Interleaving ByteMemory MemoryEquivalence NormalizedInvocation Invocation FiniteMemory.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceResults IndependentCarryCandidate IndependentCarryRuntimeNames IndependentCarryReductionEntry IndependentCarryActualCall IndependentCarryOutputParameter IndependentCarryCallerRefinement.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ExactStage.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Variable reduction_entry:checked_independent_reduction_entry target session bound rows columns site source candidate names.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let coordinates:=independent_front_coordinates _ _ _ _ _ _ _ front.
Let shape:=readonly_output_shape coordinates.
Let owned:=readonly_output_owned_stage target session coordinates source phase.
Let stage:=readonly_output_execution_stage target session coordinates source phase.

Theorem independent_carry_owned_stage_refines:
 execution_stage_refines _ _ _ _ _(ExistingExecutionStage(SerialSourceStage(session_admission _ session)))stage.
Proof.
 intros input memory Caller Outcome.
 change(owned_stage_outcome target(session_original _ session)(session_selector _ session)(session_schema _ session)
   (SerialSourceStage(session_admission _ session))source(session_selector _ session)shape owned input memory)in Outcome.
 destruct Outcome as[invocation[schedule[final[events[Prepared[Run[Finished Result]]]]]]].
 destruct(admitted_independent_source_focus_complete target session bound rows columns site input Caller)as[focus _].
 pose(call:=prepared_independent_constructs_actual_call target session bound rows columns site source candidate input focus invocation Caller Prepared).
 destruct(independent_source_output_argument target session bound rows columns site source front input focus Caller)as[output[Output Rest]].
 pose proof(actual_independent_final_is_source_outcome target session bound rows columns site source candidate names input focus invocation call reduction_entry
   Caller Prepared output Output)as Source.
 pose proof(actual_independent_complete_caller_bytes target session bound rows columns site source candidate names input focus invocation call reduction_entry
   Caller Prepared output Output schedule final events Run Finished)as Bytes.
 eapply source_stage_outcome_stable;[|exact Source].
 eapply byte_memory_equiv_trans;[exact Bytes|].
 eapply byte_memory_equiv_trans;[|exact Result].
 intros id.
 pose proof(owned_stage_result_retirement_frame target(session_original _ session)(session_selector _ session)(session_schema _ session)
   (SerialSourceStage(session_admission _ session))source(session_selector _ session)shape owned input invocation final id Prepared)as Retirement.
 rewrite Retirement.
 change(match owned_caller_projection(input_caller input)(collective_memory final)id,
   owned_caller_projection(input_caller input)(collective_memory final)id with
   |None,None=>True|Some a,Some b=>allocation_equiv a b|_,_=>False end).
 destruct(owned_caller_projection _ _ id);[apply allocation_equiv_refl|exact I].
Qed.

Definition independent_carry_exact_step:
 @exact_execution_step target session(session_original _ session)(ExistingExecutionStage(SerialSourceStage(session_admission _ session))).
Proof.
 refine(@Build_exact_execution_step target session(session_original _ session)
   (ExistingExecutionStage(SerialSourceStage(session_admission _ session)))source stage _ independent_carry_owned_stage_refines).
 exact(readonly_output_execution_signature target session coordinates source phase).
Defined.
End ExactStage.

End OutputProfile.
