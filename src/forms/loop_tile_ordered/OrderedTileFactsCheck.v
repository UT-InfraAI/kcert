(** Current-stage tiling derives facts from the prepared source. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission rewrite.LocalReplacement.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionHandle.
From Kcert.Forms.loop_tile_ordered Require Import Checked.
From Kcert.Forms.loop_tile_ordered Require Import PreparedPrefixFactsTransport PreparedPrefixFactsStep.
Definition certify_current_owned_ordered_tile_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))
 (next:normalized_module)(fresh width:nat)(stride:Z):option(@exact_execution_step target session source checked).
Proof.
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_prepared_prefix_facts target source(session_selector _ session)shape
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned)(session_schema _ session)next fresh
 (fun facts old candidate=>match certify_ordered_tile_local(source_contract_index target)(launch_context_scope shape)
 facts fresh width stride(certify_contextual_launch_instruction(source_contract_index target)shape)old candidate with
 |Some local=>Some(ordered_tile_local_replacement _ _ _ _ _ _ _ _ local)|None=>None end))as[compiled|];[|exact None].
 exact(Some(prepared_prefix_facts_owned_exact_step target session original original_selector previous source shape owned next fresh compiled)).
Defined.
Theorem current_owned_ordered_tile_refuses_legacy:forall target session source previous next fresh width stride,
 certify_current_owned_ordered_tile_step target session source(ExistingExecutionStage previous)next fresh width stride=None.
Proof. reflexivity. Qed.
