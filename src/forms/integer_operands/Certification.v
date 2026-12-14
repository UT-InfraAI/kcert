(** * Certify structural operand rewrites through shared source analyses.
    The same checker serves every registered operand extension. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import base.AnalysisInterface base.OperationQueries.
From Kcert.Framework Require Import SourcePass SourceFamily SourceLaunch SourceStepCheck.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Definition checked_operand_extension target source selector schema
  (checked:checked_source_stage target source selector schema) opcode parameters
  : option (source_step target source selector schema checked) :=
  match rewrite_operand_source opcode parameters source with
  | Some next=>match certify_source_step _ _ _ _ checked next with
      | Some step=>match instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ checked),
          instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ (step_checked _ _ _ _ _ step)) with
        | Some before,Some after=>match analysis_check _ instruction_equivalence_analysis (before,after) tt tt with
          | WitnessProved=>Some step | _=>None end
        | _,_=>None end
      | None=>None end
  | None=>None end.
Theorem checked_operand_extension_uses_analysis : forall target source selector schema checked opcode parameters step,
  checked_operand_extension target source selector schema checked opcode parameters=Some step ->
  exists before after,
    instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ checked)=Some before /\
    instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ (step_checked _ _ _ _ _ step))=Some after /\
    analysis_predicate _ instruction_equivalence_analysis (before,after) tt tt.
Proof.
  intros target source selector schema checked opcode parameters step E;unfold checked_operand_extension in E.
  destruct (rewrite_operand_source _ _ _) as [next|];[|discriminate].
  destruct (certify_source_step _ _ _ _ _ _) as [candidate|];[|discriminate].
  destruct (instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ checked)) as [before|] eqn:Ebefore;[|discriminate].
  destruct (instruction_at_path (parameter_sites parameters) (checked_body _ _ _ _ (step_checked _ _ _ _ _ candidate))) as [after|] eqn:Eafter;[|discriminate].
  destruct (analysis_check _ instruction_equivalence_analysis (before,after) tt tt) eqn:Eanalysis;try discriminate.
  injection E as E;subst step;exists before,after;split;[reflexivity|];split;[exact Eafter|].
  eapply analysis_check_sound;exact Eanalysis.
Qed.
