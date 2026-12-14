(** * Shared certification of a proposed structural source rewrite.
    The checked caller contract is retained and candidate admission is checked.
    Exact decoded signatures and actual interpreter equivalence supply complete
    observation refinement. Other proved extensions can supply that refinement
    directly without equal interpreter fuel. This conservative checker
    currently handles serial stages; launched stages need a proved consumer.
    A candidate whose decoded body equals the checked body (an advisory
    attribute that erases in decoding) is accepted for every region form,
    structured conditionals included, by rewriting. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import RuntimeBinding StaticTypes StructuredIR NormalizedDeclarations RegionEquivalence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.RegionComparison execution.StructuredEquality.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SerialRefinement LaunchRefinement SourcePass SourceSignature SerialSourceReintake.
Import ListNotations.
Definition parameter_pair_eqb := Kcert.Framework.SourceSignature.parameter_pair_eqb.
Lemma parameter_pair_eqb_spec : forall first second,parameter_pair_eqb first second=true <-> first=second.
Proof. exact Kcert.Framework.SourceSignature.parameter_pair_eqb_spec. Qed.
Definition source_body_step_check first second :=
  region_equivalence_check first second || structured_region_equalb first second.
Theorem source_body_step_execute : forall first second,
  source_body_step_check first second=true -> forall fuel iw cfg context expected types env memory,
  eval_region_in_context fuel iw cfg context expected types first env memory=
    eval_region_in_context fuel iw cfg context expected types second env memory.
Proof.
  intros first second H;apply Bool.orb_true_iff in H as [H|H].
  - intros;apply checked_regions_execute_identically;exact H.
  - apply structured_region_equalb_spec in H;subst second;reflexivity.
Qed.
Definition certify_source_step target source selector schema (checked:checked_source_stage target source selector schema) (next:normalized_module)
  : option (source_step target source selector schema checked).
Proof.
  destruct checked as [serial|launched];[|exact None].
  destruct (reintake_serial_source target source next selector schema serial) as [next_checked|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage next_checked))) eqn:Eparameters;[|exact None].
  destruct (source_body_step_check (checked_body _ _ _ _ (SerialSourceStage serial)) (checked_body _ _ _ _ (SerialSourceStage next_checked))) eqn:Ebody;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  refine (Some {|step_source:=next;step_checked:=SerialSourceStage next_checked;step_parameters:=Eparameters;step_refinement:=_|}).
  apply identical_serial_stages_refine;[exact Eparameters|].
  intros fuel context env memory;exact (source_body_step_execute _ _ Ebody fuel _ _ context _ _ env memory).
Defined.
