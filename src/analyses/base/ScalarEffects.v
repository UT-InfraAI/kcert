(** * Complete scalar-only regions preserve every memory cell.
    The result concerns successful completion, not equal interpreter budgets.
    Admission remains a separate prerequisite for transformation consumers. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.AnalysisInterface admission.AdmissionQueries.
Import ListNotations.

Fixpoint scalar_return_sequence_check region := match region with
  | RegionEnd ReturnExit []=>true
  | RegionDo instruction following=>match instruction_effect instruction with
      | Some ScalarEffect=>scalar_return_sequence_check following | _=>false end
  | _=>false end.
Theorem completed_scalar_sequence_memory : forall region fuel iw cfg context env memory final,
  scalar_return_sequence_check region=true ->
  eval_region_in_context fuel iw cfg context ReturnExit [] region env memory=Returned ([],final) -> final=memory.
Proof.
  induction region as [kind ids|instruction following IH];intros fuel iw cfg context env memory final Hcheck E.
  - destruct kind,ids;cbn in Hcheck;try discriminate.
    destruct fuel;cbn [eval_region_in_context] in E;
      destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    inversion E;reflexivity.
  - cbn [scalar_return_sequence_check] in Hcheck.
    destruct (instruction_effect instruction) as [[| |]|] eqn:Heffect;try discriminate.
    destruct fuel;cbn [eval_region_in_context] in E;
      destruct (check_execution_context _ _) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
    destruct (eval_instruction_in_context _ _ _ _ _ _ _ _) as [[local state]|reason| |reason|reason] eqn:Estep;
      cbn [bind_execution] in E;try discriminate.
    assert (Estate:state=memory).
    { eapply scalar_effect_preserves_memory;[exact Heffect|exact Estep]. }
    subst state;eapply IH;eassumption.
Qed.
