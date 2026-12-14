(** * Shared certification of forward serial source rewrites.
    The proposal is re-admitted against the original caller contract and must
    keep the parameter list. A pass then supplies only its own check and the
    proof that every complete source execution has a complete candidate run. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  ThreadStep ThreadCorrespondence NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch LaunchRefinement.
From Kcert.Framework Require Import SourcePass SourceStepCheck SerialSourceReintake ForwardSerialRefinement.
Import ListNotations.

(** The premise of [forward_complete_serial_stages_refine]. *)
Definition serial_forward_execution target first second selector schema
    (before:checked_serial_source target first selector schema) (after:checked_serial_source target second selector schema) :=
  forall values entries arguments fuel final,
    input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (source_stage_parameters _ _ _ _ (SerialSourceStage before))) schema values entries ->
    attach_arguments (source_stage_parameters _ _ _ _ (SerialSourceStage before)) values=Returned arguments ->
    eval_region_in_context fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
      (source_stage_body _ _ _ _ (SerialSourceStage before)) (argument_environment arguments) (listed_memory entries)=Returned ([],final) ->
    exists candidate_fuel,eval_region_in_context candidate_fuel (source_contract_index target) (source_contract_memory target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
      (source_stage_body _ _ _ _ (SerialSourceStage after)) (argument_environment arguments) (listed_memory entries)=Returned ([],final).

Definition certify_forward_serial_step target source selector schema
    (serial:checked_serial_source target source selector schema) (next:normalized_module)
    (certify:forall after:checked_serial_source target next selector schema,
      option (serial_forward_execution target source next selector schema serial after))
    : option (source_step target source selector schema (SerialSourceStage serial)).
Proof.
  destruct (reintake_serial_source target source next selector schema serial) as [next_checked|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage serial))
    (checked_parameters _ _ _ _ (SerialSourceStage next_checked))) eqn:Eparameters;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in Eparameters.
  destruct (certify next_checked) as [Forward|];[|exact None].
  refine (Some {|step_source:=next;step_checked:=SerialSourceStage next_checked;step_parameters:=Eparameters;step_refinement:=_|}).
  exact (forward_complete_serial_stages_refine _ _ _ _ _ serial next_checked Eparameters Forward).
Defined.
