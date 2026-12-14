(** Complete admitted original serial execution has one caller memory outcome. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence KernelArguments Invocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourceStageApi LaunchRefinement.
Import ListNotations.
Theorem admitted_serial_outcomes_are_byte_equivalent :forall target source selector schema
 (initial:checked_serial_source target source selector schema)input first second,
 source_stage_callers _ _ _ _(SerialSourceStage initial)input ->
 source_stage_outcome _ _ _ _(SerialSourceStage initial)input first ->
 source_stage_outcome _ _ _ _(SerialSourceStage initial)input second ->byte_memory_equiv first second.
Proof.
 intros target source selector schema initial input first second[values[entries[Input[Contract Globals]]]]First Second;subst input.
 assert(Check:source_stage_api_input_check _ _ _ _(SerialSourceStage initial)values entries=true).
 { unfold source_stage_api_input_check;apply Bool.andb_true_iff;split;[apply check_input_contract_spec;exact Contract|exact Globals]. }
 destruct(source_stage_api_execute_total _ _ _ _(SerialSourceStage initial)values entries Check)as[final Execute].
 unfold source_stage_api_execute,source_stage_api_run in Execute;rewrite Check in Execute.
 destruct(attach_arguments _ _)as[arguments|reason| |reason|reason]eqn:Attached;try discriminate.
 pose proof(serial_stage_outcome_matches_evaluation _ _ _ _ initial _ _ _ _ _ _ Contract Globals Attached Execute First)as FirstEqual.
 pose proof(serial_stage_outcome_matches_evaluation _ _ _ _ initial _ _ _ _ _ _ Contract Globals Attached Execute Second)as SecondEqual.
 eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact FirstEqual|exact SecondEqual].
Qed.
