(** Lift an equality of caller bytes for an actual device run to the source
    stage observation. Serial source admission supplies the terminating run. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence FiniteMemory KernelArguments LaunchContext
  NormalizedInvocation SourceInitialization SerialInvocation Invocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource GridSourceRefinement.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.admission Require Import SourceAdmission.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  CompleteRefinement SerialRefinement LaunchRefinement.
Import ListNotations.

Theorem rnn_serial_grid_outcome : forall target first second selector schema
 (before:checked_serial_source target first selector schema) plan (device:grid_launch -> byte_memory -> byte_memory -> Prop),
 let kernel:=serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ before) in
 (forall values entries arguments serial_final instances decoded ps init counter final,
 let input:=serial_input values entries in
 let invocation:=grid_launch_input plan input instances in
 let launch:=grid_source_launch target decoded ps invocation counter in
 decoded_input_contract target kernel schema input -> caller_globalsb entries=true ->
 attach_arguments (decoded_function_parameters kernel) values=Returned arguments ->
 eval_region_in_context (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before)))
   (source_contract_index target) (source_contract_memory target)
   (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
   (decoded_body (decoded_function_region kernel)) (argument_environment arguments) (listed_memory entries)=Returned ([],serial_final) ->
 prepare_grid_invocation target second selector invocation=Returned (decoded,ps,init) ->
 grid_runtime_contract launch init -> device launch init final ->
 byte_memory_equiv (caller_result input serial_final) (caller_result input final)) ->
 forall input memory,launch_caller_contract target kernel schema input ->
 grid_source_outcome target second selector plan device input memory ->
 source_stage_outcome _ _ _ _ (SerialSourceStage before) input memory.
Proof.
 intros target first second selector schema before plan device kernel Bytes input memory
   [values[entries[-> [Contract Globals]]]] [instances[decoded[ps[init[counter[final[Prep [Runtime[Run Observed]]]]]]]]].
 destruct (serial_source_prepared_unbound _ _ _ _ before _ _ Contract Globals)
   as [prepared[arguments[_[Attach _]]]].
 destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ before))
   as [_[_[_[_[_[_[_[_[Launch _]]]]]]]]].
 destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ before))
   _ _ _ _ Contract Attach (serial_execution_context_checked _ Launch)) as [sf[Exec _]].
 pose proof (Bytes values entries arguments sf instances decoded ps init counter final Contract Globals Attach Exec Prep Runtime Run) as Equal.
 destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage before) (serial_input values entries)
   ltac:(exists values,entries;split;[reflexivity|split;assumption])) as [reference Source].
 pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ before _ _ _ _ _ _
   Contract Globals Attach Exec Source) as Serial.
 eapply source_stage_outcome_stable;[|exact Source].
 eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Serial|].
 eapply byte_memory_equiv_trans;[exact Equal|exact Observed].
Qed.
