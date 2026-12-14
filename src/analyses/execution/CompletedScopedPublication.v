(** A completed ordinary scoped publication exposes its real captured body.
    Both If executions and the parent restoration remain visible. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.ScopedRegionApplication execution.TerminalValueLoopExecution.
Import ListNotations.

Theorem completed_scoped_void_application_exposes_body : forall fuel iw cfg context condition arguments input_types operands body root memory after final,
 check_execution_context iw context=Returned tt->lookup_scalar root condition=Returned(Bits(Integer W1)1%Z)->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (scoped_region_application condition arguments input_types operands[][]body[])root memory=Returned(after,final)->
 after=root/\exists body_fuel values captured,
 lookup_bindings root operands=Returned values/\runtime_arguments_check iw input_types values=true/\
 bind_runtime_values root arguments values=Returned captured/\
 eval_region_in_context body_fuel iw cfg context YieldExit[]body captured memory=Returned([],final).
Proof.
 intros fuel iw cfg context condition arguments input_types operands body root memory after final Context Flag Execute.
 unfold scoped_region_application,eval_instruction_in_context in Execute.
 rewrite Context in Execute;cbn[bind_execution]in Execute;rewrite Flag in Execute;cbn[bind_execution]in Execute.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute;
 rewrite scoped_true_scalar_check in Execute;cbn[Z.eqb bind_execution]in Execute.
 destruct(eval_region_in_context fuel iw cfg context YieldExit[]
  (RegionDo(scoped_value_alias condition arguments input_types operands)body)root memory)
  as[[outputs written]|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Execute;try discriminate.
 unfold check_runtime_region_result,check_typed_region_result in Execute;cbn[bind_execution]in Execute.
 destruct(runtime_arguments_check iw[]outputs)eqn:OutTyped;cbn[bind_execution]in Execute;try discriminate.
 destruct outputs;[|discriminate].
 cbn[bind_runtime_values]in Execute;injection Execute as <- <-;split;[reflexivity|].
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Branch;rewrite Context in Branch;cbn[bind_execution]in Branch;try discriminate.
 destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (scoped_value_alias condition arguments input_types operands)root memory)as[[captured state]|reason| |reason|reason]eqn:Alias;
 cbn[bind_execution]in Branch;try discriminate.
 unfold scoped_value_alias,eval_instruction_in_context in Alias;rewrite Context in Alias;cbn[bind_execution]in Alias;
 rewrite Flag in Alias;cbn[bind_execution]in Alias.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Alias;rewrite scoped_true_scalar_check in Alias;
 cbn[Z.eqb bind_execution]in Alias.
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Alias;rewrite Context in Alias;cbn[bind_execution exit_eqb]in Alias;try discriminate.
 destruct(lookup_bindings root operands)as[values|reason| |reason|reason]eqn:Lookup;cbn[bind_execution]in Alias;try discriminate.
 unfold check_runtime_region_result,check_typed_region_result in Alias;cbn[bind_execution]in Alias.
 destruct(runtime_arguments_check iw input_types values)eqn:Typed;cbn[bind_execution]in Alias;
 try rewrite Typed in Alias;cbn[bind_execution]in Alias;try discriminate.
 destruct(bind_runtime_values root arguments values)as[actual|reason| |reason|reason]eqn:Capture;cbn[bind_execution]in Alias;try discriminate.

 injection Alias as <- <-.
 exists(S fuel),values,actual;repeat split;assumption.
Qed.
