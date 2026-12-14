(** Static capture views come from the actual decoded instruction. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixSplit execution.StructuredEquality prefix.PrefixExecution readonly.ReadonlyRegion.
Import ListNotations.
Record source_capture_view:={
 capture_condition:nat;capture_results:list nat;capture_types:list runtime_type;
 capture_prefix:list structured_instruction;capture_operands:list nat
}.
Definition capture_region view:=fold_right RegionDo(RegionEnd YieldExit(capture_operands view))(capture_prefix view).
Definition capture_instruction view:=IfInstruction(capture_condition view)(capture_results view)(capture_types view)(capture_region view)(capture_region view).
Definition decode_source_capture instruction:option source_capture_view:=match instruction with
 |IfInstruction condition results types yes no=>if structured_region_eq_dec yes no then
 let '(prefix,rest):=readonly_prefix_split yes in match rest with
 |RegionEnd YieldExit operands=>Some{|capture_condition:=condition;capture_results:=results;capture_types:=types;
 capture_prefix:=prefix;capture_operands:=operands|}|_=>None end else None
 |_=>None end.
Theorem decoded_source_capture_exact:forall instruction view,
 decode_source_capture instruction=Some view->instruction=capture_instruction view/\forallb readonly_primitiveb(capture_prefix view)=true.
Proof.
 intros instruction view Decode;destruct instruction;cbn[decode_source_capture]in Decode;try discriminate.
 destruct(structured_region_eq_dec yes no)as[Same|Different];[subst no|discriminate].
 destruct(readonly_prefix_split yes)as[prefix rest]eqn:Split.
 destruct rest as[kind operands|head tail];[|discriminate];destruct kind;[|discriminate].
 injection Decode as <-;split.
 - unfold capture_instruction,capture_region;cbn;rewrite <-(readonly_prefix_split_exact _ _ _ Split);reflexivity.
 - eapply readonly_prefix_split_checked;exact Split.
Qed.
Theorem completed_identical_if:forall iw cfg context fuel condition results types body env memory local final,
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (IfInstruction condition results types body body)env memory=Returned(local,final)->
 exists values,eval_region_in_context fuel iw cfg context YieldExit types body env memory=Returned(values,final)/\
 bind_runtime_values env results values=Returned local.
Proof.
 intros iw cfg context fuel condition results types body env memory local final Execute.
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar env condition)as[value|reason| |reason|reason]eqn:Condition;cbn[bind_execution]in Execute;try discriminate.
 unfold bind_instruction_results,eval_runtime_if,eval_typed_if in Execute.
 destruct(scalar_arguments_check iw[Integer W1][value]);[|discriminate].
 destruct value as[ty bits|ty];[|discriminate].
 destruct(bits=?0)%Z;cbn beta iota in Execute;
 destruct(eval_region_in_context fuel iw cfg context YieldExit types body env memory)as[[values state]|reason| |reason|reason]eqn:Body;
 cbn[check_typed_region_result bind_execution]in Execute;try discriminate;
 destruct(runtime_arguments_check iw types values);cbn[bind_execution]in Execute;try discriminate;
 destruct(bind_runtime_values env results values)as[after|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate;
 injection Execute as <- <-;exists values;auto.
Qed.
Theorem completed_source_capture:forall iw cfg context fuel instruction view env memory local final,
 decode_source_capture instruction=Some view->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory=Returned(local,final)->
 exists remaining inner values,
 eval_instruction_prefix fuel iw cfg context(capture_prefix view)env memory=Returned(remaining,(inner,memory))/\
 lookup_bindings inner(capture_operands view)=Returned values/\
 bind_runtime_values env(capture_results view)values=Returned local/\final=memory.
Proof.
 intros iw cfg context fuel instruction view env memory local final Decode Execute.
 destruct(decoded_source_capture_exact _ _ Decode)as[Shape Readonly];subst instruction.
 destruct(completed_identical_if _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[values[Body Bind]].
 unfold capture_region in Body.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Body)as[remaining[inner[state[Prefix End]]]].
 assert(Same:state=memory)by(eapply readonly_prefix_memory;[exact Readonly|exact Prefix]);subst state.
 destruct remaining as[|remaining];cbn[eval_region_in_context]in End;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in End;try discriminate.
 cbn[exit_eqb]in End.
 destruct(lookup_bindings inner(capture_operands view))as[out|reason| |reason|reason]eqn:Outputs;
 cbn[check_runtime_region_result check_typed_region_result bind_execution]in End;try discriminate.
 destruct(runtime_arguments_check iw(capture_types view)out);cbn[bind_execution]in End;try discriminate.
 injection End as <- <-;exists(S remaining),inner,out;repeat split;assumption||reflexivity.
Qed.
