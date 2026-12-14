(** Reconstruct the scoped static loop body from the actual source setup.
    The binding concatenation law works for mixed runtime carried values. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.ScopedReadonlyLoopFusion execution.TerminalValueLoopExecution.
Import ListNotations.
Lemma fusion_bind_runtime_values_append:forall ids values,
 length ids=length values->forall parent tail rest,
 bind_runtime_values parent(ids++tail)(values++rest)=
 bind_execution(bind_runtime_values parent ids values)(fun local=>bind_runtime_values local tail rest).
Proof.
 induction ids as[|id ids IH];intros[|value values]Length parent tail rest;cbn[length]in Length;try discriminate.
 - reflexivity.
 - cbn[app bind_runtime_values];destruct(bind_fresh parent id value)as[local|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   apply IH;lia.
Qed.
Theorem fusion_static_loop_from_bound_source:forall fuel iw cfg context parent captured static local types body induction arguments
 lower upper step values memory out final,
 bind_runtime_values parent captured static=Returned local->
 eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context local induction arguments types body)
 lower upper step values memory=Returned(out,final)->
 eval_runtime_for fuel iw types(static_scoped_loop_body fuel iw cfg context parent(captured++induction::arguments)static types body)
 lower upper step values memory=Returned(out,final).
Proof.
 intros fuel iw cfg context parent captured static local types body induction arguments lower upper step values memory out final Bound Run.
 assert(Length:length captured=length static).
 { symmetry;eapply lookup_bindings_length;eapply successful_runtime_results_readback;exact Bound. }
 eapply typed_for_evaluation_checked_transport with(first:=ordinary_terminal_loop_body fuel iw cfg context local induction arguments types body)
 (source_fuel:=fuel);[lia| |exact Run].
 intros iv carried current next after Typed Execute.
 unfold static_scoped_loop_body;rewrite(fusion_bind_runtime_values_append _ _ Length),Bound;cbn[bind_execution];exact Execute.
Qed.
Theorem completed_source_for_static_captures:forall fuel iw cfg context parent captured static local
 lower_id upper_id step_id induction arguments initial results types body memory after final,
 check_execution_context iw context=Returned tt->bind_runtime_values parent captured static=Returned local->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
 (ForInstruction lower_id upper_id step_id induction arguments initial results types body)local memory=Returned(after,final)->
 exists lower upper step values out,
 lookup_scalar local lower_id=Returned lower/\lookup_scalar local upper_id=Returned upper/\lookup_scalar local step_id=Returned step/\
 lookup_bindings local initial=Returned values/\
 eval_runtime_for fuel iw types(static_scoped_loop_body fuel iw cfg context parent(captured++induction::arguments)static types body)
 lower upper step values memory=Returned(out,final)/\bind_runtime_values local results out=Returned after.
Proof.
 intros fuel iw cfg context parent captured static local lower_id upper_id step_id induction arguments initial results types body memory after final
 Context Bound Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 destruct(lookup_scalar local lower_id)as[lower|reason| |reason|reason]eqn:Lower;cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar local upper_id)as[upper|reason| |reason|reason]eqn:Upper;cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalar local step_id)as[step|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_bindings local initial)as[values|reason| |reason|reason]eqn:Initial;cbn[bind_execution]in Execute;try discriminate.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
 unfold bind_instruction_results in Execute.
 change(bind_execution(eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context local induction arguments types body)
 lower upper step values memory)(fun '(out,state)=>bind_execution(bind_runtime_values local results out)(fun next=>Returned(next,state)))=Returned(after,final))in Execute.
 destruct(eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context local induction arguments types body)
 lower upper step values memory)as[[out state]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values local results out)as[next|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-.
 exists lower,upper,step,values,out;repeat split;try assumption.
 eapply fusion_static_loop_from_bound_source;[exact Bound|exact Run].
Qed.
