(** Actual load/scalar/floating execution sequence for a readonly generated region. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR RuntimeMemory ExecutionOutcome ScalarSemantics FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses Require Import prefix.PrefixExecution execution.StructuredBindingFrame halfdot.GuardedHalfDotTailExecution halfdot.HalfDotExecution.
Import ListNotations.
Inductive actual_read_compute_sequence iw cfg owner memory : list structured_instruction ->runtime_environment ->runtime_environment ->Prop :=
| ActualReadComputeEnd : forall env,actual_read_compute_sequence iw cfg owner memory []env env
| ActualReadComputeLoad : forall result view indices rest env local final source args value,
 lookup_runtime_view env view=Returned source ->lookup_scalars env indices=Returned args ->
 eval_runtime_memref_load iw cfg owner memory source args=Returned value ->bind_fresh env result value=Returned local ->
 actual_read_compute_sequence iw cfg owner memory rest local final ->
 actual_read_compute_sequence iw cfg owner memory(LoadInstruction result view indices::rest)env final
| ActualReadComputeScalar : forall result op operands rest env local final args value,
 lookup_scalars env operands=Returned args ->eval_scalar iw op args=Returned value ->
 bind_fresh env result(ScalarBinding value)=Returned local ->actual_read_compute_sequence iw cfg owner memory rest local final ->
 actual_read_compute_sequence iw cfg owner memory(ScalarInstruction result op operands::rest)env final
| ActualReadComputeFloat : forall result op operands rest env local final args value,
 lookup_bindings env operands=Returned args ->eval_floating iw op args=Returned value ->
 bind_fresh env result value=Returned local ->actual_read_compute_sequence iw cfg owner memory rest local final ->
 actual_read_compute_sequence iw cfg owner memory(FloatingInstruction result op operands::rest)env final.
(** Declared hardware arithmetic is excluded: the sequence has no hardware model (#370). *)
Definition read_compute_instructionb instruction := match instruction with
 |LoadInstruction _ _ _|ScalarInstruction _ _ _=>true
 |FloatingInstruction _ operation _=>negb(floating_operation_hardware operation)|_=>false end.
Lemma actual_load_instruction_result : forall iw cfg context fuel run id view indices env memory local final,
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction id view indices)env memory=Returned(local,final)->
 final=memory /\exists source args value,lookup_runtime_view env view=Returned source /\lookup_scalars env indices=Returned args /\
 eval_runtime_memref_load iw cfg(execution_access_context context)memory source args=Returned value /\bind_fresh env id value=Returned local.
Proof.
 intros iw cfg context fuel run id view indices env memory local final Execute;unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_runtime_view env view)as[source|reason| |reason|reason]eqn:View;cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory source args)as[value|reason| |reason|reason]eqn:Read;
 cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh env id value)as[next|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;split;[reflexivity|exists source,args,value;repeat split;assumption].
Qed.
Theorem actual_read_compute_prefix_sequence : forall instructions fuel iw cfg context env memory remaining local final,
 forallb read_compute_instructionb instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 actual_read_compute_sequence iw cfg(execution_access_context context)memory instructions env local /\final=memory.
Proof.
 induction instructions as[|instruction rest IH];intros fuel iw cfg context env memory remaining local final Checked Execute.
 - cbn[eval_instruction_prefix]in Execute;inversion Execute;split;[constructor|reflexivity].
 - apply Bool.andb_true_iff in Checked as[Head Tail];cbn[eval_instruction_prefix]in Execute.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   destruct instruction;cbn[read_compute_instructionb]in Head;try discriminate.
   + destruct(scalar_instruction_execution_result _ _ _ _ _ _ _ _ _ _ _ _ Step)as[-> [args[value[Lookup[Evaluate Bind]]]]].
     destruct(IH _ _ _ _ _ _ _ _ _ Tail Execute)as[Sequence Memory];split;[econstructor;eassumption|exact Memory].
   + destruct(actual_load_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step)as[-> [source[args[value[View[Lookup[Read Bind]]]]]]].
     destruct(IH _ _ _ _ _ _ _ _ _ Tail Execute)as[Sequence Memory];split;[econstructor;eassumption|exact Memory].
   + destruct(floating_instruction_result _ _ _ _ _ _ _ _ _ _ _ _ Step)as[-> [args[value[Lookup[Evaluate[Bind _]]]]]].
     rewrite(eval_floating_in_non_hardware _ _ _ _(proj1(Bool.negb_true_iff _)Head))in Evaluate.
     destruct(IH _ _ _ _ _ _ _ _ _ Tail Execute)as[Sequence Memory];split;[econstructor;eassumption|exact Memory].
Qed.
Theorem actual_read_compute_preserves_existing : forall iw cfg owner memory instructions env local,
 actual_read_compute_sequence iw cfg owner memory instructions env local ->
 forall id value,env id=Some value ->local id=Some value.
Proof.
 intros iw cfg owner memory instructions env local Sequence;induction Sequence;intros id held Known;[exact Known| | |].
 all:apply IHSequence;eapply bind_fresh_preserves_known;eassumption.
Qed.
