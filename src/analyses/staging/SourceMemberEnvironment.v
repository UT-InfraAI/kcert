(** * Move source induction/carry bindings across independent row setup.
    Agreement includes absent bindings. The scope excludes only the source
    bindings deliberately delayed until after setup, not arbitrary reads. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment scheduling.ScopedIdentityAgreement
 scheduling.ScopedIdentityExecution readonly.ReadonlySetup readonly.ReadonlyPrefixReadSetTransport
 execution.StructuredBindingFrame execution.RuntimeResultReadFrames.
Import ListNotations.
Theorem scoped_source_setup_complete : forall instructions scope iw cfg context first second memory local final,
 Forall(scoped_structured_instruction scope)instructions->environments_agree_in_scope scope first second->
 eval_readonly_setup iw cfg context instructions first memory=Returned(local,final)->
 exists after,eval_readonly_setup iw cfg context instructions second memory=Returned(after,final)/\
 environments_agree_in_scope scope local after.
Proof.
 induction instructions as[|instruction rest IH];intros scope iw cfg context first second memory local final Scoped Agree Execute.
 - cbn[eval_readonly_setup]in Execute;injection Execute as <- <-;exists second;split;[reflexivity|exact Agree].
 - inversion Scoped as[|head tail Head Tail];subst.
   cbn[eval_readonly_setup]in Execute|-*.
   destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction first memory)
   as[[middle state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   destruct(scoped_instruction_complete scope iw cfg context 0 no_nested_runner no_nested_runner instruction first second memory middle state
    Head Agree ltac:(intros expected types body env other current values written Body Agreement Run;discriminate Run)Step)
    as[mapped[Mapped Agreement]].
   rewrite Mapped;cbn[bind_execution];eapply IH;[exact Tail|exact Agreement|exact Execute].
Qed.

Theorem readonly_setup_constructs_actual_region : forall instructions fuel iw cfg context expected types following first local memory values final,
 check_execution_context iw context=Returned tt->forallb readonly_setup_instructionb instructions=true->
 eval_readonly_setup iw cfg context instructions first memory=Returned(local,memory)->
 eval_region_in_context fuel iw cfg context expected types following local memory=Returned(values,final)->
 eval_region_in_context(length instructions+fuel)iw cfg context expected types(fold_right RegionDo following instructions)
  first memory=Returned(values,final).
Proof.
 induction instructions as[|instruction rest IH];intros fuel iw cfg context expected types following first local memory values final
 Context Readonly Setup Execute.
 - cbn[eval_readonly_setup]in Setup;injection Setup as <-;exact Execute.
 - cbn[forallb]in Readonly;apply Bool.andb_true_iff in Readonly as[Head Tail].
   cbn[eval_readonly_setup]in Setup.
   destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction first memory)
   as[[middle state]|reason| |reason|reason]eqn:Instruction;cbn[bind_execution]in Setup;try discriminate.
   pose proof(readonly_setup_instruction_memory _ _ _ _ _ _ _ _ _ _ Context Head Instruction)as Memory;subst state.
   change(bind_execution(check_execution_context iw context)(fun _=>
    bind_execution(eval_instruction_in_context iw cfg context(length rest+fuel)(eval_region_in_context(length rest+fuel)iw cfg context)instruction first memory)
    (fun '(after,written)=>eval_region_in_context(length rest+fuel)iw cfg context expected types
     (fold_right RegionDo following rest)after written))=Returned(values,final)).
   rewrite Context;cbn[bind_execution].
   rewrite(readonly_setup_instruction_runner_independent instruction iw cfg context(length rest+fuel)0
    (eval_region_in_context(length rest+fuel)iw cfg context)no_nested_runner first memory Head),Instruction;cbn[bind_execution].
   eapply IH;[exact Context|exact Tail|exact Setup|exact Execute].
Qed.
Lemma scope_frame_runtime_bindings : forall scope ids values first after,
 (forall id,scope id->~In id ids)->bind_runtime_values first ids values=Returned after->
 environments_agree_in_scope scope first after.
Proof.
 intros scope ids values first after Separate Bind id Included;symmetry.
 eapply bind_runtime_values_outside_ids;[exact Bind|apply Separate;exact Included].
Qed.
Theorem same_head_binding_preserves_scope : forall scope first second head first_ids second_ids value first_values second_values first_local second_local,
 environments_agree_in_scope scope first second->
 (forall id,scope id->~In id(first_ids++second_ids))->
 bind_runtime_values first(head::first_ids)(value::first_values)=Returned first_local->
 bind_runtime_values second(head::second_ids)(value::second_values)=Returned second_local->
 environments_agree_in_scope scope first_local second_local.
Proof.
 intros scope first second head first_ids second_ids value first_values second_values first_local second_local
 Agree Separate First Second id Included.
 destruct(Nat.eq_dec id head)as[->|Different].
 - rewrite(bind_runtime_head_lookup _ _ _ _ _ _ First),(bind_runtime_head_lookup _ _ _ _ _ _ Second);reflexivity.
 - rewrite(bind_runtime_values_outside_ids _ _ _ _ First id
   ltac:(intros[Equal|Inside];[congruence|apply(Separate id Included);apply in_or_app;left;exact Inside])).
   rewrite(bind_runtime_values_outside_ids _ _ _ _ Second id
   ltac:(intros[Equal|Inside];[congruence|apply(Separate id Included);apply in_or_app;right;exact Inside])).
   apply Agree;exact Included.
Qed.
Lemma actual_result_bindings_agree : forall ids first values after second,
 bind_runtime_values first ids values=Returned after->lookup_bindings second ids=Returned values->
 forall id,In id ids->after id=second id.
Proof.
 induction ids as[|head rest IH];intros first[|value values]after second Bind Lookup id Member;
 cbn[bind_runtime_values]in Bind;try discriminate;[contradiction|].
 destruct(bind_fresh first head value)as[middle|reason| |reason|reason]eqn:Head;
 cbn[bind_execution]in Bind;try discriminate.
 cbn[lookup_bindings]in Lookup;destruct(second head)as[found|]eqn:Found;[|discriminate].
 destruct(lookup_bindings second rest)as[remaining|reason| |reason|reason]eqn:Rest;
 cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as <- <-;destruct Member as[<-|Member].
 - rewrite Found;eapply bind_runtime_values_preserves_existing;[exact Bind|eapply bind_fresh_lookup;exact Head].
 - eapply IH;[exact Bind|exact Rest|exact Member].
Qed.
Theorem finish_delayed_source_bindings : forall bound ids values first second after,
 environments_agree_in_scope(fun id=>(id<bound)%nat/\~In id ids)first second->
 bind_runtime_values first ids values=Returned after->lookup_bindings second ids=Returned values->
 environments_agree_below bound after second.
Proof.
 intros bound ids values first second after Agree Bind Lookup id Below.
 destruct(in_dec Nat.eq_dec id ids)as[Member|Missing].
 - eapply actual_result_bindings_agree;eassumption.
 - rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind id Missing);apply Agree;split;assumption.
Qed.
