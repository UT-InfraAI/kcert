(** Executed loads can be compared inside one unchanged readonly memory. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints execution.StructuredBindingFrame prefix.ScalarPrefixProvenance readonly.ReadonlyRegion affine.AffineScalarEvaluation affine.AffineValueRelations rewrite.ScalarReplayFacts.
Import ListNotations.
Definition source_read iw cfg context memory env view indices:=
 bind_execution(lookup_runtime_view env view)(fun descriptor=>
 bind_execution(lookup_scalars env indices)(fun args=>
 eval_runtime_memref_load iw cfg(execution_access_context context)memory descriptor args)).
Record source_load_fact:={load_fact_result:nat;load_fact_view:nat;load_fact_indices:list nat}.
Definition source_load_models iw cfg context memory facts env:=forall fact,In fact facts->
 exists value,source_read iw cfg context memory env(load_fact_view fact)(load_fact_indices fact)=Returned value/\
 env(load_fact_result fact)=Some value.
Theorem source_read_frame:forall iw cfg context memory before after view indices value,
 existing_bindings_preserved before after->source_read iw cfg context memory before view indices=Returned value->
 source_read iw cfg context memory after view indices=Returned value.
Proof.
 intros iw cfg context memory before after view indices value Frame Read.
 unfold source_read in Read|-*.
 unfold lookup_runtime_view in Read|-*.
 destruct(before view)as[binding|]eqn:View;try discriminate.
 rewrite(Frame _ _ View).
 destruct binding;cbn[bind_execution]in Read|-*;try discriminate;
 destruct(lookup_scalars before indices)as[args|reason| |reason|reason]eqn:Args;cbn[bind_execution]in Read;try discriminate;
 rewrite(lookup_scalars_existing_transport _ _ _ _ Frame Args);exact Read.
Qed.
Theorem source_load_models_frame:forall iw cfg context memory facts before after,
 source_load_models iw cfg context memory facts before->existing_bindings_preserved before after->
 source_load_models iw cfg context memory facts after.
Proof.
 intros iw cfg context memory facts before after Models Frame fact Member.
 destruct(Models fact Member)as[value[Read Binding]];exists value;split.
 - eapply source_read_frame;eassumption.
 - eapply Frame;exact Binding.
Qed.
Theorem successful_source_load:forall iw cfg context fuel run result view indices env memory local final,
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view indices)env memory=Returned(local,final)->
 final=memory/\exists value,source_read iw cfg context memory env view indices=Returned value/\local result=Some value.
Proof.
 intros iw cfg context fuel run result view indices env memory local final Execute.
 unfold eval_instruction_in_context in Execute.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_runtime_view env view)as[descriptor|reason| |reason|reason]eqn:View;cbn[bind_execution]in Execute;try discriminate.
 destruct(lookup_scalars env indices)as[args|reason| |reason|reason]eqn:Indices;cbn[bind_execution]in Execute;try discriminate.
 destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory descriptor args)as[value|reason| |reason|reason]eqn:Value;
 cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh env result value)as[next|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;split;[reflexivity|exists value;split].
 - unfold source_read;rewrite View;cbn[bind_execution];rewrite Indices;cbn[bind_execution];exact Value.
 - eapply bind_fresh_lookup;exact Bind.
Qed.
Theorem advance_source_load_sound:forall iw cfg context memory facts env result view indices fuel run local final,
 source_load_models iw cfg context memory facts env->
 eval_instruction_in_context iw cfg context fuel run(LoadInstruction result view indices)env memory=Returned(local,final)->
 source_load_models iw cfg context final({|load_fact_result:=result;load_fact_view:=view;load_fact_indices:=indices|}::facts)local.
Proof.
 intros iw cfg context memory facts env result view indices fuel run local final Models Execute.
 pose proof(structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Execute)as Frame.
 destruct(successful_source_load _ _ _ _ _ _ _ _ _ _ _ _ Execute)as[Same[value[Read Binding]]];subst final.
 intros fact[New|Old].
 - subst fact;exists value;split;[eapply source_read_frame;eassumption|exact Binding].
 - eapply source_load_models_frame;[exact Models|exact Frame|exact Old].
Qed.
Definition source_load_equalb affine aliases first_view first_indices second_view second_indices:=
 Nat.eqb first_view second_view&&source_operands_equalb affine aliases first_indices second_indices.
Theorem source_load_equalb_sound:forall affine aliases first_view first_indices second_view second_indices iw cfg context memory row column env,
 source_load_equalb affine aliases first_view first_indices second_view second_indices=true->
 typed_affine_models row column affine env->source_binding_aliases aliases env->
 source_read iw cfg context memory env first_view first_indices=source_read iw cfg context memory env second_view second_indices.
Proof.
 intros affine aliases first_view first_indices second_view second_indices iw cfg context memory row column env Checked Models Aliases.
 unfold source_load_equalb in Checked;apply Bool.andb_true_iff in Checked as[View Indices].
 apply Nat.eqb_eq in View;subst second_view;unfold source_read.
 rewrite(source_operands_equalb_sound _ _ _ _ _ _ _ Indices Models Aliases);reflexivity.
Qed.
Fixpoint find_source_load_replay history affine aliases view indices:=match history with
 |[]=>None|fact::rest=>if source_load_equalb affine aliases(load_fact_view fact)(load_fact_indices fact)view indices
 then Some(load_fact_result fact)else find_source_load_replay rest affine aliases view indices end.
Theorem find_source_load_replay_sound:forall history affine aliases view indices result iw cfg context memory row column env,
 find_source_load_replay history affine aliases view indices=Some result->
 source_load_models iw cfg context memory history env->typed_affine_models row column affine env->source_binding_aliases aliases env->
 exists value,source_read iw cfg context memory env view indices=Returned value/\env result=Some value.
Proof.
 induction history as[|fact rest IH];intros affine aliases view indices result iw cfg context memory row column env Checked History Models Aliases;
 [discriminate|].
 cbn[find_source_load_replay]in Checked.
 destruct(source_load_equalb affine aliases(load_fact_view fact)(load_fact_indices fact)view indices)eqn:Guard.
 - injection Checked as <-;destruct(History fact ltac:(left;reflexivity))as[value[Read Binding]].
   exists value;split;[|exact Binding].
   rewrite <-(source_load_equalb_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Guard Models Aliases);exact Read.
 - eapply IH;[exact Checked|intros x Member;apply History;right;exact Member|exact Models|exact Aliases].
Qed.
