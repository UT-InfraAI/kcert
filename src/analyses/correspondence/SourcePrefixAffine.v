(** * Affine SSA facts from an actual source instruction prefix. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution memory.IndexProvenance mapping.OutputFoldAccess execution.StructuredBindingFrame prefix.PurePrefix prefix.ConstantPrefixBindings.
Import ListNotations.
Theorem actual_source_prefix_affine_models:forall instructions fuel iw cfg context row column facts first memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(local,final))->
 affine_environment_models iw row column facts first ->
 affine_environment_models iw row column(affine_prefix_facts facts instructions)local.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context row column facts first memory remaining local final Prefix Models.
 - cbn[eval_instruction_prefix]in Prefix;inversion Prefix;subst;exact Models.
 - cbn[eval_instruction_prefix]in Prefix.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Prefix;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction first memory)
     as[[after state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Prefix;try discriminate.
   eapply IH;[exact Prefix|]. eapply structured_affine_instruction_facts_sound;[exact Models|exact Step].
Qed.

Theorem actual_source_pure_prefix_execution:forall instructions fuel iw cfg context first memory remaining local final,
 forallb pure_prefix_instruction instructions=true ->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(local,final))->
 eval_pure_prefix iw context instructions first=Returned local /\final=memory.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context first memory remaining local final Pure Prefix.
 - cbn[eval_instruction_prefix]in Prefix;inversion Prefix;subst;auto.
 - cbn in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_instruction_prefix]in Prefix.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Prefix;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head)in Prefix.
   destruct(eval_pure_instruction iw context instruction first)as[after|reason| |reason|reason]eqn:Step;
     cbn[bind_execution]in Prefix;try discriminate.
   destruct(IH _ _ _ _ _ _ _ _ _ Tail Prefix)as[Following Memory];split;[cbn[eval_pure_prefix];rewrite Step;exact Following|exact Memory].
Qed.
Theorem checked_actual_source_index_constant:forall prefix fuel iw cfg context first memory remaining local final id value,
 forallb pure_prefix_instruction prefix=true ->prefix_has_index_constant prefix id value=true ->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(local,final))->
 local id=Some(ScalarBinding(make_bits iw Index value)).
Proof.
 intros;destruct(actual_source_pure_prefix_execution _ _ _ _ _ _ _ _ _ _ H H1)as[Pure _].
 eapply checked_prefix_constant_runtime;[exact H0|exact Pure].
Qed.
