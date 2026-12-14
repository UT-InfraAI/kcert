(** Observe the results of the actual static tail prefix with a typed yield.
    The prefix is the original execution; no new source loop or rebinding of
    the already-held tile and carry identities is introduced. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame TerminalValueLoopExecution IterationFootprints.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection.
Import ListNotations.

Theorem actual_prefix_with_typed_yield:forall instructions fuel iw cfg context first memory remaining after final ids types values,
 check_execution_context iw context=Returned tt->(0<remaining)%nat->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(after,final))->
 lookup_bindings after ids=Returned values->runtime_arguments_check iw types values=true->
 eval_region_in_context fuel iw cfg context YieldExit types(fold_right RegionDo(RegionEnd YieldExit ids)instructions)
   first memory=Returned(values,final).
Proof.
 intros instructions fuel iw cfg context first memory remaining after final ids types values Context Positive Prefix Lookup Types.
 rewrite region_prefix_execution,Prefix;cbn[bind_execution].
 destruct remaining as[|remaining];[inversion Positive|].
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb];rewrite Lookup.
 cbn[check_runtime_region_result check_typed_region_result bind_execution];rewrite Types;reflexivity.
Qed.

Lemma carry_nth_error_skipn:forall A(values:list A)count lane,
 nth_error(skipn count values)lane=nth_error values(count+lane).
Proof.
 intros A values;induction values as[|head following IH];intros[|count]lane;cbn;auto.
 - destruct lane;reflexivity.
Qed.
Theorem actual_final_partial_count:forall A(tails full:list A)count,
 List.length tails=count->(count<=List.length full)%nat->
 List.length(tails++skipn count full)=List.length full.
Proof. intros;rewrite length_app,length_skipn;lia. Qed.
Theorem actual_active_tail_projection:forall A(tails full:list A)lane,
 (lane<List.length tails)%nat->
 singleton_carry_projection lane(tails++skipn(List.length tails)full)=singleton_carry_projection lane tails.
Proof.
 intros A tails full lane Lane.
 destruct(nth_error tails lane)as[value|]eqn:Value.
 - rewrite(singleton_projection_at_index _ _ _ _ Value).
   apply singleton_projection_at_index;rewrite nth_error_app1;[exact Value|exact Lane].
 - apply nth_error_None in Value;lia.
Qed.
Theorem actual_inactive_tail_projection:forall A(tails full:list A)lane,
 (List.length tails<=lane<List.length full)%nat->
 singleton_carry_projection lane(tails++skipn(List.length tails)full)=singleton_carry_projection lane full.
Proof.
 intros A tails full lane Lane.
 destruct(nth_error full lane)as[value|]eqn:Value.
 - rewrite(singleton_projection_at_index _ _ _ _ Value).
   apply singleton_projection_at_index;rewrite nth_error_app2 by lia.
   rewrite carry_nth_error_skipn;replace(List.length tails+(lane-List.length tails))%nat with lane by lia;exact Value.
 - apply nth_error_None in Value;lia.
Qed.

Lemma carried_lookup_skipn:forall ids environment values count,
 lookup_bindings environment ids=Returned values->
 lookup_bindings environment(skipn count ids)=Returned(skipn count values).
Proof.
 induction ids as[|head following IH];intros environment values count Lookup.
 - cbn[lookup_bindings]in Lookup;injection Lookup as <-;destruct count;reflexivity.
 - destruct count as[|count];[exact Lookup|].
   cbn[lookup_bindings]in Lookup.
   destruct(environment head)as[binding|];[|discriminate].
   destruct(lookup_bindings environment following)as[rest|reason| |reason|reason]eqn:Rest;
   cbn[bind_execution]in Lookup;try discriminate;injection Lookup as <-.
   cbn[skipn];eapply IH;exact Rest.
Qed.
Lemma carried_lookup_kept:forall ids first after values,
 existing_bindings_preserved first after->lookup_bindings first ids=Returned values->
 lookup_bindings after ids=Returned values.
Proof.
 induction ids as[|head following IH];intros first after values Frame Lookup.
 - cbn[lookup_bindings]in Lookup|-*;exact Lookup.
 - cbn[lookup_bindings]in Lookup|-*.
   destruct(first head)as[binding|]eqn:Known;[|discriminate].
   rewrite(Frame _ _ Known).
   destruct(lookup_bindings first following)as[rest|reason| |reason|reason]eqn:Rest;
   cbn[bind_execution]in Lookup;try discriminate;injection Lookup as <-.
   rewrite(IH first after rest Frame Rest);reflexivity.
Qed.
Lemma carried_lookup_append:forall first second environment left_values right_values,
 lookup_bindings environment first=Returned left_values->lookup_bindings environment second=Returned right_values->
 lookup_bindings environment(first++second)=Returned(left_values++right_values).
Proof.
 induction first as[|head following IH];intros second environment left_values right_values Left Right.
 - cbn[lookup_bindings]in Left;injection Left as <-;exact Right.
 - cbn[lookup_bindings]in Left;cbn[app lookup_bindings].
   destruct(environment head)as[binding|]eqn:Known;[|discriminate].
   destruct(lookup_bindings environment following)as[rest|reason| |reason|reason]eqn:Rest;
   cbn[bind_execution]in Left;try discriminate;injection Left as <-.
   rewrite(IH second environment rest right_values Rest Right);reflexivity.
Qed.

Theorem actual_tail_keeps_the_unmodified_full_results:forall full_ids full_values tail_ids tail_values count
 parent after_full after_tail instructions fuel iw cfg context memory remaining final,
 bind_runtime_values parent full_ids full_values=Returned after_full->
 eval_instruction_prefix fuel iw cfg context instructions after_full memory=Returned(remaining,(after_tail,final))->
 lookup_bindings after_tail tail_ids=Returned tail_values->
 lookup_bindings after_tail(tail_ids++skipn count full_ids)=Returned(tail_values++skipn count full_values).
Proof.
 intros full_ids full_values tail_ids tail_values count parent after_full after_tail instructions fuel iw cfg context memory remaining final
 Bound Prefix Tail.
 apply carried_lookup_append;[exact Tail|].
 eapply carried_lookup_skipn.
 eapply carried_lookup_kept.
 - exact(instruction_prefix_preserves_existing instructions fuel iw cfg context after_full memory remaining after_tail final Prefix).
 -
 eapply successful_runtime_results_readback;exact Bound.
Qed.

Theorem admitted_actual_tail_yield:forall instructions fuel iw cfg context first memory remaining after final ids types facts base,
 check_execution_context iw context=Returned tt->(0<remaining)%nat->
 eval_instruction_prefix fuel iw cfg context instructions first memory=Returned(remaining,(after,final))->
 admission_runtime_operands_check facts ids types=true->
 admission_environment_models iw cfg(execution_access_context context)base facts after->
 exists values,lookup_bindings after ids=Returned values/\runtime_arguments_check iw types values=true/\
 eval_region_in_context fuel iw cfg context YieldExit types(fold_right RegionDo(RegionEnd YieldExit ids)instructions)
   first memory=Returned(values,final).
Proof.
 intros instructions fuel iw cfg context first memory remaining after final ids types facts base Context Positive Prefix Checked Models.
 destruct(admission_runtime_operands_sound ids types iw cfg(execution_access_context context)base facts after Checked Models)
   as[values[Lookup Types]].
 apply defined_runtime_arguments_checked in Types.
 exists values;split;[exact Lookup|];split;[exact Types|].
 eapply actual_prefix_with_typed_yield;[exact Context|exact Positive|exact Prefix|exact Lookup|exact Types].
Qed.
