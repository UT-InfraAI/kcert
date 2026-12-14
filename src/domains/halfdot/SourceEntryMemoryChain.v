(** Whole memory properties from actual original empty-carried loop traces.
    The chain follows the recorded before/after memories in source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import halfdot.SerialOutputFoldSourceFocus.
Import ListNotations.
Open Scope Z_scope.
Definition source_entry_headers_frame slots entry:=
 memory_headers_equiv(source_entry_before entry)(source_entry_after entry)/\
 memory_framing slots(source_entry_before entry)(source_entry_after entry).
Theorem actual_empty_source_loop_headers_frame:forall iw body lower upper first entries final slots,
 empty_source_loop_trace iw body lower upper first entries final->Forall(source_entry_headers_frame slots)entries->
 memory_headers_equiv first final/\memory_framing slots first final.
Proof.
 intros iw body lower upper first entries final slots Trace;induction Trace;intros Frames.
 - split;[apply memory_headers_equiv_refl|apply memory_framing_refl].
 - inversion Frames as[|entry rest Current Rest];subst.
   destruct Current as[Headers Frame];cbn[source_entry_before source_entry_after]in Headers,Frame.
   destruct(IHTrace Rest)as[FollowingHeaders FollowingFrame];split.
   + eapply memory_headers_equiv_trans;eassumption.
   + eapply memory_framing_trans;eassumption.
Qed.
Theorem actual_empty_source_loop_preserves_slot:forall iw body lower upper first entries final order slot,
 empty_source_loop_trace iw body lower upper first entries final->
 Forall(fun entry=>floating_slot_value order(source_entry_after entry)slot=floating_slot_value order(source_entry_before entry)slot)entries->
 floating_slot_value order final slot=floating_slot_value order first slot.
Proof.
 intros iw body lower upper first entries final order slot Trace;induction Trace;intros Frames;[reflexivity|].
 inversion Frames as[|entry rest Current Rest];subst;cbn[source_entry_before source_entry_after]in Current.
 rewrite(IHTrace Rest);exact Current.
Qed.
Theorem actual_empty_source_loop_retains_selected_entry_slot:forall iw body lower upper first entries final order slot selected,
 empty_source_loop_trace iw body lower upper first entries final->NoDup(map source_entry_index entries)->In selected entries->
 Forall(fun entry=>source_entry_index entry<>source_entry_index selected->
 floating_slot_value order(source_entry_after entry)slot=floating_slot_value order(source_entry_before entry)slot)entries->
 floating_slot_value order final slot=floating_slot_value order(source_entry_after selected)slot.
Proof.
 intros iw body lower upper first entries final order slot selected Trace;induction Trace;intros Unique Member Frames;[contradiction|].
 inversion Unique as[|index indices Absent TailUnique];subst;inversion Frames as[|entry rest Current Rest];subst.
 destruct Member as[Same|Later].
 - subst selected;apply(actual_empty_source_loop_preserves_slot _ _ _ _ _ _ _ _ _ Trace).
   apply Forall_forall;intros entry InRest.
   rewrite Forall_forall in Rest;apply(Rest entry InRest);intros Equal;apply Absent.
   apply in_map_iff;exists entry;split;[exact Equal|exact InRest].
 - apply IHTrace;assumption.
Qed.
Lemma forall2_source_entry_member:forall A(R:source_loop_entry->A->Prop)entries witnesses entry,
 Forall2 R entries witnesses->In entry entries->exists witness,In witness witnesses/\R entry witness.
Proof.
 intros A R entries witnesses entry Relation;induction Relation;intros Member;[contradiction|].
 destruct Member as[Same|Later];[subst x;exists y;split;[left;reflexivity|exact H]|].
 destruct(IHRelation Later)as[witness[Member Valid]];exists witness;split;[right;exact Member|exact Valid].
Qed.
Lemma actual_empty_source_loop_indices_unique:forall iw body lower upper first entries final,
 empty_source_loop_trace iw body lower upper first entries final->NoDup(map source_entry_index entries).
Proof.
 intros iw body lower upper first entries final Trace;induction Trace;cbn;constructor;[|exact IHTrace].
 intros Member;apply in_map_iff in Member as[entry[Index Member]].
 pose proof(empty_source_loop_entry_range _ _ _ _ _ _ _ _ Trace Member)as Range;rewrite Index in Range;lia.
Qed.
Definition source_collection_entries(outcome:execution_outcome(list source_loop_entry*byte_memory)):=
 match outcome with Returned(entries,_)=>entries|_=>[]end.
Definition source_collection_final default(outcome:execution_outcome(list source_loop_entry*byte_memory)):=
 match outcome with Returned(_,memory)=>memory|_=>default end.
Theorem actual_source_collection_projection_complete:forall count default outcome,
 (match outcome with Returned(entries,_)=>Nat.eqb(List.length entries)count|_=>false end)=true->
 outcome=Returned(source_collection_entries outcome,source_collection_final default outcome)/\
 List.length(source_collection_entries outcome)=count.
Proof.
 intros count default[[entries memory]|r| |r|r]Complete;cbn in Complete;try discriminate.
 split;[reflexivity|apply Nat.eqb_eq;exact Complete].
Qed.
