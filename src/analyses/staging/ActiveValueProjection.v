(** Project an actually completed carry family onto the actual active source
    reads. Inactive carries never supply a Store value. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import staging.DeferredMemberStores.
Import ListNotations.
Definition selected_carry_values{I V}(keep:I->bool)(indices:list I)(values:list V):=
 map snd(filter(fun pair=>keep(fst pair))(combine indices values)).
Lemma selected_carries_have_actual_runs{I V}:forall(R:I->V->Prop)keep indices values,
 Forall2 R indices values->
 Forall2(fun index value=>R index value/\keep index=true)(filter keep indices)(selected_carry_values keep indices values).
Proof.
 intros R keep indices values Runs;induction Runs as[|index value indices values Run Tail IH];[constructor|].
 unfold selected_carry_values in *;cbn[combine filter fst snd map].
 destruct(keep index)eqn:Active;[constructor;[split;assumption|exact IH]|exact IH].
Qed.
Lemma completed_deferred_reads_have_components{A}:forall members memory(values:list A),
 read_member_values members memory=Returned values->Forall2(fun member value=>deferred_read member memory=Returned value)members values.
Proof.
 induction members as[|member members IH];intros memory values Read.
 - cbn[read_member_values]in Read;injection Read as <-;constructor.
 - cbn[read_member_values]in Read.
   destruct(deferred_read member memory)as[value|reason| |reason|reason]eqn:Head;cbn[bind_execution]in Read;try discriminate.
   destruct(read_member_values members memory)as[following|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Read;try discriminate.
   injection Read as <-;constructor;[exact Head|apply IH;exact Tail].
Qed.
Theorem active_read_values_are_exact_selected_carries{I P V}:forall(R:I->V->Prop)(keep:I->bool)(point:I->P)
 (read:P->execution_outcome(list V))indices values source_values,
 Forall2 R indices values->
 Forall2(fun coordinate value=>read coordinate=Returned value)(map point(filter keep indices))source_values->
 (forall index private source,R index private->keep index=true->read(point index)=Returned source->source=[private])->
 source_values=map(fun value=>[value])(selected_carry_values keep indices values).
Proof.
 intros R keep point read indices values source_values Runs Reads Coupled.
 pose proof(selected_carries_have_actual_runs R keep indices values Runs)as Selected.
 remember(filter keep indices)as active;remember(selected_carry_values keep indices values)as selected.
 clear Runs Heqactive Heqselected indices values;revert source_values Reads.
 induction Selected as[|index private indices values[Run Active]Tail IH];intros source_values Reads.
 - inversion Reads;reflexivity.
 - inversion Reads as[|coordinate source coordinates sources Read Rest];subst.
   rewrite(Coupled _ _ _ Run Active Read);cbn[map];f_equal;apply IH;exact Rest.
Qed.
Theorem completed_active_deferred_reads_select_actual_carries{I P V}:forall(R:I->V->Prop)(keep:I->bool)(point:I->P)
 (member:P->@deferred_member(list V))indices values memory source_values,
 Forall2 R indices values->
 read_member_values(map member(map point(filter keep indices)))memory=Returned source_values->
 (forall index private source,R index private->keep index=true->deferred_read(member(point index))memory=Returned source->source=[private])->
 source_values=map(fun value=>[value])(selected_carry_values keep indices values).
Proof.
 intros R keep point member indices values memory source_values Runs Reads Coupled.
 eapply(active_read_values_are_exact_selected_carries R keep point(fun coordinate=>deferred_read(member coordinate)memory)indices values source_values);
 [exact Runs| |exact Coupled].
 pose proof(completed_deferred_reads_have_components _ _ _ Reads)as Components.
 remember(map point(filter keep indices))as points;clear Heqpoints Reads.
 revert source_values Components;induction points as[|coordinate points IH];intros source_values Components;
 inversion Components;subst;constructor;auto.
Qed.
