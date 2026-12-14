(** * Retain stores while delaying publication of independent readonly dots.
    Read transport and the store frame are separate premises. In the source
    consumer they are discharged by ReadonlyFixedViews from the actual A/B
    loads and the caller's allocation separation. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Section Members.
Context{A:Type}.
Record deferred_member := {
 deferred_read:byte_memory->execution_outcome A;
 deferred_store:A->byte_memory->execution_outcome byte_memory
}.
Fixpoint source_member_sequence members memory:=match members with
 |[]=>Returned memory
 |member::rest=>bind_execution(deferred_read member memory)(fun value=>
  bind_execution(deferred_store member value memory)(fun written=>source_member_sequence rest written))end.
Fixpoint read_member_values members memory:=match members with
 |[]=>Returned[]
 |member::rest=>bind_execution(deferred_read member memory)(fun value=>
  bind_execution(read_member_values rest memory)(fun values=>Returned(value::values)))end.
Fixpoint store_member_values members values memory:=match members,values with
 |[],[]=>Returned memory
 |member::rest,value::remaining=>bind_execution(deferred_store member value memory)
  (fun written=>store_member_values rest remaining written)
 |_,_=>Exhausted end.
Variable agrees:byte_memory->byte_memory->Prop.
Definition deferred_member_read_frame member:=forall first second,
 agrees first second->deferred_read member first=deferred_read member second.
Definition deferred_member_store_frame member:=forall value memory written,
 deferred_store member value memory=Returned written->agrees memory written.
Lemma read_members_frame : forall members first second,
 Forall deferred_member_read_frame members->agrees first second->
 read_member_values members first=read_member_values members second.
Proof.
 induction members as[|member rest IH];intros first second Read Frame;[reflexivity|].
 inversion Read as[|head tail Head Tail];subst.
 cbn[read_member_values];rewrite(Head _ _ Frame),(IH _ _ Tail Frame);reflexivity.
Qed.
Theorem actual_source_members_defer_stores : forall members memory final,
 Forall deferred_member_read_frame members->Forall deferred_member_store_frame members->
 source_member_sequence members memory=Returned final->
 exists values,read_member_values members memory=Returned values/\
 store_member_values members values memory=Returned final.
Proof.
 induction members as[|member rest IH];intros memory final Reads Stores Source.
 - cbn[source_member_sequence]in Source;injection Source as <-;exists[];split;reflexivity.
 - inversion Reads as[|head tail HeadRead TailRead];subst.
   inversion Stores as[|head tail HeadStore TailStore];subst.
   cbn[source_member_sequence]in Source.
   destruct(deferred_read member memory)as[value|reason| |reason|reason]eqn:Read;
   cbn[bind_execution]in Source;try discriminate.
   destruct(deferred_store member value memory)as[written|reason| |reason|reason]eqn:Store;
   cbn[bind_execution]in Source;try discriminate.
   destruct(IH written final TailRead TailStore Source)as[values[ReadRest StoreRest]].
   exists(value::values);split.
   + cbn[read_member_values];rewrite Read;cbn[bind_execution].
     rewrite(read_members_frame _ _ _ TailRead(HeadStore _ _ _ Store)),ReadRest;reflexivity.
   + cbn[store_member_values];rewrite Store;cbn[bind_execution];exact StoreRest.
Qed.
(** Success replay suffices for source refinement. It avoids imposing equal
    failure reasons on memories outside the admitted source/caller domain. *)
Definition deferred_member_read_replay member:=forall first second value,
 agrees first second->deferred_read member second=Returned value->deferred_read member first=Returned value.
Lemma read_members_success_replay : forall members first second values,
 Forall deferred_member_read_replay members->agrees first second->
 read_member_values members second=Returned values->read_member_values members first=Returned values.
Proof.
 induction members as[|member rest IH];intros first second values Reads Agree Source.
 - exact Source.
 - inversion Reads as[|head tail Head Tail];subst.
   cbn[read_member_values]in Source|-*.
   destruct(deferred_read member second)as[value|reason| |reason|reason]eqn:Read;cbn[bind_execution]in Source;try discriminate.
   destruct(read_member_values rest second)as[remaining|reason| |reason|reason]eqn:ReadRest;
    cbn[bind_execution]in Source;try discriminate.
   injection Source as <-;rewrite(Head _ _ _ Agree Read);cbn[bind_execution];rewrite(IH _ _ _ Tail Agree ReadRest);reflexivity.
Qed.
Theorem successful_source_members_defer_stores : forall members memory final,
 Forall deferred_member_read_replay members->Forall deferred_member_store_frame members->
 source_member_sequence members memory=Returned final->
 exists values,read_member_values members memory=Returned values/\
 store_member_values members values memory=Returned final.
Proof.
 induction members as[|member rest IH];intros memory final Reads Stores Source.
 - cbn[source_member_sequence]in Source;injection Source as <-;exists[];split;reflexivity.
 - inversion Reads as[|head tail HeadRead TailRead];subst.
   inversion Stores as[|head tail HeadStore TailStore];subst.
   cbn[source_member_sequence]in Source.
   destruct(deferred_read member memory)as[value|reason| |reason|reason]eqn:Read;
   cbn[bind_execution]in Source;try discriminate.
   destruct(deferred_store member value memory)as[written|reason| |reason|reason]eqn:Store;
   cbn[bind_execution]in Source;try discriminate.
   destruct(IH written final TailRead TailStore Source)as[values[ReadRest StoreRest]].
   pose proof(read_members_success_replay rest memory written values TailRead(HeadStore _ _ _ Store)ReadRest)as Replayed.
   exists(value::values);split.
   + cbn[read_member_values];rewrite Read;cbn[bind_execution];rewrite Replayed;reflexivity.
   + cbn[store_member_values];rewrite Store;cbn[bind_execution];exact StoreRest.
Qed.
End Members.
