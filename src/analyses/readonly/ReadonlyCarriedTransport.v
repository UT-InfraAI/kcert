(** Readonly carried loops can move across effects that retain their read
    allocations. The publication order and all stored values stay exact. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import readonly.ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.

Definition carried_memory_transport{A}(frame:byte_memory->byte_memory->Prop)
 (body:typed_loop_body A):Prop:=
 forall iv carried first second values final,
 frame first second->body iv carried first=Returned(values,final)->
 body iv carried second=Returned(values,second).

Theorem readonly_carried_run_transport{A}:forall fuel iw check(body:typed_loop_body A)frame
 iv upper step carried first second values final,
 readonly_carried_body body->carried_memory_transport frame body->frame first second->
 run_typed_for fuel iw check body iv upper step carried first=Returned(values,final)->
 final=first/\run_typed_for fuel iw check body iv upper step carried second=Returned(values,second).
Proof.
 induction fuel as[|fuel IH];intros iw check body frame iv upper step carried first second values final
 Readonly Transport Frame Run;
 cbn[run_typed_for]in Run|-*;destruct(iv<?upper);try discriminate;
 try(injection Run as Values Memory;subst;auto).
 destruct(signed_index_rangeb iw(iv+step))eqn:Range;[|discriminate].
 destruct(check_typed_region_result check(body iv carried first))as[[next local]|reason| |reason|reason]eqn:Body;
 cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Body)as[Actual Types].
 pose proof(Readonly _ _ _ _ _ Actual)as Memory;subst local.
 pose proof(Transport _ _ _ _ _ _ Frame Actual)as Other.
 rewrite Other;cbn[check_typed_region_result bind_execution];rewrite Types;cbn[bind_execution].
 eapply IH;[exact Readonly|exact Transport|exact Frame|exact Run].
Qed.

Theorem checked_carried_run_length{A}:forall fuel iw check(body:typed_loop_body A)
 iv upper step carried memory values final width,
 length carried=width->(forall next,check next=true->length next=width)->
 run_typed_for fuel iw check body iv upper step carried memory=Returned(values,final)->length values=width.
Proof.
 induction fuel as[|fuel IH];intros iw check body iv upper step carried memory values final width Length Arity Run;
 cbn[run_typed_for]in Run;destruct(iv<?upper);try discriminate;
 try(injection Run as Values Memory;rewrite <-Values;exact Length).
 destruct(signed_index_rangeb iw(iv+step));[|discriminate].
 destruct(check_typed_region_result check(body iv carried memory))as[[next local]|reason| |reason|reason]eqn:Body;
 cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Body)as[Actual Types].
 eapply IH;[apply Arity;exact Types|exact Arity|exact Run].
Qed.

Definition sequential_carried_publications{A} fuel iw(check_first check_second:list A->bool)
 (first second:typed_loop_body A)(publish_first publish_second:list A->byte_memory->execution_outcome byte_memory)
 iv upper step left right memory:=
 bind_execution(run_typed_for fuel iw check_first first iv upper step left memory)
 (fun '(left_values,left_memory)=>bind_execution(publish_first left_values left_memory)
 (fun published=>bind_execution(run_typed_for fuel iw check_second second iv upper step right published)
 (fun '(right_values,right_memory)=>bind_execution(publish_second right_values right_memory)
 (fun final=>Returned(left_values++right_values,final))))).

Definition fused_carried_publications{A} fuel iw width(check_first check_second:list A->bool)
 (first second:typed_loop_body A)(publish_first publish_second:list A->byte_memory->execution_outcome byte_memory)
 iv upper step left right memory:=
 bind_execution(run_typed_for fuel iw(paired_carried_check width check_first check_second)
 (paired_carried_body width check_first check_second first second)iv upper step(left++right)memory)
 (fun '(values,state)=>bind_execution(publish_first(firstn width values)state)
 (fun published=>bind_execution(publish_second(skipn width values)published)
 (fun final=>Returned(values,final)))).

Theorem readonly_fusion_delays_publication{A}:forall fuel iw width(check_first check_second:list A->bool)
 (first second:typed_loop_body A)(publish_first publish_second:list A->byte_memory->execution_outcome byte_memory)
 frame iv upper step left right memory values final,
 length left=width->(forall carried,check_first carried=true->length carried=width)->
 readonly_carried_body first->readonly_carried_body second->carried_memory_transport frame second->
 (forall carried before after,publish_first carried before=Returned after->frame after before)->
 sequential_carried_publications fuel iw check_first check_second first second publish_first publish_second
 iv upper step left right memory=Returned(values,final)->
 fused_carried_publications fuel iw width check_first check_second first second publish_first publish_second
 iv upper step left right memory=Returned(values,final).
Proof.
 intros fuel iw width check_first check_second first second publish_first publish_second frame iv upper step
 left right memory values final Length Arity FirstReadonly SecondReadonly Transport Publication Run.
 unfold sequential_carried_publications in Run.
 destruct(run_typed_for fuel iw check_first first iv upper step left memory)
 as[[left_values left_memory]|reason| |reason|reason]eqn:First;cbn[bind_execution]in Run;try discriminate.
 pose proof(readonly_carried_run_frames_memory _ _ _ _ _ _ _ _ _ _ _ FirstReadonly First)as LeftMemory;subst left_memory.
 destruct(publish_first left_values memory)as[published|reason| |reason|reason]eqn:Publish;
 cbn[bind_execution]in Run;try discriminate.
 destruct(run_typed_for fuel iw check_second second iv upper step right published)
 as[[right_values right_memory]|reason| |reason|reason]eqn:Second;cbn[bind_execution]in Run;try discriminate.
 destruct(readonly_carried_run_transport _ _ _ _ _ _ _ _ _ _ _ _ _ SecondReadonly Transport
 (Publication _ _ _ Publish)Second)as[RightMemory Other];subst right_memory.
 destruct(publish_second right_values published)as[last|reason| |reason|reason]eqn:Last;
 cbn[bind_execution]in Run;try discriminate.
 injection Run as Values Final;subst values final.
 pose proof(readonly_paired_carried_runs fuel iw width check_first check_second first second iv upper step
 left right memory left_values memory right_values memory Length Arity FirstReadonly SecondReadonly First Other)as Paired.
 assert(LeftLength:length left_values=width).
 { eapply checked_carried_run_length;[exact Length|exact Arity|exact First]. }
 unfold fused_carried_publications;rewrite Paired;cbn[bind_execution].
 pose proof(paired_carried_split left_values right_values)as[Left Right];rewrite LeftLength in Left,Right.
 rewrite Left,Right,Publish;cbn[bind_execution];rewrite Last;reflexivity.
Qed.
