(** Domain-bounded version of the completed full-prefix comparison. The body
    relation is needed only at source iterations that the loop can execute. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.

Theorem completed_affine_carry_prefix_in_range:forall A B source_fuel target_fuel iw
 (source_check:list A->bool)(target_check:list B->bool)
 (project:list A->list B)(source_body:typed_loop_body A)(target_body:typed_loop_body B)
 (related:byte_memory->byte_memory->Prop)scale lane tail lower upper,
 0<scale->0<=lane<scale->0<=tail<scale->
 (forall index values first second source_next source_memory target_next target_memory,
   lower<=index<upper->source_check values=true->related first second->
   source_body index values first=Returned(source_next,source_memory)->
   target_body(scale*index+lane)(project values)second=Returned(target_next,target_memory)->
   target_next=project source_next/\related source_memory target_memory)->
 forall index values first second source_out source_final target_out target_final,
 lower<=index<=upper->source_check values=true->related first second->
 run_typed_for source_fuel iw source_check source_body index upper 1 values first=Returned(source_out,source_final)->
 run_typed_for target_fuel iw target_check target_body(scale*index+lane)(scale*upper+tail)scale(project values)second=
   Returned(target_out,target_final)->
 exists remaining current,
 related source_final current/\
 run_typed_for remaining iw target_check target_body(scale*upper+lane)(scale*upper+tail)scale(project source_out)current=
   Returned(target_out,target_final).
Proof.
 intros A B source_fuel;induction source_fuel as[|source_fuel IH];intros target_fuel iw source_check target_check
 project source_body target_body related scale lane tail lower upper Positive Lane Tail Body index values first second
 source_out source_final target_out target_final Bound Initial Related Source Target.
 - cbn[run_typed_for]in Source;destruct(index<?upper)eqn:Active;[discriminate|].
   apply Z.ltb_ge in Active;assert(index=upper)by lia;subst index.
   injection Source as <- <-;exists target_fuel,second;auto.
 - cbn[run_typed_for]in Source;destruct(index<?upper)eqn:Active.
   + apply Z.ltb_lt in Active.
     assert(TargetActive:(scale*index+lane<?scale*upper+tail)=true)by(apply Z.ltb_lt;nia).
     destruct target_fuel as[|target_fuel];cbn[run_typed_for]in Target;rewrite TargetActive in Target;[discriminate|].
     destruct(signed_index_rangeb iw(index+1));[|discriminate].
     destruct(signed_index_rangeb iw(scale*index+lane+scale));[|discriminate].
     destruct(check_typed_region_result source_check(source_body index values first))
       as[[source_next first_next]|reason| |reason|reason]eqn:SourceStep;cbn[bind_execution]in Source;try discriminate.
     destruct(check_typed_region_result target_check(target_body(scale*index+lane)(project values)second))
       as[[target_next second_next]|reason| |reason|reason]eqn:TargetStep;cbn[bind_execution]in Target;try discriminate.
     destruct(checked_carried_result _ _ _ _ SourceStep)as[SourceBody NextTypes].
     destruct(checked_carried_result _ _ _ _ TargetStep)as[TargetBody TargetTypes].
     assert(IndexRange:lower<=index<upper)by lia.
     destruct(Body index values first second source_next first_next target_next second_next
       IndexRange Initial Related SourceBody TargetBody)as[Values NextRelated];subst target_next.
     replace(scale*index+lane+scale)with(scale*(index+1)+lane)in Target by ring.
     eapply(IH target_fuel iw source_check target_check project source_body target_body related scale lane tail lower upper
       Positive Lane Tail Body(index+1)source_next first_next second_next source_out source_final target_out target_final);
       [lia|exact NextTypes|exact NextRelated|exact Source|exact Target].
   + apply Z.ltb_ge in Active;assert(index=upper)by lia;subst index.
     injection Source as <- <-;exists target_fuel,second;auto.
Qed.
