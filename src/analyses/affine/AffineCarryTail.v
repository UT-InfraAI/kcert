(** A flat lane loop preserves the original full-tile prefix and its optional
    final update. Both sides are completed executions of the typed controller;
    no arithmetic property of the carried values is assumed. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.

Theorem completed_affine_carry_full_prefix:forall A B source_fuel target_fuel iw
 (source_check:list A->bool)(target_check:list B->bool)
 (project:list A->list B)(source_body:typed_loop_body A)(target_body:typed_loop_body B)
 (related:byte_memory->byte_memory->Prop)scale lane tail,
 0<scale->0<=lane<scale->0<=tail<scale->
 (forall index values first second source_next source_memory target_next target_memory,
   source_check values=true->related first second->
   source_body index values first=Returned(source_next,source_memory)->
   target_body(scale*index+lane)(project values)second=Returned(target_next,target_memory)->
   target_next=project source_next/\related source_memory target_memory)->
 forall index upper values first second source_out source_final target_out target_final,
 index<=upper->source_check values=true->related first second->
 run_typed_for source_fuel iw source_check source_body index upper 1 values first=Returned(source_out,source_final)->
 run_typed_for target_fuel iw target_check target_body(scale*index+lane)(scale*upper+tail)scale(project values)second=
   Returned(target_out,target_final)->
 exists remaining current,
 related source_final current/\
 run_typed_for remaining iw target_check target_body(scale*upper+lane)(scale*upper+tail)scale(project source_out)current=
   Returned(target_out,target_final).
Proof.
 intros A B source_fuel;induction source_fuel as[|source_fuel IH];intros target_fuel iw source_check target_check
 project source_body target_body related scale lane tail Positive Lane Tail Body index upper values first second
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
     destruct(Body _ _ _ _ _ _ _ _ Initial Related SourceBody TargetBody)as[Values NextRelated];subst target_next.
     replace(scale*index+lane+scale)with(scale*(index+1)+lane)in Target by ring.
     eapply(IH target_fuel iw source_check target_check project source_body target_body related scale lane tail
       Positive Lane Tail Body (index+1)upper source_next first_next second_next
       source_out source_final target_out target_final);[lia|exact NextTypes|exact NextRelated|exact Source|exact Target].
   + apply Z.ltb_ge in Active;assert(index=upper)by lia;subst index.
     injection Source as <- <-;exists target_fuel,second;auto.
Qed.

Theorem completed_affine_tail_suffix:forall A fuel iw(check:list A->bool)(body:typed_loop_body A)
 scale lane tail upper values memory out final,
 0<scale->0<=lane<scale->0<=tail<scale->
 run_typed_for fuel iw check body(scale*upper+lane)(scale*upper+tail)scale values memory=Returned(out,final)->
 if lane<?tail then
   body(scale*upper+lane)values memory=Returned(out,final)/\check out=true
 else out=values/\final=memory.
Proof.
 intros A fuel iw check body scale lane tail upper values memory out final Positive Lane Tail Run.
 assert(Active:(scale*upper+lane<?scale*upper+tail)=(lane<?tail)).
 { destruct(lane<?tail)eqn:Comparison;[apply Z.ltb_lt in Comparison|apply Z.ltb_ge in Comparison];
   [apply Z.ltb_lt|apply Z.ltb_ge];lia. }
 destruct(lane<?tail)eqn:Last.
 - destruct fuel as[|fuel];cbn[run_typed_for]in Run;rewrite Active in Run;[discriminate|].
   destruct(signed_index_rangeb iw(scale*upper+lane+scale));[|discriminate].
   destruct(check_typed_region_result check(body(scale*upper+lane)values memory))
     as[[next written]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
   assert(Stopped:run_typed_for fuel iw check body(scale*upper+lane+scale)(scale*upper+tail)scale next written=
     Returned(next,written)).
   { apply run_typed_for_zero_iterations;lia. }
   rewrite Stopped in Run;injection Run as <- <-;auto.
 - destruct fuel;cbn[run_typed_for]in Run;rewrite Active in Run;injection Run as <- <-;auto.
Qed.
