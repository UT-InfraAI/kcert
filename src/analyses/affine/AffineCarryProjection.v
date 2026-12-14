(** Completed SCF carry loops retain their result under an affine lane index.
    The worker may have a different budget and an owned memory extension.
    Source-bound entry and body coupling must be derived by a rewrite checker. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.
Lemma affine_lane_loop_guard:forall scale lane index upper,
 0<scale->0<=lane<scale->(scale*index+lane<?scale*upper)=(index<?upper).
Proof.
 intros scale lane index upper Positive Lane.
 destruct(scale*index+lane<?scale*upper)eqn:First;destruct(index<?upper)eqn:Second;try reflexivity;
 apply Z.ltb_lt in First||apply Z.ltb_ge in First;
 apply Z.ltb_lt in Second||apply Z.ltb_ge in Second;nia.
Qed.
Theorem completed_affine_carry_projection:forall A B source_fuel target_fuel iw
 (source_check:list A->bool)(target_check:list B->bool)
 (project:list A->list B)(source_body:typed_loop_body A)(target_body:typed_loop_body B)
 (memory_relation:byte_memory->byte_memory->Prop)scale lane,
 0<scale->0<=lane<scale->
 (forall index values first second source_next source_final target_next target_final,
   source_check values=true->memory_relation first second->
   source_body index values first=Returned(source_next,source_final)->
   target_body(scale*index+lane)(project values)second=Returned(target_next,target_final)->
   target_next=project source_next/\memory_relation source_final target_final)->
 forall index upper stride values first second source_out source_final target_out target_final,
 source_check values=true->memory_relation first second->
 run_typed_for source_fuel iw source_check source_body index upper stride values first=Returned(source_out,source_final)->
 run_typed_for target_fuel iw target_check target_body(scale*index+lane)(scale*upper)(scale*stride)(project values)second=
   Returned(target_out,target_final)->
 target_out=project source_out/\memory_relation source_final target_final.
Proof.
 intros A B source_fuel;induction source_fuel as[|source_fuel IH];intros target_fuel iw source_check target_check project source_body target_body memory_relation scale lane
 Positive Lane Body index upper stride values first second source_out source_final target_out target_final Initial Related Source Target.
 - cbn[run_typed_for]in Source;destruct(index<?upper)eqn:Active;[discriminate|].
   destruct target_fuel;cbn[run_typed_for]in Target;rewrite(affine_lane_loop_guard scale lane index upper Positive Lane),Active in Target.
   all:injection Source as <- <-;injection Target as <- <-;auto.
 - cbn[run_typed_for]in Source.
   destruct(index<?upper)eqn:Active.
   + destruct target_fuel as[|target_fuel].
     { cbn[run_typed_for]in Target;rewrite(affine_lane_loop_guard scale lane index upper Positive Lane),Active in Target;discriminate. }
     cbn[run_typed_for]in Target;rewrite(affine_lane_loop_guard scale lane index upper Positive Lane),Active in Target.
     destruct(signed_index_rangeb iw(index+stride));[|discriminate].
     destruct(signed_index_rangeb iw(scale*index+lane+scale*stride));[|discriminate].
     destruct(check_typed_region_result source_check(source_body index values first))
       as[[source_next first_next]|reason| |reason|reason]eqn:SourceStep;cbn[bind_execution]in Source;try discriminate.
     destruct(check_typed_region_result target_check(target_body(scale*index+lane)(project values)second))
       as[[target_next second_next]|reason| |reason|reason]eqn:TargetStep;cbn[bind_execution]in Target;try discriminate.
     destruct(checked_carried_result _ _ _ _ SourceStep)as[SourceBody NextTypes].
     destruct(checked_carried_result _ _ _ _ TargetStep)as[TargetBody TargetTypes].
     destruct(Body _ _ _ _ _ _ _ _ Initial Related SourceBody TargetBody)as[Values NextRelated];subst target_next.
     replace(scale*index+lane+scale*stride)with(scale*(index+stride)+lane)in Target by ring.
     eapply IH;[exact Positive|exact Lane|exact Body|exact NextTypes|exact NextRelated|exact Source|exact Target].
   + destruct target_fuel;cbn[run_typed_for]in Target;rewrite(affine_lane_loop_guard scale lane index upper Positive Lane),Active in Target.
     all:injection Source as <- <-;injection Target as <- <-;auto.
Qed.
