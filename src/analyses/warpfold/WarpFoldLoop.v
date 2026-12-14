(** Projection of an actual multi-carry source loop onto one lane's carries,
    and the lane's loop as an iterated machine update. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent.
Import ListNotations.
Open Scope Z_scope.

Theorem warp_fold_loop_projection:forall fuel iw(source_types lane_types:list runtime_type)
 (project:list runtime_binding->list runtime_binding)(source_body lane_body:runtime_loop_body),
 (forall values,runtime_arguments_check iw source_types values=true->runtime_arguments_check iw lane_types(project values)=true)->
 (forall iv values memory next final,runtime_arguments_check iw source_types values=true->
   source_body iv values memory=Returned(next,final)->lane_body iv(project values)memory=Returned(project next,final))->
 forall iv upper stride values memory out final,
 runtime_arguments_check iw source_types values=true->
 run_runtime_for fuel iw source_types source_body iv upper stride values memory=Returned(out,final)->
 run_runtime_for fuel iw lane_types lane_body iv upper stride(project values)memory=Returned(project out,final).
Proof.
 intros fuel;induction fuel as[|fuel IH];intros iw source_types lane_types project source_body lane_body
 Types Body iv upper stride values memory out final Initial Run;
 unfold run_runtime_for in Run|-*;cbn[run_typed_for]in Run|-*;destruct(iv<?upper);try discriminate;
 try(injection Run as Values Memory;subst;reflexivity).
 destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
 destruct(check_typed_region_result(runtime_arguments_check iw source_types)(source_body iv values memory))
   as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
 rewrite(Body _ _ _ _ _ Initial Actual);cbn[check_typed_region_result bind_execution].
 rewrite(Types _ Checked);cbn[bind_execution].
 eapply IH;[exact Types|exact Body|exact Checked|exact Run].
Qed.

(** A unit-step lane loop that keeps memory is the iterated machine update. *)
Theorem warp_fold_loop_update:forall fuel iw types(body:runtime_loop_body)(update:nat->list Z->list Z)memory,
 (forall index values next,runtime_arguments_check iw types values=true->
   body(Z.of_nat index)values memory=Returned(next,memory)->
   update index(warp_fold_encodes values)=warp_fold_encodes next)->
 (forall index values next final,body(Z.of_nat index)values memory=Returned(next,final)->final=memory)->
 forall count start values out final,
 runtime_arguments_check iw types values=true->
 run_runtime_for fuel iw types body(Z.of_nat start)(Z.of_nat(start+count))1 values memory=Returned(out,final)->
 final=memory /\warp_fold_encodes out=fold_left(fun acc index=>update index acc)(seq start count)(warp_fold_encodes values).
Proof.
 intros fuel iw types body update memory Update Keeps count;revert fuel;induction count as[|count IH];
 intros fuel start values out final Typed Run;unfold run_runtime_for in Run.
 - destruct fuel;cbn[run_typed_for]in Run;rewrite Nat.add_0_r,Z.ltb_irrefl in Run;injection Run as <- <-;split;reflexivity.
 - destruct fuel as[|fuel];cbn[run_typed_for]in Run;
   rewrite(proj2(Z.ltb_lt _ _)(ltac:(lia):Z.of_nat start<Z.of_nat(start+S count)))in Run;[discriminate|].
   destruct(signed_index_rangeb iw(Z.of_nat start+1));[|discriminate].
   destruct(check_typed_region_result(runtime_arguments_check iw types)(body(Z.of_nat start)values memory))
    as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
   assert(State:state=memory)by(eapply Keeps;exact Actual);subst state.
   replace(Z.of_nat start+1)with(Z.of_nat(S start))in Run by lia.
   replace(start+S count)%nat with(S start+count)%nat in Run by lia.
   destruct(IH fuel(S start)next out final Checked Run)as[Final Fold].
   split;[exact Final|];rewrite Fold;cbn[seq fold_left].
   rewrite(Update _ _ _ Typed Actual);reflexivity.
Qed.
