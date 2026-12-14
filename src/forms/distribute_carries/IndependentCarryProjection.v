(** Projection of actual typed SCF loop executions onto an independent carry.
    The body coupling is a separate source-syntax obligation. This module does
    not by itself certify or register a parallel rewrite. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPairedCarriedLoops.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem typed_carry_projection_run:forall A B fuel iw
 (source_check:list A->bool)(target_check:list B->bool)
 (project:list A->list B)(source_body:typed_loop_body A)(target_body:typed_loop_body B),
 (forall values,source_check values=true->target_check(project values)=true)->
 (forall iv values memory next final,source_check values=true->
   source_body iv values memory=Returned(next,final)->
   target_body iv(project values)memory=Returned(project next,final))->
 forall iv upper stride values memory out final,
 source_check values=true->
 run_typed_for fuel iw source_check source_body iv upper stride values memory=Returned(out,final)->
 run_typed_for fuel iw target_check target_body iv upper stride(project values)memory=Returned(project out,final).
Proof.
 intros A B fuel;induction fuel as[|fuel IH];intros iw source_check target_check project source_body target_body
 Types Body iv upper stride values memory out final Initial Run;
 cbn[run_typed_for]in Run|-*;destruct(iv<?upper);try discriminate;
 try(injection Run as Values Memory;subst;reflexivity).
 destruct(signed_index_rangeb iw(iv+stride));[|discriminate].
 destruct(check_typed_region_result source_check(source_body iv values memory))
   as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Step)as[Actual Checked].
 rewrite(Body _ _ _ _ _ Initial Actual);cbn[check_typed_region_result bind_execution].
 rewrite(Types _ Checked);cbn[bind_execution].
 eapply IH;[exact Types|exact Body|exact Checked|exact Run].
Qed.
Theorem typed_carry_projection_evaluation:forall A B fuel iw
 (source_check:list A->bool)(target_check:list B->bool)
 (project:list A->list B)(source_body:typed_loop_body A)(target_body:typed_loop_body B),
 (forall values,source_check values=true->target_check(project values)=true)->
 (forall iv values memory next final,source_check values=true->
   source_body iv values memory=Returned(next,final)->
   target_body iv(project values)memory=Returned(project next,final))->
 forall lower upper stride values memory out final,
 eval_typed_for fuel iw source_check source_body lower upper stride values memory=Returned(out,final)->
 eval_typed_for fuel iw target_check target_body lower upper stride(project values)memory=Returned(project out,final).
Proof.
 intros A B fuel iw source_check target_check project source_body target_body Types Body lower upper stride values memory out final Run.
 unfold eval_typed_for in Run|-*.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;stride])eqn:Controls;cbn in Run|-*;[|discriminate].
 destruct(source_check values)eqn:Initial;[|discriminate].
 rewrite(Types _ Initial);cbn.
 destruct lower,upper,stride;try discriminate.
 destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply typed_carry_projection_run;[exact Types|exact Body|exact Initial|exact Run].
Qed.
Definition singleton_carry_projection{A}(lane:nat)(values:list A):=firstn 1(skipn lane values).
Lemma uniform_carry_projection_types:forall lane count iw ty values,
 (lane<count)%nat->runtime_arguments_check iw(repeat ty count)values=true->
 runtime_arguments_check iw[ty](singleton_carry_projection lane values)=true.
Proof.
 induction lane as[|lane IH];intros count iw ty values Range Checked;
 destruct count as[|count];[lia| |lia|];destruct values as[|value values];
 cbn[repeat runtime_arguments_check]in Checked;try discriminate.
 - unfold singleton_carry_projection;cbn;apply Bool.andb_true_iff in Checked as[Head Tail];rewrite Head;reflexivity.
 - cbn[singleton_carry_projection skipn];eapply (IH count iw ty values);[lia|].
   apply Bool.andb_true_iff in Checked;tauto.
Qed.
Theorem uniform_runtime_carry_projection:forall fuel lane count iw ty source_body target_body lower upper stride values memory out final,
 (lane<count)%nat->
 (forall iv carried current next state,
   runtime_arguments_check iw(repeat ty count)carried=true->
   source_body iv carried current=Returned(next,state)->
   target_body iv(singleton_carry_projection lane carried)current=
     Returned(singleton_carry_projection lane next,state))->
 eval_runtime_for fuel iw(repeat ty count)source_body lower upper stride values memory=Returned(out,final)->
 eval_runtime_for fuel iw[ty]target_body lower upper stride(singleton_carry_projection lane values)memory=
   Returned(singleton_carry_projection lane out,final).
Proof.
 intros;eapply typed_carry_projection_evaluation;[|exact H0|exact H1].
 intros;eapply uniform_carry_projection_types;[exact H|exact H2].
Qed.

End OutputProfile.
