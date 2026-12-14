(** Compare successful ordered folds with different fuel and callbacks.
    Completion is supplied independently by admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome Structured.
From Kcert.Spec.machine Require Import ByteMemory.
Open Scope Z_scope.
Theorem typed_for_joint_completion : forall A first_fuel second_fuel iw check(first second:typed_loop_body A)
 index upper step values memory left left_memory right right_memory,
 (forall i carried current first_out first_memory second_out second_memory,
 first i carried current=Returned(first_out,first_memory)->second i carried current=Returned(second_out,second_memory)->
 first_out=second_out /\first_memory=second_memory)->
 run_typed_for first_fuel iw check first index upper step values memory=Returned(left,left_memory)->
 run_typed_for second_fuel iw check second index upper step values memory=Returned(right,right_memory)->
 left=right /\left_memory=right_memory.
Proof.
 intros A first_fuel;induction first_fuel as[|first_fuel IH];intros second_fuel iw check first second index upper step values memory left left_memory right right_memory Bodies Left Right;
 destruct(index<?upper)eqn:Active.
 - cbn[run_typed_for]in Left;rewrite Active in Left;discriminate.
 - rewrite(run_typed_for_zero_iterations A check 0 iw first index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Left.
   rewrite(run_typed_for_zero_iterations A check second_fuel iw second index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Right.
   inversion Left;inversion Right;subst;auto.
 - destruct second_fuel as[|second_fuel];cbn[run_typed_for]in Right;rewrite Active in Right;[discriminate|].
   cbn[run_typed_for]in Left;rewrite Active in Left.
   destruct(signed_index_rangeb iw(index+step));[|discriminate].
   unfold check_typed_region_result in Left,Right.
   destruct(first index values memory)as[[first_out first_memory]|reason| |reason|reason]eqn:First;
   cbn[bind_execution]in Left;try discriminate.
   destruct(check first_out);cbn[bind_execution]in Left;[|discriminate].
   destruct(second index values memory)as[[second_out second_memory]|reason| |reason|reason]eqn:Second;
   cbn[bind_execution]in Right;try discriminate.
   destruct(check second_out);cbn[bind_execution]in Right;[|discriminate].
   destruct(Bodies _ _ _ _ _ _ _ First Second)as[Values Memory];subst second_out second_memory.
   eapply IH;[exact Bodies|exact Left|exact Right].
 - rewrite(run_typed_for_zero_iterations A check(S first_fuel)iw first index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Left.
   rewrite(run_typed_for_zero_iterations A check second_fuel iw second index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Right.
   inversion Left;inversion Right;subst;auto.
Qed.

(** An invariant restricts comparison to active indices reached by the loop. *)
Theorem typed_for_invariant_joint_completion : forall A first_fuel second_fuel iw check(first second:typed_loop_body A)
 index upper step values memory left left_memory right right_memory (invariant:Z->Prop),
 invariant index ->(forall i,invariant i->i<upper->invariant(i+step))->
 (forall i carried current first_out first_memory second_out second_memory,
 invariant i->i<upper->first i carried current=Returned(first_out,first_memory)->second i carried current=Returned(second_out,second_memory)->
 first_out=second_out /\first_memory=second_memory)->
 run_typed_for first_fuel iw check first index upper step values memory=Returned(left,left_memory)->
 run_typed_for second_fuel iw check second index upper step values memory=Returned(right,right_memory)->
 left=right /\left_memory=right_memory.
Proof.
 intros A first_fuel;induction first_fuel as[|first_fuel IH];intros second_fuel iw check first second index upper step values memory left left_memory right right_memory invariant Initial Advance Bodies Left Right;
 destruct(index<?upper)eqn:Active.
 - cbn[run_typed_for]in Left;rewrite Active in Left;discriminate.
 - rewrite(run_typed_for_zero_iterations A check 0 iw first index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Left.
   rewrite(run_typed_for_zero_iterations A check second_fuel iw second index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Right.
   inversion Left;inversion Right;subst;auto.
 - destruct second_fuel as[|second_fuel];cbn[run_typed_for]in Right;rewrite Active in Right;[discriminate|].
   cbn[run_typed_for]in Left;rewrite Active in Left.
   destruct(signed_index_rangeb iw(index+step));[|discriminate].
   unfold check_typed_region_result in Left,Right.
   destruct(first index values memory)as[[first_out first_memory]|reason| |reason|reason]eqn:First;
   cbn[bind_execution]in Left;try discriminate.
   destruct(check first_out);cbn[bind_execution]in Left;[|discriminate].
   destruct(second index values memory)as[[second_out second_memory]|reason| |reason|reason]eqn:Second;
   cbn[bind_execution]in Right;try discriminate.
   destruct(check second_out);cbn[bind_execution]in Right;[|discriminate].
   destruct(Bodies _ _ _ _ _ _ _ Initial (proj1(Z.ltb_lt _ _)Active) First Second)as[Values Memory];subst second_out second_memory.
   eapply IH;[apply Advance;[exact Initial|apply Z.ltb_lt;exact Active]|exact Advance|exact Bodies|exact Left|exact Right].
 - rewrite(run_typed_for_zero_iterations A check(S first_fuel)iw first index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Left.
   rewrite(run_typed_for_zero_iterations A check second_fuel iw second index upper step values memory(proj1(Z.ltb_ge _ _)Active))in Right.
   inversion Left;inversion Right;subst;auto.
Qed.

(** Recover the sole active callback from a completed loop. *)
Theorem typed_for_single_iteration_result : forall A fuel iw check(body:typed_loop_body A)
 index upper step values memory out final,
 index<upper->upper<=index+step->
 run_typed_for fuel iw check body index upper step values memory=Returned(out,final)->
 body index values memory=Returned(out,final).
Proof.
 intros A[|fuel]iw check body index upper step values memory out final Active End Run;
 cbn[run_typed_for]in Run;rewrite(proj2(Z.ltb_lt _ _)Active)in Run;try discriminate.
 destruct(signed_index_rangeb iw(index+step));[|discriminate].
 unfold check_typed_region_result in Run.
 destruct(body index values memory)as[[next written]|reason| |reason|reason]eqn:Body;
 cbn[bind_execution]in Run;try discriminate.
 destruct(check next);cbn[bind_execution]in Run;[|discriminate].
 rewrite(run_typed_for_zero_iterations A check fuel iw body(index+step)upper step next written End)in Run.
 inversion Run;subst next written;reflexivity.
Qed.
