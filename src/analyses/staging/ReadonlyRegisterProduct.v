(** * Ordered product of independent readonly scalar carries.
    Each member retains its own callback and K trace. This is a controller law,
    not floating reassociation or a decoded-source transformation certificate. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured Structured.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses Require Import readonly.ReadonlyPairedCarriedLoops execution.ScopedReadonlyLoopFusion.
Import ListNotations.
Record register_member := {register_member_seed:runtime_binding;register_member_body:runtime_loop_body}.
Fixpoint register_product_body iw ty members:runtime_loop_body:=match members with
 |[]=>fun _ values memory=>Returned(values,memory)
 |[member]=>register_member_body member
 |member::rest=>paired_carried_body 1(runtime_arguments_check iw[ty])(runtime_arguments_check iw(repeat ty(length rest)))
   (register_member_body member)(register_product_body iw ty rest)
 end.
Lemma readonly_paired_body : forall iw first_types second_types first second,
 readonly_carried_body first->readonly_carried_body second->
 readonly_carried_body(paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)first second).
Proof.
 intros iw first_types second_types first second First Second iv values memory out final Run.
 unfold paired_carried_body in Run.
 destruct(check_typed_region_result(runtime_arguments_check iw first_types)(first iv(firstn(length first_types)values)memory))
 as[[left middle]|r| |r|r]eqn:Left;cbn[bind_execution]in Run;try discriminate.
 destruct(check_typed_region_result(runtime_arguments_check iw second_types)(second iv(skipn(length first_types)values)middle))
 as[[right written]|r| |r|r]eqn:Right;cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Left)as[FirstRun FirstTypes].
 destruct(checked_carried_result _ _ _ _ Right)as[SecondRun SecondTypes].
 pose proof(First _ _ _ _ _ FirstRun)as Middle;pose proof(Second _ _ _ _ _ SecondRun)as Written.
 injection Run as Out Final;subst;reflexivity.
Qed.

(** Component steps expose the unchanged per-output arithmetic callbacks.
    This interface lets an ordinary scoped SSA implementation realize the
    product controller without an arithmetic rewrite. *)
Fixpoint register_member_steps iw ty iv memory members inputs outputs:Prop:=
 match members,inputs,outputs with
 |[],[],[]=>True
 |member::rest,value::values,out::remaining=>
  register_member_body member iv[value]memory=Returned([out],memory)/\
  runtime_arguments_check iw[ty][out]=true/\
  register_member_steps iw ty iv memory rest values remaining
 |_,_,_=>False end.
Lemma register_member_steps_outputs : forall iw ty iv memory members inputs outputs,
 register_member_steps iw ty iv memory members inputs outputs->
 runtime_arguments_check iw(repeat ty(length members))outputs=true.
Proof.
 intros iw ty iv memory members;induction members as[|member rest IH];intros[|value values][|out remaining]Steps;
 cbn[register_member_steps]in Steps;try contradiction;[reflexivity|].
 destruct Steps as[Run[Out Tail]];cbn[repeat length runtime_arguments_check]in Out|-*.
 apply Bool.andb_true_iff in Out as[Head _];rewrite Head,(IH _ _ Tail);reflexivity.
Qed.
Theorem register_product_realizes_member_steps : forall iw ty iv memory members inputs outputs,
 register_member_steps iw ty iv memory members inputs outputs->
 register_product_body iw ty members iv inputs memory=Returned(outputs,memory).
Proof.
 intros iw ty iv memory members;induction members as[|member rest IH];intros[|value values][|out remaining]Steps;
 cbn[register_member_steps]in Steps;try contradiction;[reflexivity|].
 destruct Steps as[Run[Out Tail]];destruct rest as[|next rest].
 - destruct values,remaining;try contradiction;exact Run.
 - change(bind_execution(check_typed_region_result(runtime_arguments_check iw[ty])
    (register_member_body member iv[value]memory))
   (fun '(left_values,middle)=>bind_execution(check_typed_region_result(runtime_arguments_check iw(repeat ty(length(next::rest))))
    (register_product_body iw ty(next::rest)iv values middle))
    (fun '(right_values,written)=>Returned(left_values++right_values,written)))=Returned(out::remaining,memory)).
   rewrite Run;cbn[check_typed_region_result bind_execution];rewrite Out;cbn[bind_execution].
   rewrite(IH _ _ Tail);cbn[check_typed_region_result bind_execution].
   rewrite(register_member_steps_outputs _ _ _ _ _ _ _ Tail);reflexivity.
Qed.

Lemma typed_single_register_value : forall iw ty values,
 runtime_arguments_check iw[ty]values=true->exists value,values=[value].
Proof.
 intros iw ty[|value[|extra rest]]Typed;try(exists value;reflexivity).
 - discriminate.
 - cbn[runtime_arguments_check]in Typed;rewrite Bool.andb_false_r in Typed;discriminate.
Qed.
Theorem checked_register_product_has_member_steps : forall members iw ty iv memory inputs outputs final,
 Forall(fun member=>readonly_carried_body(register_member_body member))members->
 runtime_arguments_check iw(repeat ty(length members))inputs=true->
 check_typed_region_result(runtime_arguments_check iw(repeat ty(length members)))
  (register_product_body iw ty members iv inputs memory)=Returned(outputs,final)->
 final=memory/\register_member_steps iw ty iv memory members inputs outputs.
Proof.
 induction members as[|member rest IH];intros iw ty iv memory inputs outputs final Readonly Typed Checked.
 - destruct inputs;[|discriminate].
   cbn[register_product_body check_typed_region_result bind_execution runtime_arguments_check repeat length]in Checked.
   injection Checked as <- <-;split;[reflexivity|exact I].
 - inversion Readonly as[|head tail First Rest];subst.
   destruct(checked_carried_result _ _ _ _ Checked)as[Run OutputTypes].
   destruct rest as[|next rest].
   + destruct(typed_single_register_value _ _ _ Typed)as[value ->].
     destruct(typed_single_register_value _ _ _ OutputTypes)as[out ->].
     assert(Memory:final=memory)by(eapply First;exact Run);subst final.
     split;[reflexivity|cbn[register_member_steps];repeat split;try exact Run;exact OutputTypes].
   + destruct inputs as[|value values];[discriminate|].
     assert(TailTypes:runtime_arguments_check iw(repeat ty(length(next::rest)))values=true).
     { cbn[length repeat runtime_arguments_check]in Typed.
       apply Bool.andb_true_iff in Typed;tauto. }
     change(bind_execution(check_typed_region_result(runtime_arguments_check iw[ty])
       (register_member_body member iv[value]memory))
      (fun '(left_values,middle)=>bind_execution(check_typed_region_result(runtime_arguments_check iw(repeat ty(length(next::rest))))
       (register_product_body iw ty(next::rest)iv values middle))
       (fun '(right_values,written)=>Returned(left_values++right_values,written)))=Returned(outputs,final))in Run.
     destruct(check_typed_region_result(runtime_arguments_check iw[ty])(register_member_body member iv[value]memory))
      as[[left_values middle]|reason| |reason|reason]eqn:FirstStep;cbn[bind_execution]in Run;try discriminate.
     destruct(checked_carried_result _ _ _ _ FirstStep)as[FirstRun FirstTypes].
     assert(Middle:middle=memory)by(eapply First;exact FirstRun);subst middle.
     destruct(typed_single_register_value _ _ _ FirstTypes)as[out ->].
     destruct(check_typed_region_result(runtime_arguments_check iw(repeat ty(length(next::rest))))
       (register_product_body iw ty(next::rest)iv values memory))
      as[[right_values written]|reason| |reason|reason]eqn:RestStep;cbn[bind_execution]in Run;try discriminate.
     injection Run as <- <-.
     destruct(IH iw ty iv memory values right_values written Rest TailTypes RestStep)as[Final TailSteps].
     split;[exact Final|cbn[register_member_steps];repeat split;assumption].
Qed.
Lemma register_product_readonly : forall iw ty members,
 Forall(fun member=>readonly_carried_body(register_member_body member))members->
 readonly_carried_body(register_product_body iw ty members).
Proof.
 intros iw ty members;induction members as[|member rest IH];intros Readonly.
 - intros iv values memory out final Run;injection Run as Values Memory;symmetry;exact Memory.
 - inversion Readonly as[|head tail First Rest];subst.
   destruct rest as[|next rest].
   + exact First.
   + cbn[register_product_body];change(readonly_carried_body(paired_carried_body(length[ty])
      (runtime_arguments_check iw[ty])(runtime_arguments_check iw(repeat ty(length(next::rest))))
      (register_member_body member)(register_product_body iw ty(next::rest)))).
     apply readonly_paired_body;[exact First|apply IH;exact Rest].
Qed.
Lemma readonly_runtime_for_frames_memory : forall fuel iw types body lower upper step values memory out final,
 readonly_carried_body body->eval_runtime_for fuel iw types body lower upper step values memory=Returned(out,final)->final=memory.
Proof.
 intros fuel iw types body lower upper step values memory out final Readonly Run.
 unfold eval_runtime_for,eval_typed_for in Run.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]&&runtime_arguments_check iw types values);[|discriminate].
 destruct lower,upper,step;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply readonly_carried_run_frames_memory;[exact Readonly|exact Run].
Qed.
Definition register_member_run fuel iw ty lower upper step memory member output : Prop:=
 exists final,eval_runtime_for fuel iw[ty](register_member_body member)lower upper step[register_member_seed member]memory=Returned([output],final).
Theorem register_product_exact_ordered_evaluation : forall members fuel iw ty lower upper step memory outputs,
 members<>[]->Forall(fun member=>readonly_carried_body(register_member_body member))members->
 Forall2(register_member_run fuel iw ty lower upper step memory)members outputs->
 eval_runtime_for fuel iw(repeat ty(length members))(register_product_body iw ty members)lower upper step
 (map register_member_seed members)memory=Returned(outputs,memory).
Proof.
 induction members as[|member rest IH];intros fuel iw ty lower upper step memory outputs Nonempty Readonly Runs;[contradiction|].
 inversion Readonly as[|head tail First Rest];subst.
 inversion Runs as[|head output tail remaining Run Tail];subst.
 destruct Run as[first_final FirstRun].
 pose proof(readonly_runtime_for_frames_memory _ _ _ _ _ _ _ _ _ _ _ First FirstRun)as FirstMemory;subst first_final.
 destruct rest as[|next rest].
 - inversion Tail;subst;exact FirstRun.
 - assert(TailRun:eval_runtime_for fuel iw(repeat ty(length(next::rest)))(register_product_body iw ty(next::rest))
    lower upper step(map register_member_seed(next::rest))memory=Returned(remaining,memory)).
   { apply IH;[discriminate|exact Rest|exact Tail]. }
   change(eval_runtime_for fuel iw([ty]++repeat ty(length(next::rest)))
    (paired_carried_body(length[ty])(runtime_arguments_check iw[ty])(runtime_arguments_check iw(repeat ty(length(next::rest))))
     (register_member_body member)(register_product_body iw ty(next::rest)))lower upper step
    ([register_member_seed member]++map register_member_seed(next::rest))memory=Returned([output]++remaining,memory)).
   eapply readonly_paired_runtime_evaluations;
    [eapply completed_for_initial_types;exact FirstRun|eapply completed_for_initial_types;exact TailRun|
     exact First|apply register_product_readonly;exact Rest|exact FirstRun|exact TailRun].
Qed.
