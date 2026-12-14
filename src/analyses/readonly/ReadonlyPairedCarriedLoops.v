(** Shared controller law for fusing independent readonly carried reductions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics Structured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.
Definition readonly_carried_body{A}(body:typed_loop_body A):Prop:=
 forall iv carried memory values final,body iv carried memory=Returned(values,final)->final=memory.
Lemma checked_carried_result{A}:forall check (outcome:execution_outcome(typed_region_result A))values memory,
 check_typed_region_result check outcome=Returned(values,memory)->outcome=Returned(values,memory)/\check values=true.
Proof.
 intros check[[vs m]|reason| |reason|reason]values memory Checked;
 cbn[check_typed_region_result bind_execution]in Checked;try discriminate.
 destruct(check vs)eqn:Types;[|discriminate];injection Checked as Equal Memory;subst;auto.
Qed.
Lemma paired_carried_split{A}:forall(first second:list A),
 firstn(length first)(first++second)=first/\skipn(length first)(first++second)=second.
Proof.
 induction first as[|head tail IH];intros second;cbn;[auto|].
 destruct(IH second)as[Left Right];rewrite Left,Right;auto.
Qed.
Definition paired_carried_check{A}width(check_first check_second:list A->bool)values:=
 check_first(firstn width values)&&check_second(skipn width values).
Definition paired_carried_body{A}width(check_first check_second:list A->bool)
 (first second:typed_loop_body A):typed_loop_body A:=fun iv values memory=>
 bind_execution(check_typed_region_result check_first(first iv(firstn width values)memory))
 (fun '(first_values,local)=>bind_execution(check_typed_region_result check_second(second iv(skipn width values)local))
 (fun '(second_values,final)=>Returned(first_values++second_values,final))).
Theorem readonly_carried_run_frames_memory{A}:forall fuel iw check(body:typed_loop_body A)iv upper step values memory result final,
 readonly_carried_body body->run_typed_for fuel iw check body iv upper step values memory=Returned(result,final)->final=memory.
Proof.
 induction fuel as[|fuel IH];intros iw check body iv upper step values memory result final Readonly Run;
 cbn[run_typed_for]in Run;destruct(iv<?upper);try discriminate;try(injection Run as Value Memory;exact(eq_sym Memory)).
 destruct(signed_index_rangeb iw(iv+step));[|discriminate].
 destruct(check_typed_region_result check(body iv values memory))as[[next local]|reason| |reason|reason]eqn:Body;
 cbn[bind_execution]in Run;try discriminate.
 destruct(checked_carried_result _ _ _ _ Body)as[Actual Types].
 pose proof(Readonly iv values memory next local Actual)as Memory;subst local.
 eapply IH;[exact Readonly|exact Run].
Qed.
Theorem readonly_paired_carried_runs{A}:forall fuel iw width(check_first check_second:list A->bool)
 (first second:typed_loop_body A)iv upper step first_values second_values memory result_left final_left result_right final_right,
 length first_values=width->(forall values,check_first values=true->length values=width)->
 readonly_carried_body first->readonly_carried_body second->
 run_typed_for fuel iw check_first first iv upper step first_values memory=Returned(result_left,final_left)->
 run_typed_for fuel iw check_second second iv upper step second_values memory=Returned(result_right,final_right)->
 run_typed_for fuel iw(paired_carried_check width check_first check_second)
 (paired_carried_body width check_first check_second first second)iv upper step(first_values++second_values)memory=
 Returned(result_left++result_right,memory).
Proof.
 induction fuel as[|fuel IH];intros iw width check_first check_second first second iv upper step first_values second_values memory result_left final_left result_right final_right
 Length Arity FirstReadonly SecondReadonly First Second;
 cbn[run_typed_for]in First,Second|-*;destruct(iv<?upper)eqn:Active;try discriminate.
 - injection First as Left MemoryLeft;injection Second as Right MemoryRight;subst;reflexivity.
 - destruct(signed_index_rangeb iw(iv+step))eqn:Range;[|discriminate].
 destruct(check_typed_region_result check_first(first iv first_values memory))as[[next_left local_left]|reason| |reason|reason]eqn:FirstStep;
 cbn[bind_execution]in First;try discriminate.
 destruct(check_typed_region_result check_second(second iv second_values memory))as[[next_right local_right]|reason| |reason|reason]eqn:SecondStep;
 cbn[bind_execution]in Second;try discriminate.
 destruct(checked_carried_result _ _ _ _ FirstStep)as[ActualFirst FirstTypes].
 destruct(checked_carried_result _ _ _ _ SecondStep)as[ActualSecond SecondTypes].
 assert(LeftMemory:local_left=memory)by(eapply FirstReadonly;exact ActualFirst).
 assert(RightMemory:local_right=memory)by(eapply SecondReadonly;exact ActualSecond).
 subst local_left local_right.
 assert(NextLength:length next_left=width)by(apply Arity;exact FirstTypes).
 pose proof(paired_carried_split first_values second_values)as[LeftSplit RightSplit];rewrite Length in LeftSplit,RightSplit.
 pose proof(paired_carried_split next_left next_right)as[NextLeft NextRight];rewrite NextLength in NextLeft,NextRight.
 unfold paired_carried_body;rewrite LeftSplit,RightSplit,FirstStep;cbn[bind_execution].
 rewrite SecondStep;cbn[bind_execution check_typed_region_result].
 unfold paired_carried_check;rewrite NextLeft,NextRight,FirstTypes,SecondTypes;cbn[andb].
 eapply IH;[exact NextLength|exact Arity|exact FirstReadonly|exact SecondReadonly|exact First|exact Second].
 - injection First as Left MemoryLeft;injection Second as Right MemoryRight;subst;reflexivity.
Qed.
Theorem readonly_paired_return_is_unique{A}:forall fuel iw width(check_first check_second:list A->bool)
 (first second:typed_loop_body A)iv upper step first_values second_values memory result_left final_left result_right final_right values final,
 length first_values=width->(forall carried,check_first carried=true->length carried=width)->
 readonly_carried_body first->readonly_carried_body second->
 run_typed_for fuel iw check_first first iv upper step first_values memory=Returned(result_left,final_left)->
 run_typed_for fuel iw check_second second iv upper step second_values memory=Returned(result_right,final_right)->
 run_typed_for fuel iw(paired_carried_check width check_first check_second)
 (paired_carried_body width check_first check_second first second)iv upper step(first_values++second_values)memory=Returned(values,final)->
 values=result_left++result_right/\final=memory.
Proof.
 intros fuel iw width check_first check_second first second iv upper step first_values second_values memory result_left final_left result_right final_right values final
 Length Arity FirstReadonly SecondReadonly First Second Fused.
 pose proof(readonly_paired_carried_runs fuel iw width check_first check_second first second iv upper step first_values second_values memory result_left final_left result_right final_right Length Arity FirstReadonly SecondReadonly First Second)as Expected.
 rewrite Expected in Fused;injection Fused as Values Memory;auto.
Qed.
Lemma checked_carried_check_pointwise{A}:forall(first second:list A->bool)outcome,
 (forall values,first values=second values)->check_typed_region_result first outcome=check_typed_region_result second outcome.
Proof.
 intros first second[[values memory]|reason| |reason|reason]Same;cbn[check_typed_region_result bind_execution];try reflexivity;rewrite Same;reflexivity.
Qed.
Lemma carried_loop_check_pointwise{A}:forall fuel iw(first second:list A->bool)(body:typed_loop_body A)iv upper step values memory,
 (forall carried,first carried=second carried)->
 run_typed_for fuel iw first body iv upper step values memory=run_typed_for fuel iw second body iv upper step values memory.
Proof.
 induction fuel as[|fuel IH];intros iw first second body iv upper step values memory Same;
 cbn[run_typed_for];destruct(iv<?upper);try reflexivity.
 destruct(signed_index_rangeb iw(iv+step));[|reflexivity].
 rewrite(checked_carried_check_pointwise first second _ Same).
 destruct(check_typed_region_result second(body iv values memory))as[[next final]|reason| |reason|reason];cbn[bind_execution];try reflexivity.
 apply IH;exact Same.
Qed.
From Kcert.Spec.ir Require Import RuntimeBinding RuntimeTypes RuntimeStructured.
Theorem runtime_paired_carried_check:forall iw first second values,
 runtime_arguments_check iw(first++second)values=
 paired_carried_check(length first)(runtime_arguments_check iw first)(runtime_arguments_check iw second)values.
Proof.
 intros iw first;induction first as[|head rest IH];intros second values;
 unfold paired_carried_check;destruct values as[|value values];cbn[runtime_arguments_check length firstn skipn app];try reflexivity.
 rewrite IH;unfold paired_carried_check;rewrite Bool.andb_assoc;reflexivity.
Qed.
Theorem readonly_paired_runtime_runs:forall fuel iw first_types second_types(first second:runtime_loop_body)iv upper step first_values second_values memory result_left final_left result_right final_right,
 runtime_arguments_check iw first_types first_values=true->
 readonly_carried_body first->readonly_carried_body second->
 run_runtime_for fuel iw first_types first iv upper step first_values memory=Returned(result_left,final_left)->
 run_runtime_for fuel iw second_types second iv upper step second_values memory=Returned(result_right,final_right)->
 run_runtime_for fuel iw(first_types++second_types)
 (paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)first second)
 iv upper step(first_values++second_values)memory=Returned(result_left++result_right,memory).
Proof.
 intros fuel iw first_types second_types first second iv upper step first_values second_values memory result_left final_left result_right final_right
 Initial FirstReadonly SecondReadonly First Second.
 unfold run_runtime_for.
 rewrite(carried_loop_check_pointwise fuel iw(runtime_arguments_check iw(first_types++second_types))
 (paired_carried_check(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types))
 _ _ _ _ _ _ (runtime_paired_carried_check iw first_types second_types)).
 eapply readonly_paired_carried_runs;[symmetry;eapply runtime_arguments_length;exact Initial| |exact FirstReadonly|exact SecondReadonly|exact First|exact Second].
 intros; symmetry;eapply runtime_arguments_length;exact H.
Qed.

Theorem readonly_paired_runtime_evaluations:forall fuel iw first_types second_types(first second:runtime_loop_body)
 lower upper step first_values second_values memory result_left final_left result_right final_right,
 runtime_arguments_check iw first_types first_values=true->runtime_arguments_check iw second_types second_values=true->
 readonly_carried_body first->readonly_carried_body second->
 eval_runtime_for fuel iw first_types first lower upper step first_values memory=Returned(result_left,final_left)->
 eval_runtime_for fuel iw second_types second lower upper step second_values memory=Returned(result_right,final_right)->
 eval_runtime_for fuel iw(first_types++second_types)
 (paired_carried_body(length first_types)(runtime_arguments_check iw first_types)(runtime_arguments_check iw second_types)first second)
 lower upper step(first_values++second_values)memory=Returned(result_left++result_right,memory).
Proof.
 intros fuel iw first_types second_types first second lower upper step first_values second_values memory result_left final_left result_right final_right
 FirstTypes SecondTypes FirstReadonly SecondReadonly First Second.
 assert(Length:length first_values=length first_types)by(symmetry;eapply runtime_arguments_length;exact FirstTypes).
 pose proof(paired_carried_split first_values second_values)as[LeftSplit RightSplit];rewrite Length in LeftSplit,RightSplit.
 assert(CombinedTypes:runtime_arguments_check iw(first_types++second_types)(first_values++second_values)=true).
 { rewrite runtime_paired_carried_check;unfold paired_carried_check;rewrite LeftSplit,RightSplit,FirstTypes,SecondTypes;reflexivity. }
 unfold eval_runtime_for,eval_typed_for in First,Second|-*.
 rewrite FirstTypes in First;rewrite SecondTypes in Second;rewrite CombinedTypes.
 rewrite !Bool.andb_true_r in First,Second|-*.
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;step]);[|discriminate].
 destruct lower,upper,step;try discriminate.
 destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply readonly_paired_runtime_runs;[exact FirstTypes|exact FirstReadonly|exact SecondReadonly|exact First|exact Second].
Qed.
