(** Exact environment framing includes absent bindings, so generated results
    cannot consume original prefix freshness or change original live reads. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR StaticStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport prefix.PrefixExecution execution.StructuredBindingFrame.
Import ListNotations.

Lemma bind_binding_result_outside_ids:forall environment result outcome memory local final,
 bind_binding_result environment result outcome memory=Returned(local,final)->
 forall id,id<>result ->local id=environment id.
Proof.
 intros environment result outcome memory local final Execute id Different;unfold bind_binding_result in Execute.
 destruct outcome as[value|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_fresh environment result value)as[next|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;eapply bind_fresh_outside_ids;eassumption.
Qed.

Lemma bind_instruction_results_outside_ids:forall environment results outcome local final,
 bind_instruction_results environment results outcome=Returned(local,final)->
 forall id,~In id results ->local id=environment id.
Proof.
 intros environment results outcome local final Execute id Excluded;unfold bind_instruction_results in Execute.
 destruct outcome as[[values memory]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values environment results values)as[next|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 inversion Execute;subst;eapply bind_runtime_values_outside_ids;eassumption.
Qed.

Theorem actual_instruction_outside_results:forall iw cfg context fuel run instruction environment memory local final,
 eval_instruction_in_context iw cfg context fuel run instruction environment memory=Returned(local,final)->
 forall id,~In id(instruction_result_ids instruction)->local id=environment id.
Proof.
 intros iw cfg context fuel run instruction environment memory local final Execute id Excluded.
 destruct instruction;unfold eval_instruction_in_context in Execute;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
 all:cbn[instruction_result_ids]in Excluded.
 all:try(eapply bind_binding_result_outside_ids;[exact Execute|intro E;apply Excluded;cbn;auto]).
 all:try(destruct context;[discriminate|]).
 all:repeat match type of Execute with
 |context[bind_execution ?outcome _]=>let value:=fresh"value"in let reason:=fresh"reason"in let Part:=fresh"Part"in
 destruct outcome as[value|reason| |reason|reason]eqn:Part;cbn[bind_execution]in Execute;try discriminate end.
 all:try(eapply bind_instruction_results_outside_ids;[exact Execute|exact Excluded]).
 all:try(destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));
 [eapply bind_instruction_results_outside_ids;[exact Execute|exact Excluded]|discriminate]).
 all:inversion Execute;subst;try reflexivity.
 all:eapply bind_fresh_outside_ids;[eassumption|intro E;apply Excluded;cbn;auto].
Qed.

Definition runtime_prefix_result_ids instructions:=flat_map instruction_result_ids instructions.
Theorem actual_prefix_outside_results:forall instructions fuel iw cfg context environment memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions environment memory=Returned(remaining,(local,final))->
 forall id,~In id(runtime_prefix_result_ids instructions)->local id=environment id.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context environment memory remaining local final Execute id Excluded.
 - cbn[eval_instruction_prefix]in Execute;inversion Execute;reflexivity.
 - cbn[eval_instruction_prefix]in Execute.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction environment memory)
    as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   assert(Head:~In id(instruction_result_ids instruction)).
   { intro Member;apply Excluded;unfold runtime_prefix_result_ids;cbn[flat_map];apply in_or_app;left;exact Member. }
   assert(Tail:~In id(runtime_prefix_result_ids following)).
   { intro Member;apply Excluded;unfold runtime_prefix_result_ids;cbn[flat_map];apply in_or_app;right;exact Member. }
   rewrite(IH _ _ _ _ _ _ _ _ _ Execute _ Tail);eapply actual_instruction_outside_results;eassumption.
Qed.

Lemma bind_runtime_head_lookup:forall environment head ids value values after,
 bind_runtime_values environment(head::ids)(value::values)=Returned after ->after head=Some value.
Proof.
 intros environment head ids value values after Bind;cbn[bind_runtime_values]in Bind.
 destruct(bind_fresh environment head value)as[local|reason| |reason|reason]eqn:Head;
 cbn[bind_execution]in Bind;try discriminate.
 eapply bind_runtime_values_preserves_existing;[exact Bind|eapply bind_fresh_lookup;exact Head].
Qed.

Theorem paired_runtime_head_readset:forall observations first second head first_ids second_ids value first_values second_values first_local second_local,
 environments_agree_on observations first second ->
 (forall id,In id observations ->~In id(first_ids++second_ids))->
 bind_runtime_values first(head::first_ids)(value::first_values)=Returned first_local ->
 bind_runtime_values second(head::second_ids)(value::second_values)=Returned second_local ->
 environments_agree_on observations first_local second_local.
Proof.
 intros observations first second head first_ids second_ids value first_values second_values first_local second_local
 Agree Excluded First Second id Member.
 destruct(Nat.eq_dec id head)as[->|Different].
 - rewrite(bind_runtime_head_lookup _ _ _ _ _ _ First),(bind_runtime_head_lookup _ _ _ _ _ _ Second);reflexivity.
 - rewrite(bind_runtime_values_outside_ids _ _ _ _ First id
  ltac:(intros[Equal|Inside];[congruence|apply(Excluded id Member);apply in_or_app;left;exact Inside])).
   rewrite(bind_runtime_values_outside_ids _ _ _ _ Second id
  ltac:(intros[Equal|Inside];[congruence|apply(Excluded id Member);apply in_or_app;right;exact Inside])).
   apply Agree;exact Member.
Qed.

Definition result_ids_disjointb observed modified:=
 forallb(fun id=>negb(existsb(Nat.eqb id)modified))observed.
Lemma result_ids_disjointb_sound:forall observed modified,
 result_ids_disjointb observed modified=true ->forall id,In id observed ->~In id modified.
Proof.
 intros observed modified Checked id Member Changed;unfold result_ids_disjointb in Checked.
 apply forallb_forall with(x:=id)in Checked;[|exact Member].
 apply Bool.negb_true_iff in Checked.
 assert(Found:existsb(Nat.eqb id)modified=true).
 { apply existsb_exists;exists id;split;[exact Changed|apply Nat.eqb_refl]. }
 congruence.
Qed.
