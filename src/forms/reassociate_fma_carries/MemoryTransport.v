(** * Store-free regions read the same values from memories that differ only
    in one allocation that none of their load views names. They return the
    memory they started with. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured RuntimeMemory Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
Import ListNotations.

Definition memories_agree_except (excluded:nat) (first second:byte_memory) :=
  forall id,id<>excluded -> first id=second id.
Definition binding_view (binding:runtime_binding) :=
  match binding with MemrefBinding view | FloatingMemrefBinding _ view=>Some view | _=>None end.
Definition views_avoid (excluded:nat) (views:list nat) (env:runtime_environment) :=
  forall id,In id views -> exists binding,env id=Some binding /\
    forall view,binding_view binding=Some view -> view_allocation view<>excluded.
Definition transport_primitiveb views instruction :=
  match instruction with
  | ScalarInstruction _ _ _ | FloatingInstruction _ _ _ | DimInstruction _ _ _=>true
  | LoadInstruction _ view _=>existsb (Nat.eqb view) views
  | _=>false end.
Fixpoint transport_regionb views region :=
  match region with
  | RegionEnd _ _=>true
  | RegionDo instruction following=>
    (match instruction with
     | ForInstruction _ _ _ _ _ _ _ _ body=>transport_regionb views body
     | IfInstruction _ _ _ yes no=>transport_regionb views yes && transport_regionb views no
     | _=>transport_primitiveb views instruction end) && transport_regionb views following end.
Definition transport_instructionb views instruction :=
  match instruction with
  | ForInstruction _ _ _ _ _ _ _ _ body=>transport_regionb views body
  | IfInstruction _ _ _ yes no=>transport_regionb views yes && transport_regionb views no
  | _=>transport_primitiveb views instruction end.

Lemma views_avoid_extend : forall excluded views first second,
  existing_bindings_preserved first second -> views_avoid excluded views first -> views_avoid excluded views second.
Proof.
  intros excluded views first second Frame Avoid id Inside.
  destruct (Avoid id Inside) as [binding [Bound Views]];exists binding;split;[apply Frame;exact Bound|exact Views].
Qed.
Lemma views_avoid_bind : forall excluded views first ids values second,
  bind_runtime_values first ids values=Returned second -> views_avoid excluded views first -> views_avoid excluded views second.
Proof. intros;eapply views_avoid_extend;[eapply bind_runtime_values_preserves_existing;eassumption|eassumption]. Qed.
(* Reading in the other memory: the view allocation is the same. *)
Lemma transport_load : forall iw cfg context excluded first second binding args,
  memories_agree_except excluded first second ->
  (forall view,binding_view binding=Some view -> view_allocation view<>excluded) ->
  eval_runtime_memref_load iw cfg context first binding args=eval_runtime_memref_load iw cfg context second binding args.
Proof.
  intros iw cfg context excluded first second binding args Agree Avoid.
  unfold eval_runtime_memref_load,traced_runtime_memref_load.
  destruct (runtime_view_check binding);[|reflexivity].
  destruct (runtime_view_layout binding) as [view|] eqn:Layout;[|reflexivity].
  assert (Same:first (view_allocation view)=second (view_allocation view)).
  { apply Agree;apply Avoid.
    destruct binding;cbn in Layout|-*;try discriminate;
      repeat match type of Layout with context[match ?x with _=>_ end]=>destruct x end;
      try discriminate;inversion Layout;subst;reflexivity. }
  unfold traced_memref_load,eval_memref_load,admit_descriptor,eval_byte_load,record_load.
  rewrite Same;reflexivity.
Qed.

Definition region_transports excluded views (run:region_runner) :=
  forall expected types body env first second values final,
  transport_regionb views body=true -> memories_agree_except excluded first second -> views_avoid excluded views env ->
  run expected types body env first=Returned (values,final) ->
  final=first /\ run expected types body env second=Returned (values,second).
Ltac transport_step H :=
  match type of H with context [bind_execution ?outcome _]=>
    let v:=fresh "v" in let E:=fresh "E" in destruct outcome as [v| | | |] eqn:E;cbn [bind_execution] in H;try discriminate end.
Lemma transport_loop : forall fuel iw types (first_body second_body:runtime_loop_body) excluded iv upper step values first second out final,
  memories_agree_except excluded first second ->
  (forall iv values out final,first_body iv values first=Returned (out,final)->final=first /\ second_body iv values second=Returned (out,second)) ->
  run_runtime_for fuel iw types first_body iv upper step values first=Returned (out,final) ->
  final=first /\ run_runtime_for fuel iw types second_body iv upper step values second=Returned (out,second).
Proof.
  induction fuel as [|fuel IH];intros iw types first_body second_body excluded iv upper step values first second out final Agree Body Run;
    unfold run_runtime_for in Run|-*;cbn [run_typed_for] in Run|-*;destruct (iv<?upper)%Z;try (inversion Run;subst;auto;fail);try discriminate.
  destruct (signed_index_rangeb iw (iv+step));[|discriminate].
  unfold check_typed_region_result in Run|-*.
  destruct (first_body iv values first) as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
  destruct (Body _ _ _ _ Step) as [-> Second];rewrite Second;cbn [bind_execution].
  destruct (runtime_arguments_check iw types next);[|discriminate].
  eapply IH;eassumption.
Qed.

Lemma transport_eval_for : forall fuel iw types (first_body second_body:runtime_loop_body) excluded lower upper step values first second out final,
  memories_agree_except excluded first second ->
  (forall iv values out final,first_body iv values first=Returned (out,final)->final=first /\ second_body iv values second=Returned (out,second)) ->
  eval_runtime_for fuel iw types first_body lower upper step values first=Returned (out,final) ->
  final=first /\ eval_runtime_for fuel iw types second_body lower upper step values second=Returned (out,second).
Proof.
  intros fuel iw types first_body second_body excluded lower upper step values first second out final Agree Body Run.
  unfold eval_runtime_for,eval_typed_for in Run|-*.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step] && runtime_arguments_check iw types values);[|discriminate].
  destruct lower as [? lo|?],upper as [? hi|?],step as [? delta|?];try discriminate.
  destruct (0<?signed_bits iw Index delta)%Z;[|discriminate].
  eapply transport_loop;eassumption.
Qed.
Theorem transport_instruction : forall iw cfg context excluded views fuel run instruction env first second local final,
  region_transports excluded views run -> transport_instructionb views instruction=true ->
  memories_agree_except excluded first second -> views_avoid excluded views env ->
  eval_instruction_in_context iw cfg context fuel run instruction env first=Returned (local,final) ->
  final=first /\ eval_instruction_in_context iw cfg context fuel run instruction env second=Returned (local,second).
Proof.
  intros iw cfg context excluded views fuel run instruction env first second local final Runner Checked Agree Avoid Run.
  destruct instruction as [result operation operands|result view indices|view value indices|result view dimension|result source ty|
    result source offsets sizes steps ty|result operation operands|operation operands|condition ids types yes no|
    lower upper step induction arguments initial results types body|result operation operands|name];
    cbn [transport_instructionb transport_primitiveb] in Checked;try discriminate;
    unfold eval_instruction_in_context in Run|-*;
    destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  - repeat transport_step Run;inversion Run;subst;clear Run;split;[reflexivity|];repeat (first [rewrite E|rewrite E0|rewrite E1|rewrite E2|rewrite E3|progress cbn]);reflexivity.
  - transport_step Run.
    pose proof E as View;unfold lookup_runtime_view in View.
    assert (Inside:In view views) by (apply existsb_exists in Checked as [other [Member Same]];apply Nat.eqb_eq in Same;subst;exact Member).
    destruct (Avoid view Inside) as [binding [Bound Views]];rewrite Bound in View.
    assert (Load:forall args,eval_runtime_memref_load iw cfg (execution_access_context context) first v args=
      eval_runtime_memref_load iw cfg (execution_access_context context) second v args).
    { intros;apply transport_load with (excluded:=excluded);[exact Agree|].
      intros found Found;apply Views.
      destruct binding;cbn in View|-*;try discriminate;inversion View;subst;cbn in Found;try discriminate;exact Found. }
    try rewrite E;cbn [bind_execution].
    transport_step Run;try rewrite E0;cbn [bind_execution].
    rewrite <-Load.
    transport_step Run;try rewrite E1;cbn [bind_execution].
    transport_step Run;try rewrite E2;cbn [bind_execution].
    inversion Run;subst;split;reflexivity.
  - repeat transport_step Run;inversion Run;subst;clear Run;split;[reflexivity|];repeat (first [rewrite E|rewrite E0|rewrite E1|rewrite E2|rewrite E3|progress cbn]);reflexivity.
  - transport_step Run;try rewrite E;cbn [bind_execution].
    unfold eval_runtime_if,eval_typed_if in Run|-*.
    apply Bool.andb_true_iff in Checked as [Yes No].
    destruct (scalar_arguments_check iw [Integer W1] [v]);[|discriminate].
    destruct v as [? z|?];[|discriminate].
    unfold bind_instruction_results,check_typed_region_result in Run|-*.
    destruct (z=?0)%Z.
    + destruct (run YieldExit types no env first) as [[out state]| | | |] eqn:Branch;cbn [bind_execution] in Run;try discriminate.
      destruct (Runner _ _ _ _ _ _ _ _ No Agree Avoid Branch) as [-> Second];rewrite Second;cbn [bind_execution].
      destruct (runtime_arguments_check iw types out);[|discriminate];cbn [bind_execution] in Run|-*.
      transport_step Run;try rewrite E0;cbn [bind_execution];inversion Run;subst;split;reflexivity.
    + destruct (run YieldExit types yes env first) as [[out state]| | | |] eqn:Branch;cbn [bind_execution] in Run;try discriminate.
      destruct (Runner _ _ _ _ _ _ _ _ Yes Agree Avoid Branch) as [-> Second];rewrite Second;cbn [bind_execution].
      destruct (runtime_arguments_check iw types out);[|discriminate];cbn [bind_execution] in Run|-*.
      transport_step Run;try rewrite E0;cbn [bind_execution];inversion Run;subst;split;reflexivity.
  - transport_step Run;try rewrite E;cbn [bind_execution].
    transport_step Run;try rewrite E0;cbn [bind_execution].
    transport_step Run;try rewrite E1;cbn [bind_execution].
    transport_step Run;try rewrite E2;cbn [bind_execution].
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types));[|discriminate].
    unfold bind_instruction_results in Run|-*.
    destruct (eval_runtime_for fuel iw types _ v v0 v1 v2 first) as [[out state]| | | |] eqn:Loop;cbn [bind_execution] in Run;try discriminate.
    assert (BodyT:forall iv carried out' final',
      (fun iv carried m=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried))
        (fun local=>run YieldExit types body local m)) iv carried first=Returned (out',final') ->
      final'=first /\ (fun iv carried m=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried))
        (fun local=>run YieldExit types body local m)) iv carried second=Returned (out',second)).
    { intros iv carried out' final' Body;cbn beta in Body|-*.
      destruct (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried)) as [inner| | | |] eqn:Bind;
        cbn [bind_execution] in Body|-*;try discriminate.
      apply (Runner _ _ _ _ _ _ _ _ Checked Agree);[eapply views_avoid_bind;[exact Bind|exact Avoid]|exact Body]. }
    destruct (transport_eval_for _ _ _ _ _ _ _ _ _ _ _ _ _ _ Agree BodyT Loop) as [Same Second];subst state.
    rewrite Second;cbn [bind_execution].
    transport_step Run;inversion Run;subst;split;reflexivity.
  - repeat transport_step Run;inversion Run;subst;clear Run;split;[reflexivity|];repeat (first [rewrite E|rewrite E0|rewrite E1|rewrite E2|rewrite E3|progress cbn]);reflexivity.
Qed.
Theorem transport_region : forall fuel iw cfg context excluded views,
  region_transports excluded views (eval_region_in_context fuel iw cfg context).
Proof.
  induction fuel as [|fuel IH];intros iw cfg context excluded views expected types body env first second values final Checked Agree Avoid Run;
    cbn [eval_region_in_context] in Run|-*;
    destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected);[|discriminate].
    unfold check_runtime_region_result,check_typed_region_result in Run|-*.
    destruct (lookup_bindings env ids) as [bindings| | | |];cbn [bind_execution] in Run|-*;try discriminate.
    destruct (runtime_arguments_check iw types bindings);[|discriminate].
    inversion Run;subst;split;reflexivity.
  - cbn [transport_regionb] in Checked;apply Bool.andb_true_iff in Checked as [Head Tail].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env first)
      as [[local state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    assert (HeadChecked:transport_instructionb views instruction=true) by (destruct instruction;exact Head).
    destruct (transport_instruction iw cfg context excluded views fuel _ instruction env first second local state
      (IH iw cfg context excluded views) HeadChecked Agree Avoid Step) as [-> Second].
    rewrite Second;cbn [bind_execution].
    apply (IH iw cfg context excluded views expected types following local first second values final Tail Agree);[|exact Run].
    eapply views_avoid_extend;[eapply structured_instruction_preserves_existing;exact Step|exact Avoid].
Qed.
(** Instruction lists, as executed by [eval_instruction_prefix]. *)
From Kcert.Analyses.prefix Require Import PrefixExecution.
Theorem transport_prefix : forall instructions fuel iw cfg context excluded views env first second remaining local final,
  forallb (transport_instructionb views) instructions=true ->
  memories_agree_except excluded first second -> views_avoid excluded views env ->
  eval_instruction_prefix fuel iw cfg context instructions env first=Returned (remaining,(local,final)) ->
  final=first /\ eval_instruction_prefix fuel iw cfg context instructions env second=Returned (remaining,(local,second)).
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context excluded views env first second remaining local final
    Checked Agree Avoid Run;cbn [eval_instruction_prefix] in Run|-*.
  - inversion Run;subst;split;reflexivity.
  - apply Bool.andb_true_iff in Checked as [Head Tail].
    destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run|-*;try discriminate.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env first)
      as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    destruct (transport_instruction iw cfg context excluded views fuel _ instruction env first second next state
      (transport_region fuel iw cfg context excluded views) Head Agree Avoid Step) as [-> Second].
    rewrite Second;cbn [bind_execution].
    eapply IH;[exact Tail|exact Agree| |exact Run].
    eapply views_avoid_extend;[eapply structured_instruction_preserves_existing;exact Step|exact Avoid].
Qed.
