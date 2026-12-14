(** * One candidate lane against the original block body.
    An active lane runs a renamed copy of the original block body: its guarded
    sub-block loop takes the then-branch in every iteration. An inactive lane
    returns its carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingMode FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured Structured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax CandidateSyntax ScopedPrefix.
Import ListNotations.

Section Lane.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable lane:fma_lane_shape.
Variable scope:nat->Prop.
Variable rename:nat->nat.
Hypothesis Injective:scoped_renaming_injective scope rename.
(** Renaming facts of the sub-block loop, checked by the pass. *)
Hypothesis TermRenamed:scoped_structured_region scope rename (lane_term lane) (render_fma_term_region shape).
Hypothesis SubNames:rename (loop_lower (lane_sub lane))=loop_lower (shape_sub shape) /\
  rename (loop_upper (lane_sub lane))=loop_upper (shape_sub shape) /\ rename (loop_step (lane_sub lane))=loop_step (shape_sub shape) /\
  rename (loop_induction (lane_sub lane))=loop_induction (shape_sub shape) /\ rename (lane_sub_carry lane)=shape_sub_carry shape /\
  rename (lane_carry lane)=shape_fold_carry shape /\ rename (lane_sum lane)=shape_sub_result shape.
Hypothesis SubScope:scope (loop_lower (lane_sub lane)) /\ scope (loop_upper (lane_sub lane)) /\ scope (loop_step (lane_sub lane)) /\
  scope (loop_induction (lane_sub lane)) /\ scope (lane_sub_carry lane) /\ scope (lane_carry lane) /\ scope (lane_sum lane).

Lemma scoped_bind_values : forall ids values first second next,
  scoped_renamed_environment scope rename first second -> Forall scope ids ->
  bind_runtime_values first ids values=Returned next ->
  exists other,bind_runtime_values second (map rename ids) values=Returned other /\ scoped_renamed_environment scope rename next other.
Proof.
  intros ids values first second next Agree Scope Bind.
  eapply scoped_renamed_bind_values;eassumption.
Qed.
(** The guarded sub-block loop of an active lane equals the renamed original loop. *)
Theorem active_lane_sub_loop : forall fuel first second memory local final,
  scoped_renamed_environment scope rename first second ->
  (exists flag,first (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) flag)) /\ flag<>0%Z) ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_lane_sub lane) first memory=
    Returned (local,final) ->
  exists other,eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_fma_sub shape) second memory=
    Returned (other,final) /\ scoped_renamed_environment scope rename local other.
Proof.
  intros fuel first second memory local final Agree [flag [Active Nonzero]] Run.
  destruct SubNames as [NLower [NUpper [NStep [NInduction [NSubCarry [NCarry NSum]]]]]].
  destruct SubScope as [SLower [SUpper [SStep [SInduction [SSubCarry [SCarry SSum]]]]]].
  unfold render_lane_sub,render_fma_sub,eval_instruction_in_context in Run|-*;rewrite Context in Run|-*;cbn [bind_execution] in Run|-*.
  rewrite <-NLower,<-NUpper,<-NStep,!(scoped_lookup_scalar scope rename first second) by assumption.
  replace [shape_fold_carry shape] with (map rename [lane_carry lane]) by (cbn;rewrite NCarry;reflexivity).
  rewrite (scoped_lookup_bindings [lane_carry lane] scope rename first second Agree ltac:(repeat constructor;assumption)).
  repeat match type of Run with context [bind_execution ?outcome _]=>
    let v:=fresh "v" in let E:=fresh "E" in destruct outcome as [v| | | |] eqn:E;cbn [bind_execution] in Run|-*;try discriminate end.
  cbn [length Nat.eqb andb] in Run|-*.
  unfold bind_instruction_results in Run|-*.
  match type of Run with context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?st ?vs ?m]=>
    destruct (eval_runtime_for f i t b l h st vs m) as [[out state]| | | |] eqn:Loop end;cbn [bind_execution] in Run;try discriminate.
  match goal with |- context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?st ?vs ?m]=>
    assert (Same:eval_runtime_for f i t b l h st vs m=Returned (out,state)) end.
  { unfold eval_runtime_for,eval_typed_for in Loop|-*.
    match type of Loop with context [if ?c then _ else _]=>destruct c;[|discriminate] end.
    destruct v as [? l|?],v0 as [? h|?],v1 as [? d|?];try discriminate.
    destruct (0<?signed_bits iw Index d)%Z;[|discriminate].
    eapply typed_for_complete_more_fuel;[apply le_n| |exact Loop].
    intros index values state' out' final' Body;cbn beta in Body|-*.
    destruct (bind_runtime_values first [loop_induction (lane_sub lane);lane_sub_carry lane]
      (ScalarBinding (make_bits iw Index index)::values)) as [inner| | | |] eqn:Bind;cbn [bind_execution] in Body|-*;try discriminate.
    destruct (scoped_bind_values [loop_induction (lane_sub lane);lane_sub_carry lane] _ _ _ _ Agree
      ltac:(repeat constructor;assumption) Bind) as [peer [PeerBind PeerAgree]].
    cbn [map] in PeerBind;rewrite NInduction,NSubCarry in PeerBind;rewrite PeerBind;cbn [bind_execution].
    (* the guarded body takes its then-branch *)
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Body;rewrite Context in Body;cbn [bind_execution] in Body;[discriminate|].
    unfold eval_instruction_in_context at 1 in Body;rewrite Context in Body;cbn [bind_execution] in Body.
    assert (InnerActive:inner (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) flag))).
    { eapply bind_runtime_values_preserves_existing;[exact Bind|exact Active]. }
    unfold lookup_scalar at 1 in Body;rewrite InnerActive in Body;cbn [bind_execution] in Body.
    unfold eval_runtime_if,eval_typed_if in Body.
    destruct (scalar_arguments_check iw [Integer W1] [Bits (Integer W1) flag]);[|discriminate].
    destruct (flag=?0)%Z eqn:Zero;[apply Z.eqb_eq in Zero;contradiction|].
    unfold bind_instruction_results,check_typed_region_result in Body.
    destruct (eval_region_in_context fuel iw cfg context YieldExit [fma_f32] (lane_term lane) inner state') as [[vs m']| | | |] eqn:Term;
      cbn [bind_execution] in Body;try discriminate.
    destruct (runtime_arguments_check iw [fma_f32] vs) eqn:Typed;cbn [bind_execution] in Body;[|discriminate].
    destruct (bind_runtime_values inner [lane_guard lane] vs) as [guarded| | | |] eqn:Guard;cbn [bind_execution] in Body;try discriminate.
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Body;rewrite Context in Body;cbn [bind_execution exit_eqb] in Body;[discriminate|].
    unfold check_runtime_region_result,check_typed_region_result in Body.
    destruct vs as [|value [|other rest]];cbn [bind_runtime_values] in Guard;try discriminate;
      [|unfold bind_fresh in Guard;destruct (inner (lane_guard lane));cbn [bind_execution bind_runtime_values] in Guard;discriminate].
    cbn [lookup_bindings] in Body.
    unfold bind_fresh in Guard;destruct (inner (lane_guard lane));cbn [bind_execution] in Guard;[discriminate|];inversion Guard;subst guarded.
    cbn in Body;rewrite Nat.eqb_refl in Body;cbn [bind_execution] in Body.
    assert (Out:out'=[value] /\ final'=m').
    { revert Body;cbn;match goal with |- context [if ?c then _ else _]=>destruct c end;intro Body;inversion Body;auto. }
    destruct Out;subst.
    pose proof (scoped_structured_region_execution _ scope rename iw cfg context YieldExit [fma_f32] _ _ inner peer state' [value] _
      Context Injective PeerAgree TermRenamed Term) as Original.
    unfold fma_fma;apply (region_complete_more_fuel (S fuel) (S (S fuel)));[lia|exact Original].
  }
  rewrite Same;cbn [bind_execution].
  destruct (bind_runtime_values first [lane_sum lane] out) as [bound| | | |] eqn:Bind;cbn [bind_execution] in Run;try discriminate.
  inversion Run;subst.
  destruct (scoped_bind_values [lane_sum lane] _ _ _ _ Agree ltac:(repeat constructor;assumption) Bind) as [peer [PeerBind PeerAgree]].
  cbn [map] in PeerBind;rewrite NSum in PeerBind;rewrite PeerBind;cbn [bind_execution].
  exists peer;split;[reflexivity|exact PeerAgree].
Qed.
End Lane.

(** A carried loop whose every iteration returns its carry returns its initial carry. *)
Theorem constant_carry_loop : forall fuel iw types (body:runtime_loop_body) iv upper step c memory out final,
  (forall index carried values state,body index [carried] memory=Returned (values,state) -> values=[carried] /\ state=memory) ->
  run_runtime_for fuel iw types body iv upper step [c] memory=Returned (out,final) -> out=[c] /\ final=memory.
Proof.
  induction fuel as [|fuel IH];intros iw types body iv upper step c memory out final Body Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (iv<?upper)%Z;[discriminate|inversion Run;auto].
  - destruct (iv<?upper)%Z;[|inversion Run;auto].
    destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    unfold check_typed_region_result in Run.
    destruct (body iv [c] memory) as [[values state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    destruct (Body _ _ _ _ Step) as [-> ->].
    destruct (runtime_arguments_check iw types [c]);[|discriminate].
    eapply IH;eassumption.
Qed.
Section Inactive.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable lane:fma_lane_shape.
Hypothesis Distinct:loop_induction (lane_sub lane)<>lane_active lane /\ lane_sub_carry lane<>lane_active lane /\
  lane_guard lane<>lane_sub_carry lane.
Theorem inactive_lane_sub_loop : forall fuel first memory local final c,
  first (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) 0)) ->
  first (lane_carry lane)=Some c ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_lane_sub lane) first memory=
    Returned (local,final) ->
  final=memory /\ bind_runtime_values first [lane_sum lane] [c]=Returned local.
Proof.
  intros fuel first memory local final c Inactive Carry Run.
  destruct Distinct as [IndexActive [CarryActive GuardCarry]].
  unfold render_lane_sub,eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  repeat match type of Run with context [bind_execution (lookup_scalar ?e ?i) _]=>
    let v:=fresh "v" in let E:=fresh "E" in destruct (lookup_scalar e i) as [v| | | |] eqn:E;cbn [bind_execution] in Run;try discriminate end.
  cbn [lookup_bindings] in Run;rewrite Carry in Run;cbn [bind_execution length Nat.eqb andb] in Run.
  unfold bind_instruction_results in Run.
  match type of Run with context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?st ?vs ?m]=>
    destruct (eval_runtime_for f i t b l h st vs m) as [[out state]| | | |] eqn:Loop end;cbn [bind_execution] in Run;try discriminate.
  unfold eval_runtime_for,eval_typed_for in Loop.
  match type of Loop with context [if ?cond then _ else _]=>destruct cond;[|discriminate] end.
  destruct v as [? l|?],v0 as [? h|?],v1 as [? d|?];try discriminate.
  destruct (0<?signed_bits iw Index d)%Z;[|discriminate].
  match type of Loop with context [run_typed_for _ _ _ ?b _ _ _ _ _]=>set (body:=b) in Loop end.
  assert (Iterations:forall index carried values state',body index [carried] memory=Returned (values,state') ->
    values=[carried] /\ state'=memory).
  { intros index carried values state' Body;unfold body in Body;cbn beta in Body.
    destruct (bind_runtime_values first [loop_induction (lane_sub lane);lane_sub_carry lane]
      [ScalarBinding (make_bits iw Index index);carried]) as [inner| | | |] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    assert (InnerActive:inner (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) 0)))
      by (eapply bind_runtime_values_preserves_existing;[exact Bind|exact Inactive]).
    assert (InnerCarry:inner (lane_sub_carry lane)=Some carried).
    { cbn [bind_runtime_values] in Bind;unfold bind_fresh in Bind.
      destruct (first (loop_induction (lane_sub lane)));cbn [bind_execution] in Bind;[discriminate|].
      destruct (Nat.eqb (lane_sub_carry lane) (loop_induction (lane_sub lane))) eqn:Same;cbn [bind_execution] in Bind;[discriminate|].
      destruct (first (lane_sub_carry lane));cbn [bind_execution] in Bind;[discriminate|].
      inversion Bind;subst;cbn;rewrite Nat.eqb_refl;reflexivity. }
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Body;rewrite Context in Body;cbn [bind_execution] in Body;[discriminate|].
    unfold eval_instruction_in_context at 1 in Body;rewrite Context in Body;cbn [bind_execution] in Body.
    unfold lookup_scalar at 1 in Body;rewrite InnerActive in Body;cbn [bind_execution] in Body.
    unfold eval_runtime_if,eval_typed_if in Body.
    match type of Body with context [if scalar_arguments_check ?a ?b ?c then _ else _]=>destruct (scalar_arguments_check a b c);[|discriminate] end.
    cbn [Z.eqb] in Body.
    destruct fuel as [|fuel];cbn [eval_region_in_context] in Body;rewrite Context in Body;cbn [bind_execution exit_eqb] in Body;[discriminate|].
    unfold check_runtime_region_result,check_typed_region_result,bind_instruction_results in Body;cbn [lookup_bindings] in Body.
    rewrite InnerCarry in Body;cbn [bind_execution] in Body.
    cbn [bind_execution bind_runtime_values] in Body;unfold bind_fresh in Body.
    unfold fma_f32 in Body;destruct (runtime_arguments_check iw [FloatingType Binary32] [carried]);cbn [bind_execution] in Body;[|discriminate].
    destruct (runtime_arguments_check iw [FloatingType Binary32] [carried]);cbn [bind_execution] in Body;[|discriminate].
    destruct (inner (lane_guard lane)) eqn:Guard;cbn [bind_execution] in Body;[discriminate|].
    rewrite Nat.eqb_refl in Body;cbn [bind_execution] in Body.
    repeat (match type of Body with context [runtime_arguments_check ?a ?b ?c]=>
      destruct (runtime_arguments_check a b c);cbn [bind_execution] in Body;[|discriminate] end).
    inversion Body;auto. }
  destruct (constant_carry_loop fuel iw [fma_f32] body _ _ _ c memory out state Iterations Loop) as [-> ->].
  destruct (bind_runtime_values first [lane_sum lane] [c]);cbn [bind_execution] in Run;inversion Run;subst;split;reflexivity.
Qed.
End Inactive.
