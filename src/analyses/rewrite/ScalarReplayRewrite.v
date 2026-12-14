(** * Check fresh scalar replay at a source path.
    Completed original definitions supply expression facts. A checked identity
    bound supplies freshness through prefixes and typed loop entry. The
    candidate has enough budget for the inserted work and retains all bytes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.ScalarReplayFacts rewrite.ScalarReplayMemory execution.RegionComparison rewrite.SequenceScheduling memory.StoreSchedulingCheck base.BoundedEnvironment execution.BoundedStructured base.BoundedBindingDomain execution.ExecutionBudget execution.ControlBudget.
Import ListNotations.
From Kcert.Analyses.execution Require Import StructuredEquality StructuredFuelMonotonicity.
Fixpoint replay_take_instructions count region := match count with
  | O=>Some ([],region)
  | S remaining=>match region with
    | RegionDo instruction next=>match replay_take_instructions remaining next with
      | Some (prefix,last)=>Some (instruction::prefix,last) | None=>None end
    | _=>None end end.
Theorem replay_take_instructions_sound : forall count region prefix last,
  replay_take_instructions count region=Some (prefix,last) ->
  List.length prefix=count /\ region=fold_right RegionDo last prefix.
Proof.
  induction count as [|count IH];intros region prefix last E.
  - inversion E;subst;split;reflexivity.
  - destruct region;[discriminate|];cbn [replay_take_instructions] in E.
    destruct (replay_take_instructions count region) as [[instructions tail]|] eqn:Etake;[|discriminate].
    inversion E;subst;destruct (IH _ _ _ Etake) as [Hlen ->];split;cbn;[rewrite Hlen|];reflexivity.
Qed.
Definition replay_site_check extra width bound facts first second :=
  match replay_take_instructions extra second with
  | Some (prefix,last)=>match scalar_replay_prefix_check bound facts [] prefix with
    | Some aliases=>scalar_replay_ids_uniqueb prefix && replay_memory_region_check width aliases first last
    | None=>false end
  | None=>false end.
(** An unchanged structured prefix can finish with the larger target budget.
    Existing scalar facts survive it because successful SSA execution preserves
    all prior bindings. Primitive operand commutations retain their old rule. *)
Definition replay_prefix_equivalence_check first second :=
  if structured_instruction_eq_dec first second then true else primitive_equivalence_check first second.
Theorem replay_prefix_complete_more_fuel : forall first second,
  replay_prefix_equivalence_check first second=true ->
  forall first_fuel second_fuel iw cfg context env memory local final,
  (first_fuel<=second_fuel)%nat ->
  eval_instruction_in_context iw cfg context first_fuel
    (eval_region_in_context first_fuel iw cfg context) first env memory=Returned(local,final) ->
  eval_instruction_in_context iw cfg context second_fuel
    (eval_region_in_context second_fuel iw cfg context) second env memory=Returned(local,final).
Proof.
  intros first second Checked first_fuel second_fuel iw cfg context env memory local final Fuel Run.
  unfold replay_prefix_equivalence_check in Checked.
  destruct(structured_instruction_eq_dec first second)as[Equal|Different].
  - subst second;eapply instruction_complete_more_fuel;[exact Fuel| |exact Run].
    intros expected types body environment state values last Execute.
    eapply region_complete_more_fuel;[exact Fuel|exact Execute].
  - destruct(primitive_equivalence_check_sound _ _ Checked)as[Primitive[_ Equal]].
    rewrite <-Equal.
    rewrite <-(scheduling_primitive_budget_independent first iw cfg context first_fuel second_fuel
      (eval_region_in_context first_fuel iw cfg context)
      (eval_region_in_context second_fuel iw cfg context)env memory Primitive).
    exact Run.
Qed.
Fixpoint scalar_replay_path_check extra width bound facts path first second {struct first} := match path,first,second with
  | [0%nat],_,_=>replay_site_check extra width bound facts first second
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
      RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
        (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) &&
      scalar_replay_path_check extra width bound facts (position::rest) body next_body && region_equivalence_check following next
  | S position::rest,RegionDo instruction following,RegionDo replaced next=>
      replay_prefix_equivalence_check instruction replaced &&
      scalar_replay_path_check extra width bound (advance_scalar_execution_facts facts instruction) (position::rest) following next
  | _,_,_=>false end.
Lemma bounded_for_replay_body : forall bound lower upper step induction arguments initial results types body,
  bounded_structured_instruction bound (ForInstruction lower upper step induction arguments initial results types body) ->
  identities_below bound (induction::arguments) /\ bounded_structured_region bound body.
Proof.
  intros bound lower upper step induction arguments initial results types body H.
  unfold bounded_structured_instruction,identities_below in H;cbn [structured_instruction_identities] in H.
  repeat rewrite Forall_app in H;destruct H as [Hcontrol [Hargs [Hinitial [Hresults Hbody]]]].
  split;[constructor;[inversion Hcontrol;subst;repeat match goal with H:Forall _ (_::_) |- _=>inversion H;clear H;subst end;assumption|exact Hargs]|exact Hbody].
Qed.
Lemma replay_prefix_result_bound : forall prefix bound facts aliases final,
  scalar_replay_prefix_check bound facts aliases prefix=Some final ->
  forall id,In id (replay_result_ids prefix) -> (bound<=id)%nat.
Proof.
  induction prefix as [|instruction rest IH];intros bound facts aliases final H id Hin;[contradiction|].
  destruct instruction;cbn [scalar_replay_prefix_check] in H;try discriminate.
  destruct (Nat.leb bound result) eqn:Hr;[|discriminate].
  destruct (find_scalar_replay facts aliases operation operands) as [original|];[|discriminate].
  cbn [replay_result_ids map replay_scalar_result] in Hin;destruct Hin as [<-|Hin].
  - apply Nat.leb_le;exact Hr.
  - eapply IH;[exact H|exact Hin].
Qed.
Theorem replay_site_check_complete : forall extra width bound facts first second,
  replay_site_check extra width bound facts first second=true ->
  forall fuel iw cfg context expected types env memory out final,
  scalar_execution_models iw facts env -> environment_absent_above bound env -> bounded_structured_region bound first ->
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context (extra+fuel) iw cfg context expected types second env memory=Returned (out,final).
Proof.
  intros extra width bound facts first second H fuel iw cfg context expected types env memory out final Hfacts Habsent Hbound E.
  unfold replay_site_check in H;destruct (replay_take_instructions extra second) as [[prefix last]|] eqn:Etake;[|discriminate].
  destruct (scalar_replay_prefix_check bound facts [] prefix) as [aliases|] eqn:Hprefix;[|discriminate].
  apply Bool.andb_true_iff in H as [Hunique Hmemory].
  destruct (replay_take_instructions_sound _ _ _ _ Etake) as [Hlength ->];rewrite <-Hlength.
  assert (Hcontext:check_execution_context iw context=Returned tt).
  { destruct fuel;cbn [eval_region_in_context] in E;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
      cbn [bind_execution] in E;try discriminate;reflexivity. }
  eapply scalar_replay_memory_complete with (prefix:=prefix) (fuel:=fuel);[exact Hprefix|apply scalar_replay_ids_uniqueb_spec;exact Hunique| |exact Hcontext|exact Hfacts|apply live_scalar_aliases_empty|exact Hbound|exact Hmemory|exact E].
  intros id Hin;apply Habsent.
  eapply replay_prefix_result_bound;[exact Hprefix|exact Hin].

Qed.
Theorem scalar_replay_path_check_complete : forall first extra width bound facts path second,
  scalar_replay_path_check extra width bound facts path first second=true ->
  forall fuel iw cfg context expected types env memory out final,
  scalar_execution_models iw facts env -> environment_absent_above bound env -> bounded_structured_region bound first ->
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context (extra+fuel) iw cfg context expected types second env memory=Returned (out,final).
Proof.
  fix IH 1;intros first extra width bound facts path second H fuel iw cfg context expected types env memory out final Hfacts Habsent Hbound E.
  destruct path as [|[|position] rest];[destruct first;discriminate| |].
  - destruct rest as [|position rest].
    + destruct first;cbn [scalar_replay_path_check] in H;
        eapply replay_site_check_complete;eassumption.
    + destruct first as [kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
      destruct second as [kind ids|replaced next];[discriminate|];destruct replaced;try discriminate.
      cbn [scalar_replay_path_check] in H;repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hheaders Hbody] Htail].
      destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hheaders)
        as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
      apply bounded_structured_do in Hbound as [Hhead Hfollowing].
      destruct (bounded_for_replay_body _ _ _ _ _ _ _ _ _ _ Hhead) as [Hbinders Hbodybound].
      destruct fuel as [|fuel];[cbn [eval_region_in_context] in E;destruct (check_execution_context iw context) as [[]|reason| |reason|reason];discriminate|].
      replace (extra+S fuel) with (S (extra+fuel)) by lia.
      cbn [eval_region_in_context] in E |- *.
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
        cbn [bind_execution] in E |- *;try discriminate.
      destruct (eval_instruction_in_context iw cfg context fuel _
        (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types1 body) env memory)
        as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
      assert (Enext:eval_instruction_in_context iw cfg context (extra+fuel) (eval_region_in_context (extra+fuel) iw cfg context)
        (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types1 body0) env memory=Returned (local,state)).
      { eapply for_bounded_body_budget_complete with (P:=scalar_execution_models iw facts) (bound:=bound) (fuel:=fuel).
        - lia.
        - apply scalar_execution_models_frame.
        - exact Hfacts.
        - exact Habsent.
        - exact Hbinders.
        - intros;eapply IH;[exact Hbody|eassumption|eassumption|exact Hbodybound|eassumption].
        - exact Estep. }
      rewrite Enext;cbn [bind_execution].
      rewrite <-(equivalent_regions_execute_identically (extra+fuel) _ _ (region_equivalence_check_sound _ _ Htail)).
      eapply region_budget_complete with (fuel:=fuel);[lia|exact E].
  - destruct first as [kind ids|instruction following];[discriminate|].
    destruct second as [kind ids|replaced next];[discriminate|].
    cbn [scalar_replay_path_check] in H;apply Bool.andb_true_iff in H as [Hhead Htail].
    apply bounded_structured_do in Hbound as [Hinstruction Hfollowing].
    destruct fuel as [|fuel];[cbn [eval_region_in_context] in E;destruct (check_execution_context iw context) as [[]|reason| |reason|reason];discriminate|].
    replace (extra+S fuel) with (S (extra+fuel)) by lia.
    cbn [eval_region_in_context] in E |- *.
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E |- *;try discriminate.
    rewrite(replay_prefix_complete_more_fuel instruction replaced Hhead fuel (extra+fuel)
      iw cfg context env memory local state ltac:(lia) Estep);cbn[bind_execution].
    eapply IH;[exact Htail|eapply advance_scalar_execution_facts_sound;[exact Hfacts|exact Estep]|
      eapply bounded_instruction_absent_above;[exact Hinstruction|exact Habsent|exact Estep]|exact Hfollowing|exact E].
Qed.
