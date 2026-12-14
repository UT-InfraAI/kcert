(** * Complete execution for checked adjacent load scheduling.
    Pointwise SSA agreement transports the remaining program after a swap.
    Typed loop bodies compose through their exact returned values and memory. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.EnvironmentAgreement readonly.ReadonlyScheduling rewrite.SequenceScheduling execution.StructuredControlFrame.
Import ListNotations.
Lemma readonly_independence_primitives : forall first second,readonly_independence_check first second=true ->
  primitive_instruction first=true /\ primitive_instruction second=true.
Proof. intros first second H;destruct first;destruct second;cbn [readonly_independence_check readonly_signature] in H;try discriminate;split;reflexivity. Qed.
Inductive regions_load_scheduled : structured_region->structured_region->Prop :=
  | LoadScheduledEquivalent : forall first second,regions_equivalent first second -> regions_load_scheduled first second
  | LoadScheduledIdentity : forall region,regions_load_scheduled region region
  | LoadScheduledTrans : forall first middle last,regions_load_scheduled first middle -> regions_load_scheduled middle last -> regions_load_scheduled first last
  | LoadScheduledPrimitive : forall first second following next,
      (forall iw cfg context fuel run env memory,eval_instruction_in_context iw cfg context fuel run first env memory=
        eval_instruction_in_context iw cfg context fuel run second env memory) ->
      regions_load_scheduled following next -> regions_load_scheduled (RegionDo first following) (RegionDo second next)
  | LoadScheduledSwap : forall first second following next,
      readonly_independence_check first second=true -> regions_load_scheduled following next ->
      regions_load_scheduled (RegionDo first (RegionDo second following)) (RegionDo second (RegionDo first next))
  | LoadScheduledFor : forall lower upper step induction arguments initial results looptypes first_body second_body following next,
      regions_load_scheduled first_body second_body -> regions_load_scheduled following next ->
      regions_load_scheduled (RegionDo (ForInstruction lower upper step induction arguments initial results looptypes first_body) following)
        (RegionDo (ForInstruction lower upper step induction arguments initial results looptypes second_body) next).
Theorem load_scheduled_regions_complete : forall first second,regions_load_scheduled first second ->
  forall fuel iw cfg context expected types env memory out final,
    eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
    eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof.
  intros first second H;induction H;intros fuel iw cfg context expected types env memory out final E.
  - pose proof (equivalent_regions_scheduled (fun _=>True) _ _ H) as Hschedule;
    eapply scheduled_regions_complete;[intros a b Hp Ha;exact I|exact Hschedule|exact I|exact E].
  - exact E.
  - eapply IHregions_load_scheduled2;eapply IHregions_load_scheduled1;exact E.
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E|-*;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    rewrite <-H;destruct (eval_instruction_in_context iw cfg context fuel _ first env memory)
      as [[local state]|reason| |reason|reason] eqn:Ehead;cbn [bind_execution] in E|-*;try discriminate.
    eapply IHregions_load_scheduled;exact E.
  - destruct (readonly_independence_primitives _ _ H) as [Hfirst Hsecond].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E|-*;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ first env memory)
      as [[middle state]|reason| |reason|reason] eqn:Efirst;cbn [bind_execution] in E;try discriminate.
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E;rewrite Econtext in E;cbn [bind_execution] in E;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _ second middle state)
      as [[local next_memory]|reason| |reason|reason] eqn:Esecond;cbn [bind_execution] in E;try discriminate.
    assert (Efirst':eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) first env memory=Returned (middle,state)).
    { rewrite <-(scheduling_primitive_budget_independent first iw cfg context (S fuel) fuel
        (eval_region_in_context (S fuel) iw cfg context) (eval_region_in_context fuel iw cfg context) env memory Hfirst);exact Efirst. }
    destruct (readonly_instructions_commute _ _ _ _ _ _ _ _ _ _ _ _ _ H Efirst' Esecond)
      as [Enext [other [after [Eother [Eafter Hagree]]]]];subst next_memory.
    rewrite (scheduling_primitive_budget_independent second iw cfg context (S fuel) fuel
      (eval_region_in_context (S fuel) iw cfg context) (eval_region_in_context fuel iw cfg context) env memory Hsecond),Eother;cbn [bind_execution].
    cbn [eval_region_in_context];rewrite Econtext;cbn [bind_execution];rewrite Eafter;cbn [bind_execution].
    eapply agreeing_region_complete;[exact Hagree|eapply IHregions_load_scheduled;exact E].
  - destruct fuel as [|fuel];cbn [eval_region_in_context] in E|-*;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_instruction_in_context iw cfg context fuel _
      (ForInstruction lower upper step induction arguments initial results looptypes first_body) env memory)
      as [[local state]|reason| |reason|reason] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    assert (Enext:eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      (ForInstruction lower upper step induction arguments initial results looptypes second_body) env memory=Returned (local,state)).
    { eapply scheduling_for_complete with (P:=fun _=>True);[intros a b Hp Ha;exact I|exact I| |exact Ehead].
      intros;eapply IHregions_load_scheduled1;eassumption. }
    rewrite Enext;cbn [bind_execution];eapply IHregions_load_scheduled2;exact E.
Qed.
