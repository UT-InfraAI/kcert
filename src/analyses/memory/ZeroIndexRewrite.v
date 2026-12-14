(** * Compose checked index substitution through scalar prefixes and loops.
    Facts come from the original prefix at each site. Loop-local facts stay
    inside that loop, and inherited live bindings survive loop entry. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.ZeroIndexFacts execution.RegionComparison rewrite.SequenceScheduling memory.StoreSchedulingCheck.
Import ListNotations.
Fixpoint zero_index_path_check facts path first second {struct first} := match path,first,second with
  | [0%nat],RegionDo instruction following,RegionDo replaced next=>
      zero_index_memory_check facts instruction replaced && region_equivalence_check following next
  | 0%nat::position::rest,RegionDo (ForInstruction lower upper step induction arguments initial results types body) following,
      RegionDo (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) next=>
      scheduling_for_header_check (ForInstruction lower upper step induction arguments initial results types body)
        (ForInstruction next_lower next_upper next_step next_induction next_arguments next_initial next_results next_types next_body) &&
      zero_index_path_check facts (position::rest) body next_body && region_equivalence_check following next
  | S position::rest,RegionDo instruction following,RegionDo replaced next=>
      primitive_equivalence_check instruction replaced &&
      zero_index_path_check (advance_zero_index_facts facts instruction) (position::rest) following next
  | _,_,_=>false end.
Theorem zero_index_path_check_complete : forall first facts path second,
  zero_index_path_check facts path first second=true -> forall fuel iw cfg context expected types env memory out final,
  zero_index_models iw facts env ->
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof.
  fix IH 1;intros first facts path second H fuel iw cfg context expected types env memory out final Henv E.
  destruct path as [|[|position] rest];[destruct first;discriminate| |].
  - destruct rest as [|position rest].
    + destruct first as [kind ids|instruction following];[discriminate|].
      destruct second as [kind ids|replaced next];[discriminate|].
      cbn [zero_index_path_check] in H;apply Bool.andb_true_iff in H as [Hmemory Htail].
      destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
      rewrite <-(zero_index_memory_check_sound _ _ _ _ _ _ _ _ _ _ Hmemory Henv).
      destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
        as [[local state]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
      rewrite <-(equivalent_regions_execute_identically fuel _ _ (region_equivalence_check_sound _ _ Htail));exact E.
    + destruct first as [kind ids|instruction following];[discriminate|];destruct instruction;try discriminate.
      destruct second as [kind ids|replaced next];[discriminate|];destruct replaced;try discriminate.
      cbn [zero_index_path_check] in H;repeat rewrite Bool.andb_true_iff in H.
      destruct H as [[Hheaders Hbody] Htail].
      destruct (scheduling_for_header_check_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hheaders)
        as [-> [-> [-> [-> [-> [-> [-> ->]]]]]]].
      destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
        destruct (check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Econtext;
        cbn [bind_execution] in E |- *;try discriminate.
      destruct (eval_instruction_in_context iw cfg context fuel _
        (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types1 body) env memory)
        as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
      assert (Enext:eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        (ForInstruction lower0 upper0 step0 induction0 arguments0 initial0 results0 types1 body0) env memory=Returned (local,state)).
      { eapply scheduling_for_complete with (P:=zero_index_models iw facts).
        - apply zero_index_models_frame.
        - exact Henv.
        - intros;eapply IH;[exact Hbody|eassumption|eassumption].
        - exact Estep. }
      rewrite Enext;cbn [bind_execution].
      rewrite <-(equivalent_regions_execute_identically fuel _ _ (region_equivalence_check_sound _ _ Htail));exact E.
  - destruct first as [kind ids|instruction following];[discriminate|].
    destruct second as [kind ids|replaced next];[discriminate|].
    cbn [zero_index_path_check] in H;apply Bool.andb_true_iff in H as [Hhead Htail].
    destruct (primitive_equivalence_check_sound _ _ Hhead) as [_ [_ Ehead]].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    rewrite <-Ehead.
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E |- *;try discriminate.
    eapply IH;[exact Htail|eapply advance_zero_index_facts_sound;[exact Henv|exact Estep]|exact E].
Qed.
Theorem checked_zero_index_rewrite_complete : forall first path second,
  zero_index_path_check empty_zero_index_facts path first second=true ->
  forall fuel iw cfg context expected types env memory out final,
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof. intros;eapply zero_index_path_check_complete;[exact H|apply empty_zero_index_models|exact H0]. Qed.
