(** * Exact memory-index substitution after checked scalar replay.
    Each alias contains two live scalar values. The rule retains rank, view,
    loaded result, stored value, scalar transport order, and full memory. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR RegionEquivalence.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.ScalarReplayFacts execution.RegionComparison execution.StructuredBindingFrame execution.BoundedStructured execution.BoundedExecution rewrite.ScalarRematerialization prefix.PurePrefix.
Import ListNotations.
Definition replay_memory_instruction_check aliases first second := match first,second with
  | LoadInstruction result view indices,LoadInstruction next_result next_view next_indices=>
      Nat.eqb result next_result && Nat.eqb view next_view && live_scalar_operands_check aliases indices next_indices
  | StoreInstruction view value indices,StoreInstruction next_view next_value next_indices=>
      Nat.eqb view next_view && Nat.eqb value next_value && live_scalar_operands_check aliases indices next_indices
  | _,_=>false end.
Theorem replay_memory_instruction_check_sound : forall aliases first second iw cfg context fuel run env memory,
  replay_memory_instruction_check aliases first second=true -> live_scalar_aliases aliases env ->
  eval_instruction_in_context iw cfg context fuel run first env memory=
    eval_instruction_in_context iw cfg context fuel run second env memory.
Proof.
  intros aliases first second iw cfg context fuel run env memory H Henv;destruct first;destruct second;
    cbn [replay_memory_instruction_check] in H;try discriminate.
  all:apply Bool.andb_true_iff in H as [Hpair Hindices];apply Bool.andb_true_iff in Hpair as [Ha Hb];
    apply Nat.eqb_eq in Ha;apply Nat.eqb_eq in Hb;subst;unfold eval_instruction_in_context;
    rewrite (live_scalar_operands_check_sound _ _ _ _ Hindices Henv);reflexivity.
Qed.
Fixpoint replay_memory_region_check count aliases first second := match count with
  | O=>region_equivalence_check first second
  | S remaining=>match first,second with
    | RegionDo instruction following,RegionDo replaced next=>
        replay_memory_instruction_check aliases instruction replaced && replay_memory_region_check remaining aliases following next
    | _,_=>false end end.
Theorem replay_memory_region_check_complete : forall count aliases first second,
  replay_memory_region_check count aliases first second=true ->
  forall fuel iw cfg context expected types env memory out final,live_scalar_aliases aliases env ->
  eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
  eval_region_in_context fuel iw cfg context expected types second env memory=Returned (out,final).
Proof.
  induction count as [|count IH];intros aliases first second H fuel iw cfg context expected types env memory out final Henv E.
  - rewrite <-(equivalent_regions_execute_identically fuel _ _ (region_equivalence_check_sound _ _ H));exact E.
  - destruct first as [kind ids|instruction following];[discriminate|];destruct second as [kind ids|replaced next];[discriminate|].
    cbn [replay_memory_region_check] in H;apply Bool.andb_true_iff in H as [Hhead Htail].
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E |- *;
      destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E |- *;try discriminate.
    rewrite <-(replay_memory_instruction_check_sound _ _ _ _ _ _ _ _ _ _ Hhead Henv).
    destruct (eval_instruction_in_context iw cfg context fuel _ instruction env memory)
      as [[local state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E |- *;try discriminate.
    eapply IH;[exact Htail|eapply live_scalar_aliases_frame;[eapply structured_instruction_preserves_existing;exact Estep|exact Henv]|exact E].
Qed.
Theorem scalar_replay_memory_complete : forall prefix bound facts aliases final_aliases count first second iw cfg context env,
  scalar_replay_prefix_check bound facts aliases prefix=Some final_aliases ->
  NoDup (replay_result_ids prefix) -> (forall id,In id (replay_result_ids prefix) -> env id=None) ->
  check_execution_context iw context=Returned tt -> scalar_execution_models iw facts env -> live_scalar_aliases aliases env ->
  bounded_structured_region bound first -> replay_memory_region_check count final_aliases first second=true ->
  forall fuel expected types memory out final,
    eval_region_in_context fuel iw cfg context expected types first env memory=Returned (out,final) ->
    eval_region_in_context (List.length prefix+fuel) iw cfg context expected types
      (fold_right RegionDo second prefix) env memory=Returned (out,final).
Proof.
  intros prefix bound facts aliases final_aliases count first second iw cfg context env Hcheck Hunique Hunbound Hcontext Hfacts Halias Hbound Hmemory
    fuel expected types memory out final E.
  destruct (scalar_replay_prefix_complete _ _ _ _ _ _ _ _ Hcheck Hunique Hunbound Hcontext Hfacts Halias)
    as [after [Eprefix [Hafter [Haliases Hagree]]]].
  eapply pure_prefix_region_complete;[exact Hcontext|eapply scalar_replay_prefix_pure;exact Hcheck|exact Eprefix|].
  eapply replay_memory_region_check_complete;[exact Hmemory|exact Haliases|].
  eapply bounded_region_complete;[exact Hbound|exact Hagree|exact E].
Qed.
