(** * Bounded index arithmetic inside primitive regions.
    These rules derive exact nonpoison index intervals. They reuse the scalar
    interpreter and retain the initialization invariant for every context. *)
From Stdlib Require Import Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding
  StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission admission.IndexDivisionAdmission.
From Kcert.Analyses Require Import admission.InstructionAdmissionRules admission.FloatToIntegerAdmission.
Import ListNotations.

Definition generated_index_division_rule := IndexDivisionAdmission.generated_index_division_rule.
Theorem generated_index_division_rule_total : forall iw cfg context fuel run base facts env memory instruction result fact next,
  check_execution_context iw context=Returned tt ->
  generated_index_division_rule iw facts instruction=Some (result,fact) ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  admission_bind facts result fact=Some next ->
  exists local,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
    admission_environment_models iw cfg (execution_access_context context) base next local.
Proof. exact IndexDivisionAdmission.generated_index_division_rule_total. Qed.

Definition generated_bounded_index_rule iw facts instruction : option (nat*admission_fact) :=
  match instruction with
  | ScalarInstruction result
      {|scalar_instruction:=Binary Add;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}
      [first;second]=>
      match derive_index_arithmetic_fact iw facts IndexSum first second with
      | Some fact=>Some (result,fact) | None=>None end
  | ScalarInstruction result
      {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}
      [first;second]=>
      match derive_index_arithmetic_fact iw facts IndexProduct first second with
      | Some fact=>Some (result,fact) | None=>None end
  | _=>generated_index_division_rule iw facts instruction
  end.

Theorem generated_bounded_index_rule_total : forall iw cfg context fuel run base facts env memory instruction result fact next,
  check_execution_context iw context=Returned tt ->
  generated_bounded_index_rule iw facts instruction=Some (result,fact) ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  admission_bind facts result fact=Some next ->
  exists local,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
    admission_environment_models iw cfg (execution_access_context context) base next local.
Proof.
  intros iw cfg context fuel run base facts env memory instruction result fact next Hcontext Hrule Henv Hbind.
  assert (Hquotient:generated_index_division_rule iw facts instruction=Some (result,fact) ->
    exists local,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,memory) /\
      admission_environment_models iw cfg (execution_access_context context) base next local).
  { intro E;eapply generated_index_division_rule_total;eassumption. }
  destruct instruction as [id [opcode inputs output properties] operands| | | | | | | | | | |];
    cbn [generated_bounded_index_rule] in Hrule;try (apply Hquotient;exact Hrule).
  destruct opcode as [literal|code| | | |];try (apply Hquotient;exact Hrule).
  destruct code;try (apply Hquotient;exact Hrule).
  all:destruct inputs as [|[width|] [|[other_width|] [|extra tail]]];try (apply Hquotient;exact Hrule);
    destruct output as [width|];try (apply Hquotient;exact Hrule);
    destruct properties;try (apply Hquotient;exact Hrule);
    destruct operands as [|first [|second [|extra tail]]];try (apply Hquotient;exact Hrule).
  all:destruct (derive_index_arithmetic_fact _ _ _ _ _) as [derived|] eqn:Ederived;[|discriminate].
  all:inversion Hrule;subst result fact.
  all:destruct (derived_index_arithmetic_total _ _ _ _ _ _ _ _ _ _ Ederived Henv)
    as [args [Eargs [value [Evalue Hvalue]]]].
  all:destruct (admission_bind_sound _ _ _ _ _ _ _ _ _ _ Hbind Henv Hvalue)
    as [local [Elocal Hlocal]].
  all:exists local;split;[|exact Hlocal].
  all:unfold eval_instruction_in_context;rewrite Hcontext;cbn [bind_execution];rewrite Eargs;
    cbn [bind_execution];unfold index_arithmetic_operation,index_arithmetic_opcode in Evalue;
    rewrite Evalue;cbn [bind_execution];rewrite Elocal;reflexivity.
Qed.

Definition check_index_admission_instruction iw facts instruction :=
  match generated_bounded_index_rule iw facts (canonical_index_instruction instruction) with
  | Some (result,fact)=>admission_bind facts result fact
  | None=>check_instruction_rules common_instruction_rules iw facts instruction end.
Fixpoint check_index_admission_sequence iw expected facts region : option admission_facts :=
  match region with
  | RegionEnd kind []=>if exit_eqb kind expected then Some facts else None
  | RegionDo instruction following=>match check_index_admission_instruction iw facts instruction with
    | Some next=>check_index_admission_sequence iw expected next following | None=>None end
  | _=>None end.

Theorem index_admission_instruction_total : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt ->
  check_index_admission_instruction iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  unfold check_index_admission_instruction in Hcheck.
  destruct (generated_bounded_index_rule iw facts (canonical_index_instruction instruction)) as [[result fact]|] eqn:Egenerated.
  - destruct (generated_bounded_index_rule_total iw cfg context fuel run base facts env memory (canonical_index_instruction instruction) result fact next
      Hcontext Egenerated Henv Hcheck) as [local [Estep Hlocal]].
    rewrite canonical_index_instruction_execution in Estep;exists local,memory;auto.
  - eapply checked_instruction_rules_total;eassumption.
Qed.

Theorem index_admission_sequence_total : forall region iw cfg context expected facts next base env memory fuel,
  check_index_admission_sequence iw expected facts region=Some next ->
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory -> (admission_sequence_size region<=fuel)%nat ->
  exists final,eval_region_in_context fuel iw cfg context expected [] region env memory=Returned ([],final) /\
    memory_initialized_extension base final.
Proof.
  induction region as [kind ids|instruction following IH];intros iw cfg context expected facts next base env memory fuel
    E Hcontext Henv Hmemory Hfuel;destruct fuel as [|fuel];cbn [admission_sequence_size] in Hfuel;[lia| |lia|].
  - destruct ids;cbn [check_index_admission_sequence] in E;[|discriminate].
    destruct (exit_eqb kind expected) eqn:Eexit;[|discriminate].
    exists memory;split;[|exact Hmemory].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Eexit;reflexivity.
  - cbn [check_index_admission_sequence] in E.
    destruct (check_index_admission_instruction iw facts instruction) as [middle|] eqn:Einstruction;[|discriminate].
    destruct (index_admission_instruction_total iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      facts instruction middle base env memory Hcontext Einstruction Henv Hmemory)
      as [local [state [Estep [Hlocal Hstate]]]].
    destruct (IH iw cfg context expected middle next base local state fuel E Hcontext Hlocal Hstate ltac:(lia))
      as [final [Efinal Hfinal]].
    exists final;split;[|exact Hfinal].
    cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Qed.

Definition check_index_admission_instruction_with_floats iw facts ffacts instruction :=
  match check_index_admission_instruction iw facts instruction with
  | Some next => Some next
  | None => check_float_to_integer_instruction iw facts ffacts instruction
  end.

Fixpoint check_index_admission_sequence_with_floats iw expected facts ffacts region : option admission_facts :=
  match region with
  | RegionEnd kind [] => if exit_eqb kind expected then Some facts else None
  | RegionDo instruction following =>
      match check_index_admission_instruction_with_floats iw facts ffacts instruction with
      | Some next => check_index_admission_sequence_with_floats iw expected next (update_float_facts ffacts instruction) following
      | None => None
      end
  | _ => None
  end.

Theorem index_admission_sequence_with_floats_total : forall region iw cfg context expected facts ffacts next base env memory fuel,
  check_index_admission_sequence_with_floats iw expected facts ffacts region = Some next ->
  check_execution_context iw context = Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  float_env_models env ffacts ->
  memory_initialized_extension base memory -> (admission_sequence_size region <= fuel)%nat ->
  exists final, eval_region_in_context fuel iw cfg context expected [] region env memory = Returned ([], final) /\
    memory_initialized_extension base final.
Proof.
  induction region as [kind ids|instruction following IH];
    intros iw cfg context expected facts ffacts next base env memory fuel
      E Hcontext Henv Hff Hmemory Hfuel;
    destruct fuel as [|fuel]; cbn [admission_sequence_size] in Hfuel; [lia | | lia |].
  - destruct ids; cbn [check_index_admission_sequence_with_floats] in E; [|discriminate].
    destruct (exit_eqb kind expected) eqn:Eexit; [|discriminate].
    exists memory; split; [|exact Hmemory].
    cbn [eval_region_in_context]; rewrite Hcontext; cbn [bind_execution]; rewrite Eexit; reflexivity.
  - cbn [check_index_admission_sequence_with_floats] in E.
    destruct (check_index_admission_instruction_with_floats iw facts ffacts instruction) as [middle|] eqn:Einst; [|discriminate].
    assert (Hstep : exists local state,
      eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
        instruction env memory = Returned (local, state) /\
      admission_environment_models iw cfg (execution_access_context context) base middle local /\
      float_env_models local (update_float_facts ffacts instruction) /\
      memory_initialized_extension base state).
    { unfold check_index_admission_instruction_with_floats in Einst.
      destruct (check_index_admission_instruction iw facts instruction) as [m0|] eqn:E0.
      - inversion Einst; subst m0.
        destruct (index_admission_instruction_total iw cfg context fuel (eval_region_in_context fuel iw cfg context)
          facts instruction middle base env memory Hcontext E0 Henv Hmemory)
          as [local [state [Es [Hl Hs]]]].
        exists local, state; repeat split; try assumption.
        eapply float_env_models_step; [eapply admission_env_no_poison; exact Henv | exact Es | exact Hff].
      - eapply float_to_integer_instruction_total; eassumption. }
    destruct Hstep as [local [state [Estep [Hlocal [Hff' Hstate]]]]].
    destruct (IH iw cfg context expected middle (update_float_facts ffacts instruction) next base local state fuel
      E Hcontext Hlocal Hff' Hstate ltac:(lia)) as [final [Efinal Hfinal]].
    exists final; split; [|exact Hfinal].
    cbn [eval_region_in_context]; rewrite Hcontext; cbn [bind_execution]; rewrite Estep; cbn [bind_execution]; exact Efinal.
Qed.
