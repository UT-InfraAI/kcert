(** * Semantic admission certificates and proved instruction extensions.
    Certificates state total execution for all environments that satisfy the
    input facts. A checker implementation is not part of this interface. *)
From Stdlib Require Import Lists.List Strings.String NArith.NArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import admission.IndexSequenceAdmission.
From Kcert.Analyses Require Export admission.InstructionAdmissionRules.
Import ListNotations.

Record region_admission iw expected facts region := {
  region_admission_budget:N;
  region_admission_total:forall cfg context base env memory fuel,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat region_admission_budget<=fuel)%nat ->
    exists final,eval_region_in_context fuel iw cfg context expected [] region env memory=Returned ([],final) /\
      memory_initialized_extension base final;
}.
Record instruction_admission iw facts instruction := {
  instruction_admission_budget:N;
  instruction_admission_next:admission_facts;
  instruction_admission_total:forall cfg context base env memory fuel,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    memory_initialized_extension base memory -> (N.to_nat instruction_admission_budget<=fuel)%nat ->
    exists local final,eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env memory=Returned (local,final) /\
      admission_environment_models iw cfg (execution_access_context context) base instruction_admission_next local /\
      memory_initialized_extension base final;
}.

Definition bounded_index_rule_check iw facts instruction :=
  match generated_bounded_index_rule iw facts (canonical_index_instruction instruction) with
  | Some (result,fact)=>admission_bind facts result fact | None=>None end.
Theorem bounded_index_rule_sound : forall iw cfg context fuel run facts instruction next base env memory,
  check_execution_context iw context=Returned tt -> bounded_index_rule_check iw facts instruction=Some next ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  memory_initialized_extension base memory ->
  exists local final,eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) /\
    admission_environment_models iw cfg (execution_access_context context) base next local /\
    memory_initialized_extension base final.
Proof.
  intros iw cfg context fuel run facts instruction next base env memory Hcontext Hcheck Henv Hmemory.
  unfold bounded_index_rule_check in Hcheck.
  destruct (generated_bounded_index_rule iw facts (canonical_index_instruction instruction)) as [[result fact]|] eqn:E;[|discriminate].
  destruct (generated_bounded_index_rule_total iw cfg context fuel run base facts env memory (canonical_index_instruction instruction) result fact next
    Hcontext E Henv Hcheck) as [local [Estep Hlocal]].
  rewrite canonical_index_instruction_execution in Estep.
  exists local,memory;auto.
Qed.
Definition bounded_index_admission_rule : admission_rule :=
  {|admission_rule_name:="index.bounded";admission_rule_version:=1;
    admission_rule_capability:="Bounded index arithmetic with checked signed range";
    admission_rule_check:=bounded_index_rule_check;admission_rule_sound:=bounded_index_rule_sound|}.
Definition default_admission_rules := bounded_index_admission_rule::common_instruction_rules.

Definition certify_admission_rule (rule:admission_rule) iw facts instruction : option (instruction_admission iw facts instruction).
Proof.
  destruct (admission_rule_check rule iw facts instruction) as [next|] eqn:E;[|exact None].
  refine (Some {|instruction_admission_budget:=0%N;instruction_admission_next:=next|}).
  intros;eapply admission_rule_sound;eassumption.
Defined.
Fixpoint certify_registered_instruction rules iw facts instruction : option (instruction_admission iw facts instruction) :=
  match rules with
  | []=>None
  | rule::rest=>match certify_admission_rule rule iw facts instruction with
    | Some checked=>Some checked | None=>certify_registered_instruction rest iw facts instruction end
  end.

Definition admit_empty_region iw expected facts kind (E:exit_eqb kind expected=true) :
  region_admission iw expected facts (RegionEnd kind []).
Proof.
  refine {|region_admission_budget:=1%N|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  destruct fuel;[cbn in Hfuel;lia|].
  exists memory;split;[|exact Hmemory].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite E;reflexivity.
Defined.
Definition admit_sequence iw expected facts instruction following
  (first:instruction_admission iw facts instruction)
  (rest:region_admission iw expected (instruction_admission_next _ _ _ first) following) :
  region_admission iw expected facts (RegionDo instruction following).
Proof.
  refine {|region_admission_budget:=N.succ (N.max (instruction_admission_budget _ _ _ first)
    (region_admission_budget _ _ _ _ rest))|}.
  intros cfg context base env memory fuel Hcontext Henv Hmemory Hfuel.
  rewrite N2Nat.inj_succ,N2Nat.inj_max in Hfuel;destruct fuel;[lia|].
  destruct (instruction_admission_total _ _ _ first cfg context base env memory fuel Hcontext Henv Hmemory
    ltac:(pose proof (Nat.le_max_l (N.to_nat (instruction_admission_budget _ _ _ first))
      (N.to_nat (region_admission_budget _ _ _ _ rest)));lia)) as [local [state [Estep [Hlocal Hstate]]]].
  destruct (region_admission_total _ _ _ _ rest cfg context base local state fuel Hcontext Hlocal Hstate
    ltac:(pose proof (Nat.le_max_r (N.to_nat (instruction_admission_budget _ _ _ first))
      (N.to_nat (region_admission_budget _ _ _ _ rest)));lia)) as [final [Efinal Hfinal]].
  exists final;split;[|exact Hfinal].
  cbn [eval_region_in_context];rewrite Hcontext;cbn [bind_execution];rewrite Estep;cbn [bind_execution];exact Efinal.
Defined.
