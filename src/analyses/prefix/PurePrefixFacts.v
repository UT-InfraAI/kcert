(** * Composable facts for memory-independent source prefixes.
    Registered instruction rules supply facts for each SSA result. The
    certificate returns the facts and the actual prefix environment. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix admission.AdmissionCertificate.
Import ListNotations.

Record checked_pure_prefix_facts iw facts prefix := {
  pure_prefix_next_facts:admission_facts;
  pure_prefix_facts_total:forall cfg context base env,
    check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    exists local,eval_pure_prefix iw context prefix env=Returned local /\
      admission_environment_models iw cfg (execution_access_context context) base pure_prefix_next_facts local;
}.
Definition empty_pure_prefix_facts iw facts : checked_pure_prefix_facts iw facts [].
Proof.
  refine {|pure_prefix_next_facts:=facts|};intros cfg context base env Hcontext Henv.
  exists env;split;[reflexivity|exact Henv].
Defined.
Definition compose_pure_prefix_facts iw facts instruction prefix
  (Hpure:pure_prefix_instruction instruction=true) (first:instruction_admission iw facts instruction)
  (rest:checked_pure_prefix_facts iw (instruction_admission_next _ _ _ first) prefix)
  : checked_pure_prefix_facts iw facts (instruction::prefix).
Proof.
  refine {|pure_prefix_next_facts:=pure_prefix_next_facts _ _ _ rest|};intros cfg context base env Hcontext Henv.
  destruct (instruction_admission_total _ _ _ first cfg context base env base
    (N.to_nat (instruction_admission_budget _ _ _ first)) Hcontext Henv
    (memory_initialized_extension_refl _) (Nat.le_refl _)) as [middle [memory [E [Hmiddle Hmemory]]]].
  rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
  destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution] in E;try discriminate.
  inversion E;subst middle memory.
  destruct (pure_prefix_facts_total _ _ _ rest cfg context base local Hcontext Hmiddle)
    as [final [Efinal Hfinal]].
  exists final;split;[cbn [eval_pure_prefix];rewrite Elocal;exact Efinal|exact Hfinal].
Defined.
Fixpoint certify_pure_prefix_facts (rules:list admission_rule) iw facts prefix {struct prefix} : option (checked_pure_prefix_facts iw facts prefix).
Proof.
  destruct prefix as [|instruction following];[exact (Some (empty_pure_prefix_facts iw facts))|].
  destruct (pure_prefix_instruction instruction) eqn:Hpure;[|exact None].
  destruct (certify_registered_instruction rules iw facts instruction) as [first|];[|exact None].
  destruct (certify_pure_prefix_facts rules iw (instruction_admission_next _ _ _ first) following) as [rest|];[|exact None].
  exact (Some (compose_pure_prefix_facts iw facts instruction following Hpure first rest)).
Defined.
Theorem pure_prefix_checked_facts_after_execution : forall iw facts prefix (checked:checked_pure_prefix_facts iw facts prefix)
    cfg context base env local,
  check_execution_context iw context=Returned tt ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  eval_pure_prefix iw context prefix env=Returned local ->
  admission_environment_models iw cfg (execution_access_context context) base (pure_prefix_next_facts _ _ _ checked) local.
Proof.
  intros iw facts prefix checked cfg context base env local Hcontext Henv E.
  destruct (pure_prefix_facts_total _ _ _ checked cfg context base env Hcontext Henv) as [final [Efinal Hfinal]].
  rewrite E in Efinal;inversion Efinal;subst final;exact Hfinal.
Qed.
