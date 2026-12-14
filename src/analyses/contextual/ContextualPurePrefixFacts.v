(** * Composable pure-prefix facts within a checked physical launch scope. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix contextual.ContextualAdmission.
Import ListNotations.
Record checked_contextual_pure_prefix_facts iw scope facts prefix := {
  contextual_pure_next_facts:admission_facts;
  contextual_pure_prefix_total:forall cfg context base env,
    scope context -> check_execution_context iw context=Returned tt ->
    admission_environment_models iw cfg (execution_access_context context) base facts env ->
    exists local,eval_pure_prefix iw context prefix env=Returned local /\
      admission_environment_models iw cfg (execution_access_context context) base contextual_pure_next_facts local;
}.
Definition empty_contextual_pure_prefix iw scope facts : checked_contextual_pure_prefix_facts iw scope facts [].
Proof.
  refine {|contextual_pure_next_facts:=facts|};intros cfg context base env Hscope Hcontext Henv.
  exists env;split;[reflexivity|exact Henv].
Defined.
Definition compose_contextual_pure_prefix iw scope facts instruction prefix
  (Hpure:pure_prefix_instruction instruction=true) (first:contextual_instruction_admission iw scope facts instruction)
  (rest:checked_contextual_pure_prefix_facts iw scope (contextual_instruction_next _ _ _ _ first) prefix)
  : checked_contextual_pure_prefix_facts iw scope facts (instruction::prefix).
Proof.
  refine {|contextual_pure_next_facts:=contextual_pure_next_facts _ _ _ _ rest|}.
  intros cfg context base env Hscope Hcontext Henv.
  destruct (contextual_instruction_total _ _ _ _ first cfg context base env base
    (N.to_nat (contextual_instruction_budget _ _ _ _ first)) Hscope Hcontext Henv
    (memory_initialized_extension_refl _) (Nat.le_refl _)) as [middle [memory [E [Hmiddle Hmemory]]]].
  rewrite (pure_instruction_memory_independent _ _ _ _ _ _ _ _ Hpure) in E.
  destruct (eval_pure_instruction iw context instruction env) as [local|r| |r|r] eqn:Elocal;
    cbn [bind_execution] in E;try discriminate.
  inversion E;subst middle memory.
  destruct (contextual_pure_prefix_total _ _ _ _ rest cfg context base local Hscope Hcontext Hmiddle)
    as [final [Efinal Hfinal]].
  exists final;split;[cbn [eval_pure_prefix];rewrite Elocal;exact Efinal|exact Hfinal].
Defined.
Fixpoint certify_contextual_pure_prefix iw scope
  (checker:forall facts instruction,option (contextual_instruction_admission iw scope facts instruction))
  facts prefix {struct prefix} : option (checked_contextual_pure_prefix_facts iw scope facts prefix).
Proof.
  destruct prefix as [|instruction following];[exact (Some (empty_contextual_pure_prefix iw scope facts))|].
  destruct (pure_prefix_instruction instruction) eqn:Hpure;[|exact None].
  destruct (checker facts instruction) as [first|];[|exact None].
  destruct (certify_contextual_pure_prefix iw scope checker (contextual_instruction_next _ _ _ _ first) following)
    as [rest|];[|exact None].
  exact (Some (compose_contextual_pure_prefix iw scope facts instruction following Hpure first rest)).
Defined.
Definition certify_launch_pure_prefix iw shape facts prefix :=
  certify_contextual_pure_prefix iw (launch_context_scope shape) (certify_contextual_launch_instruction iw shape) facts prefix.
