(** * Local replacements refined up to pointwise memory equivalence (issue #1640).
    [admitted_instruction_rewrite] requires the replaced instruction to end in
    the same memory function. A reordering of independent stores ends in a
    [byte_memory_equiv] memory instead. This interface accepts that: the
    rewritten instruction returns the same environment and an equivalent
    memory, and the rest of the region is carried across the equivalence by
    [region_memory_equiv]. The stage guarantee ([source_stage_refines]) is
    already stated up to [byte_memory_equiv].
    A reordering is exact only when the caller separates the views it reads
    and writes. The rewrite may therefore assume [contract_environment]: the
    environment extends the stage's attached arguments, whose values satisfy
    the stage's input contract. Earlier instructions only add bindings, so the
    assumption holds at every position of the stage body. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueAdmission admission.PreciseContextualAdmission
 execution.StructuredEquality execution.IterationFootprints execution.StructuredBindingFrame rewrite.AdmittedReplacement reindex.RegionMemoryEquiv.
Import ListNotations.

Section Equivalent.
Context(iw:index_width)(scope:thread_execution_context->Prop)(parameters:list(nat*runtime_type))(schema:input_contract_schema).
Definition contract_environment cfg(env:runtime_environment):Prop:=
 exists values entries arguments,input_contract_valid iw cfg(map snd parameters)schema values entries /\
  attach_arguments parameters values=Returned arguments /\existing_bindings_preserved(argument_environment arguments)env.
Lemma contract_environment_preserved : forall cfg env local,contract_environment cfg env->existing_bindings_preserved env local->
 contract_environment cfg local.
Proof.
 intros cfg env local[values[entries[arguments[Contract[Attach Preserve]]]]]Later.
 exists values,entries,arguments;split;[exact Contract|split;[exact Attach|]].
 intros id value Bound;apply Later,Preserve,Bound.
Qed.
Record equiv_instruction_rewrite facts source candidate := {
 equiv_instruction_joint:forall cfg context base env memory first_fuel second_fuel local final other last,
  scope context->check_execution_context iw context=Returned tt->
  admission_environment_models iw cfg(execution_access_context context)base facts env->contract_environment cfg env->
  memory_initialized_extension base memory->
  eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)source env memory=Returned(local,final)->
  eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)candidate env memory=Returned(other,last)->
  local=other /\byte_memory_equiv final last
}.
Record equiv_region_rewrite expected facts types source candidate := {
 equiv_region_joint:forall cfg context base env memory first_fuel second_fuel out final other last,
  scope context->check_execution_context iw context=Returned tt->
  admission_environment_models iw cfg(execution_access_context context)base facts env->contract_environment cfg env->
  memory_initialized_extension base memory->
  eval_region_in_context first_fuel iw cfg context expected types source env memory=Returned(out,final)->
  eval_region_in_context second_fuel iw cfg context expected types candidate env memory=Returned(other,last)->
  out=other /\byte_memory_equiv final last
}.

Definition equiv_of_admitted_rewrite facts source candidate(exact:admitted_instruction_rewrite iw scope facts source candidate):
 equiv_instruction_rewrite facts source candidate.
Proof.
 constructor;intros cfg context base env memory first_fuel second_fuel local final other last Scope Context Models _ Init First Second.
 destruct(rewrite_instruction_joint _ _ _ _ _ exact cfg context base env memory first_fuel second_fuel local final other last
  Scope Context Models Init First Second)as[-> ->];
 auto using byte_memory_equiv_refl.
Defined.

(** The rewritten instruction, followed by an unchanged region. *)
Definition equiv_rewrite_then_same expected facts types source candidate following
 (head:equiv_instruction_rewrite facts source candidate):
 equiv_region_rewrite expected facts types(RegionDo source following)(RegionDo candidate following).
Proof.
 constructor.
 intros cfg context base env memory[|first_fuel][|second_fuel]out final other last Scope Context Models Caller Init First Second;
 cbn[eval_region_in_context]in First,Second;rewrite Context in First,Second;cbn[bind_execution]in First,Second;try discriminate.
 destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)source env memory)
  as[[local state]|r| |r|r]eqn:Head;cbn[bind_execution]in First;try discriminate.
 destruct(eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)candidate env memory)
  as[[after written]|r| |r|r]eqn:Candidate;cbn[bind_execution]in Second;try discriminate.
 destruct(equiv_instruction_joint _ _ _ head cfg context base env memory first_fuel second_fuel local state after written
  Scope Context Models Caller Init Head Candidate)as[<- Same].
 destruct(region_memory_equiv iw cfg context first_fuel expected types following local state written out final Same First)as[moved[Moved Equiv]].
 destruct(completed_region_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ Moved Second)as[<- <-].
 auto.
Defined.

(** An unchanged admitted instruction, followed by a rewritten region. *)
Definition equiv_same_then_rewrite expected facts types instruction following next
 (checked:contextual_instruction_admission iw scope facts instruction)
 (tail:equiv_region_rewrite expected(contextual_instruction_next _ _ _ _ checked)types following next):
 equiv_region_rewrite expected facts types(RegionDo instruction following)(RegionDo instruction next).
Proof.
 constructor.
 intros cfg context base env memory[|first_fuel][|second_fuel]out final other last Scope Context Models Caller Init First Second;
 cbn[eval_region_in_context]in First,Second;rewrite Context in First,Second;cbn[bind_execution]in First,Second;try discriminate.
 destruct(eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction env memory)
  as[[local state]|r| |r|r]eqn:Head;cbn[bind_execution]in First;try discriminate.
 destruct(eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)instruction env memory)
  as[[after written]|r| |r|r]eqn:Candidate;cbn[bind_execution]in Second;try discriminate.
 destruct(completed_instruction_unique _ _ _ _ _ _ _ _ _ _ _ _ Head Candidate)as[<- <-].
 destruct(completed_instruction_models _ _ _ _ checked _ _ _ _ _ _ _ _ Scope Context Models Init Head)as[NextModels NextInit].
 eapply(equiv_region_joint _ _ _ _ _ tail);try eassumption.
 eapply contract_environment_preserved;[exact Caller|eapply structured_instruction_preserves_existing;exact Head].
Defined.

(** Paths along a top-level instruction sequence. The selected instruction is
    replaced; every instruction before it must be unchanged and admitted. *)
Context(checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction)).
Context(local:forall facts source candidate,option(equiv_instruction_rewrite facts source candidate)).
Fixpoint certify_equiv_replacement_path expected facts types(path:list nat)source candidate{struct source}:
 option(equiv_region_rewrite expected facts types source candidate).
Proof.
 destruct source as[kind ids|instruction following];[exact None|].
 destruct candidate as[kind ids|replaced next];[exact None|].
 destruct path as[|position rest];[exact None|].
 destruct position as[|position].
 - destruct rest as[|_ _];[|exact None].
   destruct(local facts instruction replaced)as[head|];[|exact None].
   destruct(structured_region_eq_dec following next)as[<-|Different];[|exact None].
   exact(Some(equiv_rewrite_then_same expected facts types instruction replaced following head)).
 - destruct(structured_instruction_eq_dec instruction replaced)as[<-|Different];[|exact None].
   destruct(certify_precise_contextual_instruction iw scope checker facts instruction)as[checked|];[|exact None].
   destruct(certify_equiv_replacement_path expected(contextual_instruction_next _ _ _ _ checked)types(position::rest)following next)
    as[tail|];[|exact None].
   exact(Some(equiv_same_then_rewrite expected facts types instruction following next checked tail)).
Defined.
End Equivalent.
