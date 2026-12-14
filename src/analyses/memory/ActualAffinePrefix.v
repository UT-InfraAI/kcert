(** * Source execution supplies the affine provenance tables.
    These bridges consume the actual prefix executors already used by source
    evaluation and scheduling. They do not posit index formulas. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import memory.IndexProvenance prefix.PrefixExecution prefix.PurePrefix
 readonly.ReadonlySetup execution.IterationFootprints.
Import ListNotations.
Theorem actual_instruction_prefix_affine : forall prefix fuel iw cfg context first memory remaining last final,
 forallb affine_primitiveb prefix=true->
 eval_instruction_prefix fuel iw cfg context prefix first memory=Returned(remaining,(last,final))->
 affine_prefix_execution iw cfg context prefix first last.
Proof.
 induction prefix as[|instruction rest IH];intros fuel iw cfg context first memory remaining last final Checked Run.
 - cbn[eval_instruction_prefix]in Run;injection Run as _ <- _;constructor.
 - cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
   cbn[eval_instruction_prefix]in Run.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction first memory)
   as[[local state]|reason| |reason|reason]eqn:Instruction;cbn[bind_execution]in Run;try discriminate.
   econstructor;[exact Head|exact Instruction|eapply IH;[exact Tail|exact Run]].
Qed.
Theorem actual_readonly_setup_affine : forall prefix iw cfg context first memory last final,
 forallb affine_primitiveb prefix=true->
 eval_readonly_setup iw cfg context prefix first memory=Returned(last,final)->
 affine_prefix_execution iw cfg context prefix first last.
Proof.
 induction prefix as[|instruction rest IH];intros iw cfg context first memory last final Checked Run.
 - cbn[eval_readonly_setup]in Run;injection Run as <- _;constructor.
 - cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
   cbn[eval_readonly_setup]in Run.
   destruct(eval_instruction_in_context iw cfg context 0 no_nested_runner instruction first memory)
   as[[local state]|reason| |reason|reason]eqn:Instruction;cbn[bind_execution]in Run;try discriminate.
   econstructor;[exact Head|exact Instruction|eapply IH;[exact Tail|exact Run]].
Qed.
Theorem actual_pure_prefix_affine : forall prefix iw cfg context first last,
 forallb pure_prefix_instruction prefix=true->
 eval_pure_prefix iw context prefix first=Returned last->
 affine_prefix_execution iw cfg context prefix first last.
Proof.
 induction prefix as[|instruction rest IH];intros iw cfg context first last Checked Run.
 - cbn[eval_pure_prefix]in Run;injection Run as <-;constructor.
 - cbn[forallb]in Checked;apply Bool.andb_true_iff in Checked as[Head Tail].
   cbn[eval_pure_prefix]in Run.
   destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Instruction;
   cbn[bind_execution]in Run;try discriminate.
   eapply AffinePrefixStep with(fuel:=0%nat)(run:=no_nested_runner)(memory:=fun _=>None)(state:=fun _=>None).
   + unfold affine_primitiveb;rewrite Head;apply Bool.orb_true_r.
   + rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),Instruction;reflexivity.
   + eapply IH;[exact Tail|exact Run].
Qed.
Lemma affine_models_add_row : forall iw row column facts env id,
 affine_environment_models iw row column facts env->
 env id=Some(ScalarBinding(make_bits iw Index row))->
 affine_environment_models iw row column((id,affine_row_index)::facts)env.
Proof.
 intros iw row column facts env id Models Value other expression[Pair|Member].
 - injection Pair as <- <-;rewrite affine_value_row;exact Value.
 - apply Models;exact Member.
Qed.
Lemma affine_models_add_column : forall iw row column facts env id,
 affine_environment_models iw row column facts env->
 env id=Some(ScalarBinding(make_bits iw Index column))->
 affine_environment_models iw row column((id,affine_column_index)::facts)env.
Proof.
 intros iw row column facts env id Models Value other expression[Pair|Member].
 - injection Pair as <- <-;rewrite affine_value_column;exact Value.
 - apply Models;exact Member.
Qed.
