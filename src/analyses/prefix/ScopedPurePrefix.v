(** Sparse identity agreement extends through an actual copied pure prefix.
    It covers every result identity, including address calculations, rather
    than only the values listed in a fragment's final yield. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.correspondence Require Import SourcePrefixAffine.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
Import ListNotations.
Theorem scoped_copied_pure_instruction:forall scope instruction iw source_context worker_context first second local,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 pure_prefix_instruction instruction=true->
 scoped_structured_instruction scope(fun id=>id)(scoped_structured_region scope(fun id=>id))instruction instruction->
 scoped_renamed_environment scope(fun id=>id)first second->
 eval_pure_instruction iw source_context instruction first=Returned local->
 exists after,eval_pure_instruction iw worker_context instruction second=Returned after/\
 scoped_renamed_environment scope(fun id=>id)local after.
Proof.
 intros scope instruction iw source_context worker_context first second local SourceContext WorkerContext Pure Related Agree Run.
 destruct instruction;cbn[pure_prefix_instruction]in Pure;try discriminate;
   cbn[scoped_structured_instruction]in Related;try(destruct Related as[Ids Rename];discriminate).
 all:destruct Related as[[ids[Ids Included]]Rename];cbn[elementwise_instruction_ids]in Ids;injection Ids as <-;
   inversion Included as[|head tail Result Operands];subst.
 all:unfold eval_pure_instruction in Run|-*;rewrite SourceContext in Run;rewrite WorkerContext;cbn[bind_execution]in Run|-*.
 - assert(Args:lookup_scalars first operands=lookup_scalars second operands).
   { apply readset_lookup_scalars;intros id Member;apply Agree;rewrite Forall_forall in Operands;apply Operands;exact Member. }
   rewrite <-Args;destruct(lookup_scalars first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_scalar iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(bind_fresh first result(ScalarBinding value))as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst local.
   destruct(scoped_renamed_bind_fresh scope(fun id=>id) _ _ _ _ _ ltac:(intros a b A B Same;exact Same)Agree Result Bind)as[after[Bound Frame]].
   exists after;split;[rewrite Bound;reflexivity|exact Frame].
 - assert(Args:lookup_bindings first operands=lookup_bindings second operands).
   { apply readset_lookup_bindings;intros id Member;apply Agree;rewrite Forall_forall in Operands;apply Operands;exact Member. }
   rewrite <-Args;destruct(lookup_bindings first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_floating iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Run|-*;try discriminate.
   destruct(bind_fresh first result value)as[bound|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Run;try discriminate.
   inversion Run;subst local.
   destruct(scoped_renamed_bind_fresh scope(fun id=>id) _ _ _ _ _ ltac:(intros a b A B Same;exact Same)Agree Result Bind)as[after[Bound Frame]].
   exists after;split;[rewrite Bound;reflexivity|exact Frame].
Qed.

Theorem scoped_copied_pure_prefix:forall instructions scope source_tail worker_tail iw source_context worker_context first second local,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 forallb pure_prefix_instruction instructions=true->
 scoped_structured_region scope(fun id=>id)(fold_right RegionDo source_tail instructions)(fold_right RegionDo worker_tail instructions)->
 scoped_renamed_environment scope(fun id=>id)first second->
 eval_pure_prefix iw source_context instructions first=Returned local->
 exists after,eval_pure_prefix iw worker_context instructions second=Returned after/\scoped_renamed_environment scope(fun id=>id)local after.
Proof.
 induction instructions as[|instruction following IH];intros scope source_tail worker_tail iw source_context worker_context first second local
   SourceContext WorkerContext Pure Related Agree Run.
 - inversion Run;subst local;exists second;split;[reflexivity|exact Agree].
 - cbn[forallb]in Pure;apply andb_true_iff in Pure as[Head Tail].
   destruct(scoped_structured_region_head _ _ _ _ _ _ Related)as[HeadRelated TailRelated].
   cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw source_context instruction first)as[middle|reason| |reason|reason]eqn:Step;
     cbn[bind_execution]in Run;try discriminate.
   destruct(scoped_copied_pure_instruction _ _ _ _ _ _ _ _ SourceContext WorkerContext Head HeadRelated Agree Step)as[mapped[Mapped Frame]].
   destruct(IH _ _ _ _ _ _ _ _ _ SourceContext WorkerContext Tail TailRelated Frame Run)as[after[Rest Final]].
   exists after;split;[cbn[eval_pure_prefix];rewrite Mapped;exact Rest|exact Final].
Qed.

Theorem actual_scoped_copied_pure_prefix_results:forall instructions scope source_tail worker_tail source_fuel worker_fuel iw cfg
 source_context worker_context first second source_memory worker_memory source_remaining worker_remaining source_after worker_after source_final worker_final,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 forallb pure_prefix_instruction instructions=true->
 scoped_structured_region scope(fun id=>id)(fold_right RegionDo source_tail instructions)(fold_right RegionDo worker_tail instructions)->
 scoped_renamed_environment scope(fun id=>id)first second->
 eval_instruction_prefix source_fuel iw cfg source_context instructions first source_memory=Returned(source_remaining,(source_after,source_final))->
 eval_instruction_prefix worker_fuel iw cfg worker_context instructions second worker_memory=Returned(worker_remaining,(worker_after,worker_final))->
 scoped_renamed_environment scope(fun id=>id)source_after worker_after/\source_final=source_memory/\worker_final=worker_memory.
Proof.
 intros instructions scope source_tail worker_tail source_fuel worker_fuel iw cfg source_context worker_context first second source_memory worker_memory
   source_remaining worker_remaining source_after worker_after source_final worker_final SourceContext WorkerContext Pure Related Agree Source Worker.
 destruct(actual_source_pure_prefix_execution _ _ _ _ _ _ _ _ _ _ Pure Source)as[SourcePure SourceMemory].
 destruct(actual_source_pure_prefix_execution _ _ _ _ _ _ _ _ _ _ Pure Worker)as[WorkerPure WorkerMemory].
 destruct(scoped_copied_pure_prefix _ _ _ _ _ _ _ _ _ _ SourceContext WorkerContext Pure Related Agree SourcePure)as[after[Mapped Frame]].
 rewrite WorkerPure in Mapped;injection Mapped as <-;split;[exact Frame|split;assumption].
Qed.
