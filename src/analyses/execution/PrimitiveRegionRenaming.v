(** Exact same-context SSA renaming of primitive value regions. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence vector.VectorScalarRenaming execution.BoundedStraightRegion execution.StructuredBodyCorrespondence.
Import ListNotations.
Theorem renamed_primitive_same_context:forall bound rename iw cfg context first_fuel second_fuel first_run second_run
 instruction renamed first second memory local final,
 check_execution_context iw context=Returned tt->
 vector_renaming_injective bound rename->vector_renamed_environment bound rename first second->
 bounded_elementwise_instruction bound instruction->vector_rename_instruction rename instruction=Some renamed->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction first memory=Returned(local,final)->
 exists after,eval_instruction_in_context iw cfg context second_fuel second_run renamed second memory=Returned(after,final)/\
 vector_renamed_environment bound rename local after.
Proof.
 intros bound rename iw cfg context first_fuel second_fuel first_run second_run instruction renamed first second memory local final
 Context Injective Agreement[ids[Ids Bounded]]Rename Execute.
 destruct instruction;cbn[elementwise_instruction_ids]in Ids;try discriminate;injection Ids as <-;
 cbn[vector_rename_instruction]in Rename;inversion Rename;subst renamed.
 all:inversion Bounded as[|head tail Head Tail];subst.
 all:unfold eval_instruction_in_context in Execute|-*;rewrite Context in Execute|-*;cbn[bind_execution]in Execute|-*.
 - rewrite vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Agreement Tail).
   destruct(lookup_scalars first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_scalar iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh first result(ScalarBinding value))as[next|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst local final.
   destruct(vector_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agreement Head Bound)as[after[Bind Frame]].
   exists after;rewrite Bind;cbn[bind_execution];auto.
 - inversion Tail as[|head tail View Indices];subst.
   change(lookup_runtime_view second(rename view))with(lookup_runtime_view(fun id=>second(rename id))view).
   rewrite<-(bounded_lookup_view _ _ _ _ Agreement View),vector_lookup_scalars_renamed,
   <-(bounded_lookup_scalars _ _ _ _ Agreement Indices).
   destruct(lookup_runtime_view first view)as[source|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_scalars first indices)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_runtime_memref_load iw cfg(execution_access_context context)memory source args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh first result value)as[next|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst local final.
   destruct(vector_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agreement Head Bound)as[after[Bind Frame]].
   exists after;rewrite Bind;cbn[bind_execution];auto.
 - inversion Tail as[|head tail Value Indices];subst.
   change(lookup_runtime_view second(rename view))with(lookup_runtime_view(fun id=>second(rename id))view).
   change(lookup_binding second(rename value))with(lookup_binding(fun id=>second(rename id))value).
   rewrite<-(bounded_lookup_view _ _ _ _ Agreement Head),<-(bounded_lookup_binding _ _ _ _ Agreement Value),
   vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Agreement Indices).
   destruct(lookup_runtime_view first view)as[source|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_binding first value)as[binding|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(lookup_scalars first indices)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory source args binding)as[next|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   inversion Execute;subst local final;exists second;auto.
 - rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ Agreement Tail).
   destruct(lookup_bindings first operands)as[args|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_floating_in _ iw operation args)as[value|reason| |reason|reason];cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(bind_fresh first result value)as[next|reason| |reason|reason]eqn:Bound;cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst local final.
   destruct(vector_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agreement Head Bound)as[after[Bind Frame]].
   exists after;rewrite Bind;cbn[bind_execution];auto.
Qed.
Fixpoint rename_primitive_value_region rename body:option structured_region:=match body with
 |RegionEnd kind ids=>Some(RegionEnd kind(map rename ids))
 |RegionDo instruction following=>match vector_rename_instruction rename instruction,rename_primitive_value_region rename following with
 |Some renamed,Some tail=>Some(RegionDo renamed tail)|_,_=>None end end.
Theorem renamed_primitive_value_region:forall body bound rename fuel iw cfg context expected types renamed first second memory values final,
 check_execution_context iw context=Returned tt->
 vector_renaming_injective bound rename->vector_renamed_environment bound rename first second->
 bounded_straight_value_regionb bound body=true->rename_primitive_value_region rename body=Some renamed->
 eval_region_in_context fuel iw cfg context expected types body first memory=Returned(values,final)->
 eval_region_in_context fuel iw cfg context expected types renamed second memory=Returned(values,final).
Proof.
 induction body as[kind ids|instruction following IH];intros bound rename fuel iw cfg context expected types renamed first second memory values final
 Context Injective Agreement Bounded Rename Execute.
 - cbn[rename_primitive_value_region]in Rename;injection Rename as <-.
   cbn[bounded_straight_value_regionb]in Bounded;apply bounded_identitiesb_sound in Bounded.
   destruct fuel;cbn[eval_region_in_context]in Execute|-*;rewrite Context in Execute|-*;cbn[bind_execution]in Execute|-*;try discriminate.
   rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ Agreement Bounded);exact Execute.
 - cbn[bounded_straight_value_regionb]in Bounded;apply Bool.andb_true_iff in Bounded as[Head Tail].
   cbn[rename_primitive_value_region]in Rename.
   destruct(vector_rename_instruction rename instruction)as[head|]eqn:Renamed;[|discriminate].
   destruct(rename_primitive_value_region rename following)as[tail|]eqn:Following;[|discriminate].
   injection Rename as <-.
   destruct fuel;cbn[eval_region_in_context]in Execute|-*;rewrite Context in Execute|-*;cbn[bind_execution]in Execute|-*;try discriminate.
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction first memory)
   as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Execute;try discriminate.
   destruct(renamed_primitive_same_context bound rename iw cfg context fuel fuel
   (eval_region_in_context fuel iw cfg context)(eval_region_in_context fuel iw cfg context)
   instruction head first second memory local state Context Injective Agreement(bounded_elementwise_instructionb_sound _ _ Head)Renamed Step)
   as[after[Actual Frame]].
   rewrite Actual;cbn[bind_execution];eapply IH;try eassumption.
Qed.
