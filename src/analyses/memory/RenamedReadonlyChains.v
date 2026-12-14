(** Independent renamed lanes can share one straight readonly scope. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import vector.VectorScalarRenaming execution.PrimitiveRegionRenaming base.BoundedEnvironment rewrite.BodyCorrespondence readonly.ReadonlyRegion execution.RuntimeResultReadFrames execution.StructuredInstructionChain.
Import ListNotations.
Definition renamed_lane_frame bound(other:nat->nat)instruction:=
 forall id,(id<bound)%nat->~In(other id)(instruction_result_ids instruction).
Theorem renamed_readonly_primitive_with_other_lane:
 forall bound rename other iw cfg context first_fuel second_fuel first_run second_run instruction renamed
 first independent candidate memory local final,
 check_execution_context iw context=Returned tt->
 vector_renaming_injective bound rename->vector_renamed_environment bound rename first candidate->
 vector_renamed_environment bound other independent candidate->
 bounded_elementwise_instruction bound instruction->readonly_primitiveb instruction=true->
 vector_rename_instruction rename instruction=Some renamed->renamed_lane_frame bound other renamed->
 eval_instruction_in_context iw cfg context first_fuel first_run instruction first memory=Returned(local,final)->
 exists after,final=memory/\
 eval_instruction_in_context iw cfg context second_fuel second_run renamed candidate memory=Returned(after,memory)/\
 vector_renamed_environment bound rename local after/\vector_renamed_environment bound other independent after.
Proof.
 intros bound rename other iw cfg context first_fuel second_fuel first_run second_run instruction renamed
 first independent candidate memory local final Context Injective Agreement Other Bounded Readonly Rename Frame Execute.
 assert(Memory:final=memory)by(eapply readonly_primitive_memory;eassumption);subst final.
 destruct(renamed_primitive_same_context bound rename iw cfg context first_fuel second_fuel first_run second_run
 instruction renamed first candidate memory local memory Context Injective Agreement Bounded Rename Execute)
 as[after[Actual Updated]].
 exists after;split;[reflexivity|split;[exact Actual|split;[exact Updated|]]].
 intros id Bound;rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Actual(other id)(Frame id Bound));apply Other;exact Bound.
Qed.
Record checked_renamed_readonly_instruction bound rename other source candidate:Prop:={
 renamed_readonly_bounded:bounded_elementwise_instruction bound source;
 renamed_readonly_effect:readonly_primitiveb source=true;
 renamed_readonly_syntax:vector_rename_instruction rename source=Some candidate;
 renamed_readonly_frame:renamed_lane_frame bound other candidate
}.
Theorem renamed_readonly_chain_with_other_lane:
 forall instructions bound rename other iw cfg context first_fuel second_fuel renamed first independent candidate memory local final,
 check_execution_context iw context=Returned tt->vector_renaming_injective bound rename->
 vector_renamed_environment bound rename first candidate->vector_renamed_environment bound other independent candidate->
 Forall2(checked_renamed_readonly_instruction bound rename other)instructions renamed->
 completed_instruction_chain first_fuel iw cfg context instructions first memory local final->
 exists after,final=memory/\completed_instruction_chain second_fuel iw cfg context renamed candidate memory after memory/\
 vector_renamed_environment bound rename local after/\vector_renamed_environment bound other independent after.
Proof.
 induction instructions as[|head tail IH];intros bound rename other iw cfg context first_fuel second_fuel renamed first independent candidate memory local final
 Context Injective Agreement Other Checked Chain.
 - inversion Checked;subst;inversion Chain;subst;exists candidate;repeat split;try assumption;constructor.
 - inversion Checked as[|source mapped rest mapped_rest Head Tail];subst.
   inversion Chain as[|source rest env state middle written last last_memory Step Rest];subst.
   destruct Head as[Bounded Readonly Rename Frame].
   destruct(renamed_readonly_primitive_with_other_lane bound rename other iw cfg context first_fuel second_fuel
    (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context second_fuel iw cfg context)
    head mapped first independent candidate memory middle written Context Injective Agreement Other Bounded Readonly Rename Frame Step)
   as[next[Memory[Actual[Updated Kept]]]];subst written.
   destruct(IH bound rename other iw cfg context first_fuel second_fuel mapped_rest middle independent next memory local final
    Context Injective Updated Kept Tail Rest)as[after[Memory[Run[Local Independent]]]].
   exists after;split;[exact Memory|split;[econstructor;eassumption|auto]].
Qed.
Fixpoint interleave_primitive_chains(first second:list structured_instruction):list structured_instruction:=
 match first,second with
 |[],_=>second|_,[]=>first
 |head::tail,other::rest=>head::other::interleave_primitive_chains tail rest end.
Lemma interleave_primitive_chains_nil:forall first,interleave_primitive_chains first[]=first.
Proof. intros[];reflexivity. Qed.
Theorem renamed_readonly_interleaved_chains:
 forall first second bound left right iw cfg context left_fuel right_fuel target_fuel first_mapped second_mapped
 first_env second_env candidate memory first_final first_memory second_final second_memory,
 check_execution_context iw context=Returned tt->
 vector_renaming_injective bound left->vector_renaming_injective bound right->
 vector_renamed_environment bound left first_env candidate->vector_renamed_environment bound right second_env candidate->
 Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped->
 Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped->
 completed_instruction_chain left_fuel iw cfg context first first_env memory first_final first_memory->
 completed_instruction_chain right_fuel iw cfg context second second_env memory second_final second_memory->
 exists after,first_memory=memory/\second_memory=memory/\
 completed_instruction_chain target_fuel iw cfg context(interleave_primitive_chains first_mapped second_mapped)candidate memory after memory/\
 vector_renamed_environment bound left first_final after/\vector_renamed_environment bound right second_final after.
Proof.
 induction first as[|head tail IH];intros second bound left right iw cfg context left_fuel right_fuel target_fuel first_mapped second_mapped
 first_env second_env candidate memory first_final first_memory second_final second_memory
 Context LeftInjective RightInjective LeftAgreement RightAgreement LeftChecked RightChecked LeftChain RightChain.
 - inversion LeftChecked;subst first_mapped;inversion LeftChain;subst first_final first_memory.
   destruct(renamed_readonly_chain_with_other_lane second bound right left iw cfg context right_fuel target_fuel
    second_mapped second_env first_env candidate memory second_final second_memory
    Context RightInjective RightAgreement LeftAgreement RightChecked RightChain)as[after[Memory[Run[Right Left]]]].
   exists after;repeat split;try assumption.
 - destruct second as[|other rest].
   + inversion RightChecked;subst second_mapped;inversion RightChain;subst second_final second_memory.
     destruct(renamed_readonly_chain_with_other_lane(head::tail)bound left right iw cfg context left_fuel target_fuel
      first_mapped first_env second_env candidate memory first_final first_memory
      Context LeftInjective LeftAgreement RightAgreement LeftChecked LeftChain)as[after[Memory[Run[Left Right]]]].
     rewrite interleave_primitive_chains_nil;exists after;repeat split;try assumption.
   + inversion LeftChecked as[|source mapped remaining mapped_tail Head Tail];subst.
     inversion RightChecked as[|source mapped_other remaining mapped_rest Other Rest];subst.
     inversion LeftChain as[|source remaining env state left_local left_written last last_memory LeftStep LeftRest];subst.
     inversion RightChain as[|source remaining env state right_local right_written last last_memory RightStep RightRest];subst.
     destruct Head as[LeftBounded LeftReadonly LeftRename LeftFrame].
     destruct Other as[RightBounded RightReadonly RightRename RightFrame].
     destruct(renamed_readonly_primitive_with_other_lane bound left right iw cfg context left_fuel target_fuel
      (eval_region_in_context left_fuel iw cfg context)(eval_region_in_context target_fuel iw cfg context)
      head mapped first_env second_env candidate memory left_local left_written
      Context LeftInjective LeftAgreement RightAgreement LeftBounded LeftReadonly LeftRename LeftFrame LeftStep)
     as[left_after[LeftMemory[ActualLeft[LeftUpdated RightKept]]]];subst left_written.
     destruct(renamed_readonly_primitive_with_other_lane bound right left iw cfg context right_fuel target_fuel
      (eval_region_in_context right_fuel iw cfg context)(eval_region_in_context target_fuel iw cfg context)
      other mapped_other second_env left_local left_after memory right_local right_written
      Context RightInjective RightKept LeftUpdated RightBounded RightReadonly RightRename RightFrame RightStep)
     as[right_after[RightMemory[ActualRight[RightUpdated LeftKept]]]];subst right_written.
     destruct(IH rest bound left right iw cfg context left_fuel right_fuel target_fuel mapped_tail mapped_rest
      left_local right_local right_after memory first_final first_memory second_final second_memory
      Context LeftInjective RightInjective LeftKept RightUpdated Tail Rest LeftRest RightRest)
     as[after[FirstMemory[SecondMemory[Run[LeftFinal RightFinal]]]]].
     exists after;split;[exact FirstMemory|split;[exact SecondMemory|split;[|auto]]].
     cbn[interleave_primitive_chains];econstructor;[exact ActualLeft|];econstructor;eassumption.
Qed.
From Kcert.Analyses Require Import execution.ScopedRegionApplication execution.ScopedPairedRegion.
Theorem renamed_readonly_interleaved_outputs:
 forall first second bound left right iw cfg context left_fuel right_fuel first_mapped second_mapped
 first_env second_env candidate memory first_final first_memory second_final second_memory
 first_ids second_ids first_types second_types first_values second_values,
 check_execution_context iw context=Returned tt->
 vector_renaming_injective bound left->vector_renaming_injective bound right->
 vector_renamed_environment bound left first_env candidate->vector_renamed_environment bound right second_env candidate->
 Forall2(checked_renamed_readonly_instruction bound left right)first first_mapped->
 Forall2(checked_renamed_readonly_instruction bound right left)second second_mapped->
 completed_instruction_chain left_fuel iw cfg context first first_env memory first_final first_memory->
 completed_instruction_chain right_fuel iw cfg context second second_env memory second_final second_memory->
 identities_below bound first_ids->identities_below bound second_ids->
 lookup_bindings first_final first_ids=Returned first_values->lookup_bindings second_final second_ids=Returned second_values->
 runtime_arguments_check iw first_types first_values=true->runtime_arguments_check iw second_types second_values=true->
 eval_region_in_context(1+length(interleave_primitive_chains first_mapped second_mapped))iw cfg context YieldExit(first_types++second_types)
 (fold_right RegionDo(RegionEnd YieldExit(map left first_ids++map right second_ids))
 (interleave_primitive_chains first_mapped second_mapped))candidate memory=Returned(first_values++second_values,memory).
Proof.
 intros first second bound left right iw cfg context left_fuel right_fuel first_mapped second_mapped
 first_env second_env candidate memory first_final first_memory second_final second_memory
 first_ids second_ids first_types second_types first_values second_values
 Context LeftInjective RightInjective LeftAgreement RightAgreement LeftChecked RightChecked LeftChain RightChain
 FirstIds SecondIds FirstLookup SecondLookup FirstTypes SecondTypes.
 destruct(renamed_readonly_interleaved_chains first second bound left right iw cfg context left_fuel right_fuel 1
 first_mapped second_mapped first_env second_env candidate memory first_final first_memory second_final second_memory
 Context LeftInjective RightInjective LeftAgreement RightAgreement LeftChecked RightChecked LeftChain RightChain)
 as[after[FirstMemory[SecondMemory[Run[LeftFinal RightFinal]]]]].
 assert(LeftValues:lookup_bindings after(map left first_ids)=Returned first_values).
 { rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ LeftFinal FirstIds);exact FirstLookup. }
 assert(RightValues:lookup_bindings after(map right second_ids)=Returned second_values).
 { rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ RightFinal SecondIds);exact SecondLookup. }
 eapply completed_instruction_chain_region;[exact Context|exact Run|].
 apply scoped_yield_known_bindings;[exact Context|eapply runtime_lookup_append;eassumption|].
 eapply runtime_types_append;eassumption.
Qed.
