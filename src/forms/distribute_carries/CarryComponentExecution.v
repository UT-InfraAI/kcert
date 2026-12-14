(** Extract one actual readonly carry component from a multi-carry body.
    The result comes from the source interpreter and its actual yield list.
    No floating-point expression is reassociated or replaced by an oracle. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import ReductionTreeProgram.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection.
Import ListNotations.

Definition carry_component_source before component after outputs:=
 fold_right RegionDo(fold_right RegionDo(fold_right RegionDo(RegionEnd YieldExit outputs)after)component)before.

Lemma readonly_structured_prefix_memory:forall instructions fuel iw cfg context env memory remaining local final,
 forallb readonly_instructionb instructions=true->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->final=memory.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context env memory remaining local final Checked Run;
 cbn[eval_instruction_prefix]in Run.
 - inversion Run;reflexivity.
 - apply Bool.andb_true_iff in Checked as[Head Tail].
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
     as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   assert(Memory:state=memory).
   { eapply readonly_instruction_memory;[exact Head| |exact Step].
     intros;eapply readonly_region_memory;eassumption. }
   subst state;eapply IH;[exact Tail|exact Run].
Qed.
Lemma instruction_prefix_fuel_bound:forall instructions fuel iw cfg context env memory remaining local final,
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 (remaining<=fuel)%nat.
Proof.
 induction instructions as[|instruction following IH];intros fuel iw cfg context env memory remaining local final Run;
 cbn[eval_instruction_prefix]in Run.
 - injection Run as <- <- <-;lia.
 - destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|fuel];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
     as[[next state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   pose proof(IH _ _ _ _ _ _ _ _ _ Run);lia.
Qed.
Lemma singleton_projection_at_index:forall A(values:list A)lane value,
 nth_error values lane=Some value->singleton_carry_projection lane values=[value].
Proof.
 intros A values;induction values as[|head tail IH];intros[|lane]value At;cbn in At;try discriminate.
 - injection At as <-;reflexivity.
 - apply IH;exact At.
Qed.
Lemma completed_yield_lookup:forall fuel iw cfg context types ids environment memory values final,
 eval_region_in_context fuel iw cfg context YieldExit types(RegionEnd YieldExit ids)environment memory=Returned(values,final)->
 (0<fuel)%nat/\lookup_bindings environment ids=Returned values/\final=memory.
Proof.
 intros[|fuel]iw cfg context types ids environment memory values final Run;
 cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 cbn[exit_eqb check_runtime_region_result check_typed_region_result]in Run.
 destruct(lookup_bindings environment ids)as[bindings|reason| |reason|reason]eqn:Bindings;cbn[bind_execution]in Run;try discriminate.
 unfold check_runtime_region_result,check_typed_region_result in Run;cbn[bind_execution]in Run.
 destruct(runtime_arguments_check iw types bindings);cbn[bind_execution]in Run;[|discriminate].
 injection Run as <- <-;repeat split;try assumption;lia.
Qed.
Lemma typed_singleton_yield:forall fuel iw cfg context ty id environment memory value,
 (0<fuel)%nat->check_execution_context iw context=Returned tt->environment id=Some value->
 runtime_arguments_check iw[ty][value]=true->
 eval_region_in_context fuel iw cfg context YieldExit[ty](RegionEnd YieldExit[id])environment memory=Returned([value],memory).
Proof.
 intros[|fuel]iw cfg context ty id environment memory value Positive Context Known Types;[lia|].
 cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb lookup_bindings].
 rewrite Known;cbn[bind_execution check_runtime_region_result check_typed_region_result];rewrite Types;reflexivity.
Qed.

Theorem actual_carry_component_projection:forall before component after outputs lane result fuel iw cfg context count ty
 environment memory values final,
 forallb readonly_instructionb before=true->forallb readonly_instructionb component=true->
 forallb readonly_instructionb after=true->nth_error outputs lane=Some result->(lane<count)%nat->
 result_ids_disjointb[result](runtime_prefix_result_ids after)=true->
 eval_region_in_context fuel iw cfg context YieldExit(repeat ty count)
   (carry_component_source before component after outputs)environment memory=Returned(values,final)->
 exists before_fuel before_env after_fuel after_env,
 final=memory/\
 eval_instruction_prefix fuel iw cfg context before environment memory=Returned(before_fuel,(before_env,memory))/\
 eval_instruction_prefix before_fuel iw cfg context component before_env memory=Returned(after_fuel,(after_env,memory))/\
 eval_region_in_context before_fuel iw cfg context YieldExit[ty]
   (fold_right RegionDo(RegionEnd YieldExit[result])component)before_env memory=
   Returned(singleton_carry_projection lane values,memory).
Proof.
 intros before component after outputs lane result fuel iw cfg context count ty environment memory values final
 Before Component After Selected Lane Separate Run.
 pose proof(eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run)as OutputTypes.
 unfold carry_component_source in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)
   as[before_fuel[before_env[before_memory[Prefix Rest]]]].
 assert(BeforeMemory:before_memory=memory)by(eapply readonly_structured_prefix_memory;[exact Before|exact Prefix]);subst before_memory.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Rest)
   as[after_fuel[after_env[after_memory[ComponentRun Suffix]]]].
 assert(ComponentMemory:after_memory=memory)by(eapply readonly_structured_prefix_memory;[exact Component|exact ComponentRun]);subst after_memory.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Suffix)
   as[end_fuel[end_env[end_memory[AfterRun End]]]].
 assert(AfterMemory:end_memory=memory)by(eapply readonly_structured_prefix_memory;[exact After|exact AfterRun]);subst end_memory.
 destruct(completed_yield_lookup _ _ _ _ _ _ _ _ _ _ End)as[EndPositive[Yield Final]];subst final.
 destruct(lookup_bindings_at_index _ _ _ _ _ Yield Selected)as[value[Value Known]].
 assert(AfterKnown:after_env result=Some value).
 { rewrite <-(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ AfterRun result);[exact Known|].
   apply(result_ids_disjointb_sound _ _ Separate result);cbn;auto. }
 assert(Projection:singleton_carry_projection lane values=[value])by(eapply singleton_projection_at_index;exact Value).
 assert(Types:runtime_arguments_check iw[ty][value]=true).
 { rewrite <-Projection;eapply uniform_carry_projection_types;[exact Lane|exact OutputTypes]. }
 assert(AfterPositive:(0<after_fuel)%nat).
 { pose proof(instruction_prefix_fuel_bound _ _ _ _ _ _ _ _ _ _ AfterRun);lia. }
 assert(Context:check_execution_context iw context=Returned tt).
 { destruct end_fuel as[|end_fuel];[lia|];cbn[eval_region_in_context]in End.
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Checked;
   cbn[bind_execution]in End;try discriminate;reflexivity. }
 exists before_fuel,before_env,after_fuel,after_env;split;[reflexivity|];split;[exact Prefix|];split;[exact ComponentRun|].
 rewrite region_prefix_execution,ComponentRun;cbn[bind_execution];rewrite Projection.
 eapply typed_singleton_yield;eassumption.
Qed.

(** A component descriptor is data. These checks bind it to the actual source
    body and enforce the read and result frames used above. *)
From Kcert.Analyses.execution Require Import StructuredEquality.
Record checked_carry_component body lane before component after outputs result:={
 carry_component_matches:body=carry_component_source before component after outputs;
 carry_component_before_readonly:forallb readonly_instructionb before=true;
 carry_component_readonly:forallb readonly_instructionb component=true;
 carry_component_after_readonly:forallb readonly_instructionb after=true;
 carry_component_selected:nth_error outputs lane=Some result;
 carry_component_result_frame:result_ids_disjointb[result](runtime_prefix_result_ids after)=true
}.
Definition certify_carry_component body lane before component after outputs result:
 option(checked_carry_component body lane before component after outputs result).
Proof.
 destruct(structured_region_eq_dec body(carry_component_source before component after outputs))as[Syntax|Different];[|exact None].
 destruct(forallb readonly_instructionb before)eqn:Before;[|exact None].
 destruct(forallb readonly_instructionb component)eqn:Component;[|exact None].
 destruct(forallb readonly_instructionb after)eqn:After;[|exact None].
 destruct(nth_error outputs lane)as[selected|]eqn:Selected;[|exact None].
 destruct(Nat.eq_dec selected result)as[Same|Different];[subst selected|exact None].
 destruct(result_ids_disjointb[result](runtime_prefix_result_ids after))eqn:Frame;[|exact None].
 exact(Some{|carry_component_matches:=Syntax;carry_component_before_readonly:=Before;
   carry_component_readonly:=Component;carry_component_after_readonly:=After;
   carry_component_selected:=Selected;carry_component_result_frame:=Frame|}).
Defined.
Theorem checked_carry_component_projection:forall body lane before component after outputs result
 (checked:checked_carry_component body lane before component after outputs result)fuel iw cfg context count ty
 environment memory values final,
 (lane<count)%nat->
 eval_region_in_context fuel iw cfg context YieldExit(repeat ty count)body environment memory=Returned(values,final)->
 exists before_fuel before_env after_fuel after_env,
 final=memory/\
 eval_instruction_prefix fuel iw cfg context before environment memory=Returned(before_fuel,(before_env,memory))/\
 eval_instruction_prefix before_fuel iw cfg context component before_env memory=Returned(after_fuel,(after_env,memory))/\
 eval_region_in_context before_fuel iw cfg context YieldExit[ty]
   (fold_right RegionDo(RegionEnd YieldExit[result])component)before_env memory=
   Returned(singleton_carry_projection lane values,memory).
Proof.
 intros body lane before component after outputs result checked fuel iw cfg context count ty environment memory values final Lane Run.
 destruct checked as[Syntax Before Component After Selected Frame];subst body.
 eapply actual_carry_component_projection;eassumption.
Qed.
