(** One lane executes one source component. A straight readonly component of
    the multi-carry body, renamed onto the first component's code, runs in the
    lane's environment and returns exactly the component's yields. The proof
    uses actual source executions; no expression is rewritten or reassociated. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR StaticStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming RuntimeResultReadFrames StructuredBindingFrame StructuredEquality.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.execution Require Import ParallelCoordinateExecution.
Import ListNotations.

Definition warp_fold_straightb instruction:=match instruction with
 | ScalarInstruction _ _ _|FloatingInstruction _ _ _|LoadInstruction _ _ _=>true|_=>false end.

Section Execution.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.

Lemma warp_fold_bind_fresh_unbound:forall env id value next,bind_fresh env id value=Returned next->env id=None.
Proof. intros env id value next Bind;unfold bind_fresh in Bind;destruct(env id);[discriminate|reflexivity]. Qed.
Lemma warp_fold_straight_step:forall fuel run instruction env memory local final,
 warp_fold_straightb instruction=true->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
 final=memory /\(forall id,In id(instruction_result_ids instruction)->env id=None) /\
 (forall id value,env id=Some value->local id=Some value).
Proof.
 intros fuel run instruction env memory local final Straight Execute.
 split;[|split;[|eapply structured_instruction_preserves_existing;exact Execute]].
 - destruct instruction;cbn in Straight;try discriminate;unfold eval_instruction_in_context in Execute;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate;
   repeat match type of Execute with
   |context[bind_execution ?outcome _]=>let value:=fresh"value"in let reason:=fresh"reason"in
    destruct outcome as[value|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate end;
   inversion Execute;reflexivity.
 - intros id Member;destruct instruction;cbn in Straight;try discriminate;cbn[instruction_result_ids]in Member;
   destruct Member as[<-|[]];unfold eval_instruction_in_context in Execute;
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate;
   repeat match type of Execute with
   |context[bind_execution ?outcome _]=>let value:=fresh"value"in let reason:=fresh"reason"in let Part:=fresh"Part"in
    destruct outcome as[value|reason| |reason|reason]eqn:Part;cbn[bind_execution]in Execute;try discriminate end;
   eapply warp_fold_bind_fresh_unbound;eassumption.
Qed.
(** A successful straight prefix reads unbound result identities and keeps memory. *)
Theorem warp_fold_prefix_facts:forall instructions fuel env memory remaining local final,
 forallb warp_fold_straightb instructions=true->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 final=memory /\(forall id,In id(runtime_prefix_result_ids instructions)->env id=None) /\
 (forall id value,env id=Some value->local id=Some value) /\
 (fuel=remaining+List.length instructions)%nat.
Proof.
 induction instructions as[|instruction following IH];intros fuel env memory remaining local final Straight Run;cbn[eval_instruction_prefix]in Run.
 - injection Run as <- <- <-;repeat split;cbn;try contradiction;auto;lia.
 - apply Bool.andb_true_iff in Straight as[Head Tail].
   destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
   destruct fuel as[|rest];[discriminate|].
   destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
    as[[middle state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(warp_fold_straight_step _ _ _ _ _ _ _ Head Step)as[Memory[Fresh Kept]];subst state.
   destruct(IH _ _ _ _ _ _ Tail Run)as[Final[Later[KeptLater Fuel]]].
   split;[exact Final|split;[|split;[intros;apply KeptLater,Kept;assumption|cbn;lia]]].
   intros id Member;cbn[runtime_prefix_result_ids flat_map]in Member;apply in_app_or in Member as[Here|There].
   + exact(Fresh id Here).
   + destruct(env id)as[value|]eqn:Bound;[|reflexivity].
     pose proof(Later id There)as Unbound;rewrite(Kept _ _ Bound)in Unbound;discriminate.
Qed.

Theorem warp_fold_prefix_bound:forall instructions fuel env memory remaining local final,
 forallb warp_fold_straightb instructions=true->
 eval_instruction_prefix fuel iw cfg context instructions env memory=Returned(remaining,(local,final))->
 forall id,In id(runtime_prefix_result_ids instructions)->local id<>None.
Proof.
 induction instructions as[|instruction following IH];intros fuel env memory remaining local final Straight Run id Member;
 cbn[eval_instruction_prefix]in Run;[contradiction|].
 apply Bool.andb_true_iff in Straight as[Head Tail].
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;cbn[bind_execution]in Run;try discriminate.
 destruct fuel as[|rest];[discriminate|].
 destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction env memory)
  as[[middle state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 cbn[runtime_prefix_result_ids flat_map]in Member;apply in_app_or in Member as[Here|There];[|eapply IH;eassumption].
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ Tail Run)as[_[_[Kept _]]].
 assert(Bound:middle id<>None).
 { destruct instruction;cbn in Head;try discriminate;cbn[instruction_result_ids]in Here;destruct Here as[<-|[]];
   unfold eval_instruction_in_context in Step;rewrite Context in Step;cbn[bind_execution]in Step;
   repeat match type of Step with
   |context[bind_execution ?outcome _]=>let value:=fresh"value"in let reason:=fresh"reason"in let Part:=fresh"Part"in
    destruct outcome as[value|reason| |reason|reason]eqn:Part;cbn[bind_execution]in Step;try discriminate end;
   injection Step as <- _;erewrite bind_fresh_lookup by eassumption;discriminate. }
 destruct(middle id)as[value|]eqn:Value;[|contradiction].
 rewrite(Kept _ _ Value);discriminate.
Qed.

(** Renamed straight prefixes execute in a related environment with any
    sufficient fuel, ending in a related environment. *)
Definition warp_fold_renamed_instruction scope rename instruction renamed:=
 scoped_primitive_ids scope instruction /\vector_rename_instruction rename instruction=Some renamed.
Theorem warp_fold_renamed_prefix:forall scope rename source target first second memory fuel remaining local final fuel',
 check_execution_context iw context=Returned tt->scoped_renaming_injective scope rename->
 Forall2(warp_fold_renamed_instruction scope rename)source target->
 scoped_renamed_environment scope rename first second->
 eval_instruction_prefix fuel iw cfg context source first memory=Returned(remaining,(local,final))->
 (List.length target<=fuel')%nat->
 exists after,eval_instruction_prefix fuel' iw cfg context target second memory=Returned(fuel'-List.length target,(after,final)) /\
 scoped_renamed_environment scope rename local after.
Proof.
 intros scope rename source target first second memory fuel remaining local final fuel' Context Injective Related.
 revert first second memory fuel remaining local final fuel'.
 induction Related as[|instruction renamed source target[Ids Rename]Rest IH];
 intros first second memory fuel remaining local final fuel' Agree Run Fuel;cbn[eval_instruction_prefix]in Run|-*.
 - injection Run as <- <- <-;exists second;split;[rewrite Nat.sub_0_r;reflexivity|exact Agree].
 - rewrite Context in Run|-*;cbn[bind_execution]in Run|-*.
   destruct fuel as[|rest];[discriminate|].
   destruct fuel' as[|rest'];[cbn in Fuel;lia|].
   destruct(eval_instruction_in_context iw cfg context rest(eval_region_in_context rest iw cfg context)instruction first memory)
    as[[middle state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(scoped_renamed_primitive scope rename iw cfg context rest rest'(eval_region_in_context rest iw cfg context)
    (eval_region_in_context rest' iw cfg context)instruction renamed first second memory middle state Context Injective Agree Ids Rename Step)
    as[after[Renamed Next]].
   rewrite Renamed;cbn[bind_execution].
   destruct(IH _ _ _ _ _ _ _ rest' Next Run ltac:(cbn in Fuel;lia))as[final_env[Tail Final]].
   exists final_env;split;[|exact Final].
   replace(S rest'-List.length(renamed::target))%nat with(rest'-List.length target)%nat by(cbn;lia);exact Tail.
Qed.
Lemma warp_fold_identity_renamed:forall scope instruction,
 warp_fold_straightb instruction=true->scoped_primitive_ids scope instruction->
 warp_fold_renamed_instruction scope(fun id=>id)instruction instruction.
Proof.
 intros scope instruction Straight Ids;split;[exact Ids|].
 destruct instruction;cbn in Straight;try discriminate;cbn[vector_rename_instruction];rewrite !map_id;reflexivity.
Qed.

(** Straight yields and their types. *)
Lemma warp_fold_yield_result:forall fuel types ids environment memory values final,
 eval_region_in_context fuel iw cfg context YieldExit types(RegionEnd YieldExit ids)environment memory=Returned(values,final)->
 lookup_bindings environment ids=Returned values /\final=memory /\runtime_arguments_check iw types values=true.
Proof.
 intros[|fuel]types ids environment memory values final Run;cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution]in Run;try discriminate.
 cbn[exit_eqb]in Run;unfold check_runtime_region_result,check_typed_region_result in Run.
 destruct(lookup_bindings environment ids)as[bindings|reason| |reason|reason]eqn:Bindings;cbn[bind_execution]in Run;try discriminate.
 destruct(runtime_arguments_check iw types bindings)eqn:Typed;cbn[bind_execution]in Run;[|discriminate].
 injection Run as <- <-;auto.
Qed.
Lemma warp_fold_yield_run:forall fuel types ids environment memory values,
 check_execution_context iw context=Returned tt->lookup_bindings environment ids=Returned values->
 runtime_arguments_check iw types values=true->
 eval_region_in_context(S fuel)iw cfg context YieldExit types(RegionEnd YieldExit ids)environment memory=Returned(values,memory).
Proof.
 intros fuel types ids environment memory values Context Lookup Typed;cbn[eval_region_in_context];rewrite Context;cbn[bind_execution exit_eqb].
 unfold check_runtime_region_result,check_typed_region_result;rewrite Lookup;cbn[bind_execution];rewrite Typed;reflexivity.
Qed.
Definition warp_fold_project(values:list runtime_binding)positions:=
 map(fun position=>nth position values(ScalarBinding(Poison Index)))positions.
Lemma warp_fold_lookup_positions:forall environment ids values positions,
 lookup_bindings environment ids=Returned values->Forall(fun position=>position<List.length ids)%nat positions->
 lookup_bindings environment(map(fun position=>nth position ids 0)positions)=Returned(warp_fold_project values positions).
Proof.
 intros environment ids values positions Lookup Bounds;induction Bounds as[|position rest Bound Rest IH];[reflexivity|].
 cbn[map lookup_bindings].
 assert(Found:environment(nth position ids 0)=Some(nth position values(ScalarBinding(Poison Index)))).
 { clear-Lookup Bound;revert values position Lookup Bound;induction ids as[|id ids IHids];intros values position Lookup Bound;
   cbn in Bound;[lia|].
   cbn[lookup_bindings]in Lookup;destruct(environment id)as[value|]eqn:Value;[|discriminate].
   destruct(lookup_bindings environment ids)as[tail| | | |]eqn:Tail;cbn[bind_execution]in Lookup;try discriminate.
   injection Lookup as <-;destruct position as[|position];cbn;[exact Value|apply IHids;[reflexivity|lia]]. }
 rewrite Found;cbn[bind_execution];unfold warp_fold_project in IH;rewrite IH;reflexivity.
Qed.
Lemma warp_fold_project_typed:forall ty count values positions,
 runtime_arguments_check iw(repeat ty count)values=true->Forall(fun position=>position<count)%nat positions->
 runtime_arguments_check iw(repeat ty(List.length positions))(warp_fold_project values positions)=true.
Proof.
 intros ty count values positions Typed Bounds;induction Bounds as[|position rest Bound Rest IH];[reflexivity|].
 unfold warp_fold_project in IH|-*;cbn[List.length repeat map runtime_arguments_check];rewrite IH,Bool.andb_true_r.
 clear-Typed Bound;revert values position Typed Bound;induction count as[|count IHcount];intros values position Typed Bound;[lia|].
 destruct values as[|value values];cbn in Typed;[discriminate|apply Bool.andb_true_iff in Typed as[Head Tail]].
 destruct position as[|position];cbn;[exact Head|apply IHcount;[exact Tail|lia]].
Qed.

(** The component theorem for one loop iteration. *)
Theorem warp_fold_component_iteration:forall shared before segment after yields positions lane_segment lane_yields
 support rename(scope:nat->Prop)fuel types count source lane memory values final fuel',
 check_execution_context iw context=Returned tt->
 forallb warp_fold_straightb(shared++before++segment++after)=true->
 types=repeat(FloatingType Binary32)count->Forall(fun position=>position<count)%nat positions->
 List.length yields=count->
 eval_region_in_context fuel iw cfg context YieldExit types
  (fold_right RegionDo(RegionEnd YieldExit yields)(shared++before++segment++after))source memory=Returned(values,final)->
 Forall(fun position=>In(nth position yields 0)(runtime_prefix_result_ids segment))positions->
 Forall2(warp_fold_renamed_instruction(fun id=>In id support)rename)segment lane_segment->
 scoped_renaming_injective(fun id=>In id support)rename->
 lane_yields=map rename(map(fun position=>nth position yields 0)positions)->
 Forall(fun position=>In(nth position yields 0)support)positions->
 Forall(scoped_primitive_ids scope)shared->
 scoped_renamed_environment scope(fun id=>id)source lane->
 (forall id,In id(runtime_prefix_result_ids lane_segment)->lane id=None)->
 (forall id,In id support->
  (In id(runtime_prefix_result_ids segment) /\scope(rename id) /\~In(rename id)(runtime_prefix_result_ids shared) /\
    In(rename id)(runtime_prefix_result_ids lane_segment)) \/
  (~In id(runtime_prefix_result_ids(shared++before)) /\~In(rename id)(runtime_prefix_result_ids shared) /\
    source id=lane(rename id)) \/
  (rename id=id /\scope id /\~In id(runtime_prefix_result_ids before)))->
 (S(List.length shared+List.length lane_segment)<=fuel')%nat->
 final=memory /\
 eval_region_in_context fuel' iw cfg context YieldExit(repeat(FloatingType Binary32)(List.length positions))
  (fold_right RegionDo(RegionEnd YieldExit lane_yields)(shared++lane_segment))lane memory=
  Returned(warp_fold_project values positions,memory).
Proof.
 intros shared before segment after yields positions lane_segment lane_yields support rename scope fuel types count source lane memory values final fuel'
 Context Straight Types Bounds YieldLength Run Defined Renamed Injective LaneYields Supported SharedScope Entry LaneFresh Classify Fuel.
 rewrite !forallb_app in Straight;repeat rewrite Bool.andb_true_iff in Straight;destruct Straight as[SharedStraight[BeforeStraight[SegmentStraight AfterStraight]]].
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(warp_fold_yield_result _ _ _ _ _ _ _ Yield)as[Lookup[FinalMemory Typed]];subst final.
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Prefix)as[f1[sharedenv[m1[SharedRun Rest1]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest1)as[f2[beforeenv[m2[BeforeRun Rest2]]]].
 destruct(instruction_prefix_append_returned _ _ _ _ _ _ _ _ _ _ _ Rest2)as[f3[segmentenv[m3[SegmentRun AfterRun]]]].
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ SharedStraight SharedRun)as[M1[SharedFresh[SharedKept SharedFuel]]];subst m1.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ BeforeStraight BeforeRun)as[M2[BeforeFresh[BeforeKept BeforeFuel]]];subst m2.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ SegmentStraight SegmentRun)as[M3[SegmentFresh[SegmentKept SegmentFuel]]];subst m3.
 destruct(warp_fold_prefix_facts _ _ _ _ _ _ _ AfterStraight AfterRun)as[MemoryFinal[AfterFresh[AfterKept AfterFuel]]].
 split;[exact MemoryFinal|].
 (* The shared prefix runs identically in the lane. *)
 assert(SharedRelated:Forall2(warp_fold_renamed_instruction scope(fun id=>id))shared shared).
 { clear-SharedScope SharedStraight;induction SharedScope as[|instruction rest Ids Rest IH];[constructor|].
   cbn in SharedStraight;apply Bool.andb_true_iff in SharedStraight as[Head Tail].
   constructor;[apply warp_fold_identity_renamed;assumption|apply IH;exact Tail]. }
 assert(Identity:scoped_renaming_injective scope(fun id=>id))by(intros a b _ _ Same;exact Same).
 destruct(warp_fold_renamed_prefix scope(fun id=>id)shared shared source lane memory fuel f1 sharedenv memory
  fuel' Context Identity SharedRelated Entry SharedRun ltac:(lia))as[laneshared[LaneShared SharedAgree]].
 (* The component environment relates to the lane after the shared prefix. *)
 assert(ComponentAgree:scoped_renamed_environment(fun id=>In id support)rename beforeenv laneshared).
 { intros id Member;destruct(Classify id Member)as[[Result[Scope[NotShared LaneResult]]]|[[Outside[LaneOutside Same]]|[Fixed[Scope NotBefore]]]].
   - rewrite(SegmentFresh id Result).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ LaneShared(rename id)NotShared).
     symmetry;apply LaneFresh;exact LaneResult.
   - rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ BeforeRun id
      ltac:(intro Inside;apply Outside;unfold runtime_prefix_result_ids;rewrite flat_map_app;apply in_or_app;right;exact Inside)).
     rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ SharedRun id
      ltac:(intro Inside;apply Outside;unfold runtime_prefix_result_ids;rewrite flat_map_app;apply in_or_app;left;exact Inside)).
     rewrite Same;symmetry;apply(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ LaneShared);exact LaneOutside.
   - rewrite Fixed;rewrite(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ BeforeRun id NotBefore);apply SharedAgree;exact Scope. }
 destruct(warp_fold_renamed_prefix(fun id=>In id support)rename segment lane_segment beforeenv laneshared memory f2 f3 segmentenv memory
  (fuel'-List.length shared)Context Injective Renamed ComponentAgree SegmentRun ltac:(lia))as[lanesegment[LaneSegment SegmentAgree]].
 assert(LaneRun:eval_instruction_prefix fuel' iw cfg context(shared++lane_segment)lane memory=
  Returned(fuel'-List.length shared-List.length lane_segment,(lanesegment,memory))).
 { rewrite instruction_prefix_append,LaneShared;cbn[bind_execution];exact LaneSegment. }
 assert(YieldValues:lookup_bindings lanesegment lane_yields=Returned(warp_fold_project values positions)).
 { rewrite LaneYields.
   rewrite(scoped_lookup_bindings _ _ _ _ _ SegmentAgree)
    by(apply Forall_forall;intros id Member;apply in_map_iff in Member as[position[<- Inside]];
       rewrite Forall_forall in Supported;apply Supported;exact Inside).
   assert(Kept:environments_agree_on(map(fun position=>nth position yields 0)positions)segmentenv local).
   { intros id Member;apply in_map_iff in Member as[position[<- Inside]].
     symmetry;apply(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ AfterRun).
     intro Changed;rewrite Forall_forall in Defined;specialize(Defined position Inside).
     pose proof(AfterFresh _ Changed)as Unbound.
     exact(warp_fold_prefix_bound _ _ _ _ _ _ _ SegmentStraight SegmentRun _ Defined Unbound). }
   rewrite(readset_lookup_bindings _ _ _ Kept).
   apply warp_fold_lookup_positions;[exact Lookup|rewrite YieldLength;exact Bounds]. }
 rewrite region_prefix_execution,LaneRun;cbn[bind_execution].
 replace(fuel'-List.length shared-List.length lane_segment)%nat with(S(fuel'-List.length shared-List.length lane_segment-1))by lia.
 apply warp_fold_yield_run;[exact Context|exact YieldValues|].
 rewrite Types in Typed;eapply warp_fold_project_typed;[exact Typed|exact Bounds].
Qed.
End Execution.
