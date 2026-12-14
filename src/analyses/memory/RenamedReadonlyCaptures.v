(** Captured scalars can enter two fresh independent SSA lanes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment vector.VectorScalarRenaming readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames fusion.FusedStaticLoop execution.ScopedReadonlyLoopFusion execution.TerminalValueLoopExecution.
Import ListNotations.
Theorem renamed_runtime_values:forall ids bound rename first second values local,
 vector_renaming_injective bound rename->vector_renamed_environment bound rename first second->
 identities_below bound ids->bind_runtime_values first ids values=Returned local->
 exists after,bind_runtime_values second(map rename ids)values=Returned after/\
 vector_renamed_environment bound rename local after.
Proof.
 induction ids as[|id rest IH];intros bound rename first second[|value values]local Injective Agreement Ids Bind;
 cbn[bind_runtime_values]in Bind;try discriminate.
 - injection Bind as <-;exists second;auto.
 - inversion Ids as[|head tail Head Tail];subst.
   destruct(bind_fresh first id value)as[middle|reason| |reason|reason]eqn:HeadBind;
   cbn[bind_execution]in Bind;try discriminate.
   destruct(vector_renamed_bind_fresh _ _ _ _ _ _ _ Injective Agreement Head HeadBind)as[next[Next Updated]].
   destruct(IH bound rename middle next values local Injective Updated Tail Bind)as[after[After Final]].
   exists after;split;[cbn[map bind_runtime_values];rewrite Next;cbn[bind_execution];exact After|exact Final].
Qed.
Theorem renamed_bind_keeps_other_lane:forall ids values before after bound(other:nat->nat)independent,
 bind_runtime_values before ids values=Returned after->
 (forall id,(id<bound)%nat->~In(other id)ids)->
 vector_renamed_environment bound other independent before->vector_renamed_environment bound other independent after.
Proof.
 intros ids values before after bound other independent Bind Separate Agreement id Bound.
 rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind _ (Separate id Bound));apply Agreement;exact Bound.
Qed.
Definition fresh_above_bound bound(environment:runtime_environment):=forall id,(bound<=id)%nat->environment id=None.
Theorem fresh_lane_initial_agreement:forall bound fresh lane locals environment,
 (bound<=fresh)%nat->fresh_above_bound fresh environment->
 (forall id,In id locals->environment id=None)->
 vector_renamed_environment bound(vector_lane_rename bound fresh lane locals)environment environment.
Proof.
 intros bound fresh lane locals environment Fresh Empty Absent id Bound.
 unfold vector_lane_rename;destruct(existsb(Nat.eqb id)locals)eqn:Local.
 - apply existsb_exists in Local as[other[Member Equal]];apply Nat.eqb_eq in Equal;subst other.
   rewrite(Absent _ Member),Empty;[reflexivity|lia].
 - reflexivity.
Qed.
Theorem distinct_lane_capture_names:forall bound fresh first_lane second_lane first_locals second_locals first second,
 (bound<=fresh)%nat->(first<bound)%nat->(second<bound)%nat->
 In first first_locals->first_lane<>second_lane->
 vector_lane_rename bound fresh first_lane first_locals first<>
 vector_lane_rename bound fresh second_lane second_locals second.
Proof.
 intros bound fresh first_lane second_lane first_locals second_locals first second Fresh First Second Local Different.
 rewrite vector_lane_rename_local by assumption.
 unfold vector_lane_rename;destruct(existsb(Nat.eqb second)second_locals);intro Equal;[|lia].
 destruct(Nat.lt_ge_cases first_lane second_lane);nia.
Qed.
Theorem distinct_lane_capture_list:forall bound fresh first_lane second_lane first_locals second_locals ids,
 (bound<=fresh)%nat->first_lane<>second_lane->identities_below bound ids->
 (forall id,In id ids->In id first_locals)->forall other,(other<bound)%nat->
 ~In(vector_lane_rename bound fresh second_lane second_locals other)
 (map(vector_lane_rename bound fresh first_lane first_locals)ids).
Proof.
 intros bound fresh first_lane second_lane first_locals second_locals ids Fresh Different Ids Locals other Bound Member.
 apply in_map_iff in Member as[id[Equal Member]].
 eapply distinct_lane_capture_names;[exact Fresh| |exact Bound|apply Locals;exact Member|exact Different|exact Equal].
 unfold identities_below in Ids;rewrite Forall_forall in Ids;exact(Ids id Member).
Qed.
Theorem paired_renamed_capture_bindings:
 forall bound fresh left_locals right_locals left_ids right_ids left_values right_values parent left_local right_local,
 (bound<=fresh)%nat->fresh_above_bound fresh parent->
 (forall id,In id left_locals->parent id=None)->(forall id,In id right_locals->parent id=None)->
 identities_below bound left_ids->identities_below bound right_ids->
 (forall id,In id left_ids->In id left_locals)->(forall id,In id right_ids->In id right_locals)->
 bind_runtime_values parent left_ids left_values=Returned left_local->
 bind_runtime_values parent right_ids right_values=Returned right_local->
 let left:=vector_lane_rename bound fresh 0 left_locals in
 let right:=vector_lane_rename bound fresh 1 right_locals in
 exists after,bind_runtime_values parent(map left left_ids++map right right_ids)(left_values++right_values)=Returned after/\
 vector_renamed_environment bound left left_local after/\vector_renamed_environment bound right right_local after.
Proof.
 intros bound fresh left_locals right_locals left_ids right_ids left_values right_values parent left_local right_local
 Fresh Empty LeftAbsent RightAbsent LeftIds RightIds LeftLocals RightLocals LeftBind RightBind left right.
 assert(LeftInjective:vector_renaming_injective bound left)by(apply vector_lane_rename_injective;exact Fresh).
 assert(RightInjective:vector_renaming_injective bound right)by(apply vector_lane_rename_injective;exact Fresh).
 assert(LeftInitial:vector_renamed_environment bound left parent parent)by(apply fresh_lane_initial_agreement;assumption).
 assert(RightInitial:vector_renamed_environment bound right parent parent)by(apply fresh_lane_initial_agreement;assumption).
 destruct(renamed_runtime_values left_ids bound left parent parent left_values left_local
 LeftInjective LeftInitial LeftIds LeftBind)as[middle[BoundLeft LeftUpdated]].
 assert(RightFrame:forall id,(id<bound)%nat->~In(right id)(map left left_ids)).
 { apply distinct_lane_capture_list;try assumption;discriminate. }
 pose proof(renamed_bind_keeps_other_lane _ _ _ _ _ _ _ BoundLeft RightFrame RightInitial)as RightKept.
 destruct(renamed_runtime_values right_ids bound right parent middle right_values right_local
 RightInjective RightKept RightIds RightBind)as[after[BoundRight RightUpdated]].
 assert(LeftFrame:forall id,(id<bound)%nat->~In(left id)(map right right_ids)).
 { apply distinct_lane_capture_list;try assumption;discriminate. }
 pose proof(renamed_bind_keeps_other_lane _ _ _ _ _ _ _ BoundRight LeftFrame LeftUpdated)as LeftKept.
 exists after;split;[|auto].
 assert(Length:length(map left left_ids)=length left_values).
 { rewrite length_map;symmetry;eapply lookup_bindings_length;eapply successful_runtime_results_readback;exact LeftBind. }
 rewrite(fusion_bind_runtime_values_append _ _ Length),BoundLeft;cbn[bind_execution];exact BoundRight.
Qed.
