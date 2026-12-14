(** Ordinal-indexed whole-pool correspondence and paired local updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedParticipants collective.CollectivePoolExecution collective.CollectiveThreadExecution.
Import ListNotations.
Definition coalesced_source_index groups original index:=Z.to_nat(coalesced_virtual_ordinal groups original(Z.of_nat index)).
Definition coalesced_target_index groups original index:=Z.to_nat(coalesced_physical_ordinal groups original(Z.of_nat index)).
Theorem coalesced_source_index_bound:forall limits groups original index,
 checked_coalesced_launch limits groups original->
 (index<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat->
 (coalesced_source_index groups original index<Z.to_nat(launch_participant_count original))%nat.
Proof.
 intros limits groups original index Checked Bound.
 pose proof(coalesced_virtual_ordinal_bounds limits groups original(Z.of_nat index)Checked ltac:(lia))as Range.
 unfold coalesced_source_index;lia.
Qed.
Theorem coalesced_target_index_bound:forall limits groups original index,
 checked_coalesced_launch limits groups original->(index<Z.to_nat(launch_participant_count original))%nat->
 (coalesced_target_index groups original index<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat.
Proof.
 intros limits groups original index Checked Bound.
 pose proof(coalesced_physical_ordinal_bounds limits groups original(Z.of_nat index)Checked ltac:(lia))as Range.
 unfold coalesced_target_index;lia.
Qed.
Theorem coalesced_target_source_index:forall limits groups original index,
 checked_coalesced_launch limits groups original->
 (index<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat->
 coalesced_target_index groups original(coalesced_source_index groups original index)=index.
Proof.
 intros limits groups original index Checked Bound.
 pose proof(coalesced_virtual_ordinal_bounds limits groups original(Z.of_nat index)Checked ltac:(lia))as Range.
 unfold coalesced_source_index,coalesced_target_index;rewrite Z2Nat.id by lia.
 rewrite(coalesced_physical_virtual_ordinal limits groups original(Z.of_nat index)Checked ltac:(lia));apply Nat2Z.id.
Qed.
Theorem coalesced_source_target_index:forall limits groups original index,
 checked_coalesced_launch limits groups original->(index<Z.to_nat(launch_participant_count original))%nat->
 coalesced_source_index groups original(coalesced_target_index groups original index)=index.
Proof.
 intros limits groups original index Checked Bound.
 pose proof(coalesced_physical_ordinal_bounds limits groups original(Z.of_nat index)Checked ltac:(lia))as Range.
 unfold coalesced_source_index,coalesced_target_index;rewrite Z2Nat.id by lia.
 rewrite(coalesced_virtual_physical_ordinal limits groups original(Z.of_nat index)Checked ltac:(lia));apply Nat2Z.id.
Qed.
Theorem coalesced_source_index_injective:forall limits groups original first second,
 checked_coalesced_launch limits groups original->
 (first<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat->
 (second<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat->
 coalesced_source_index groups original first=coalesced_source_index groups original second->first=second.
Proof.
 intros limits groups original first second Checked First Second Same.
 apply(f_equal(coalesced_target_index groups original))in Same.
 rewrite(coalesced_target_source_index _ _ _ _ Checked First),(coalesced_target_source_index _ _ _ _ Checked Second)in Same;exact Same.
Qed.
Definition coalesced_pool_order shape threads:=map(fun thread=>thread_context(collective_thread thread))threads=
 materialize_participants shape CompleteLaunchParticipants.
Theorem coalesced_pool_order_length:forall shape threads,
 coalesced_pool_order shape threads->List.length threads=Z.to_nat(launch_participant_count shape).
Proof.
 intros shape threads Order;apply(f_equal(@List.length launch_context))in Order;rewrite length_map,materialized_participant_count in Order;exact Order.
Qed.
Lemma coalesced_sequence_lookup:forall count start index,
 (index<count)%nat->nth_error(seq start count)index=Some(start+index)%nat.
Proof.
 induction count as[|count IH];intros start[|index]Bound;cbn;try lia;[now rewrite Nat.add_0_r|].
 rewrite IH by lia;f_equal;lia.
Qed.
Theorem coalesced_materialized_lookup:forall shape index,
 (index<Z.to_nat(launch_participant_count shape))%nat->
 nth_error(materialize_participants shape CompleteLaunchParticipants)index=Some(launch_participant_context shape(Z.of_nat index)).
Proof.
 intros shape index Bound;unfold materialize_participants;rewrite nth_error_map,coalesced_sequence_lookup by exact Bound;reflexivity.
Qed.
Theorem coalesced_pool_order_context:forall shape threads index thread,
 coalesced_pool_order shape threads->nth_error threads index=Some thread->
 thread_context(collective_thread thread)=launch_participant_context shape(Z.of_nat index).
Proof.
 intros shape threads index thread Order Lookup.
 assert(Bound:(index<List.length threads)%nat)by(apply nth_error_Some;rewrite Lookup;discriminate).
 pose proof(coalesced_pool_order_length _ _ Order)as Length.
 apply(f_equal(fun contexts=>nth_error contexts index))in Order;rewrite nth_error_map,Lookup in Order.
 change(Some(thread_context(collective_thread thread))=nth_error(materialize_participants shape CompleteLaunchParticipants)index)in Order.
 rewrite coalesced_materialized_lookup in Order by lia;congruence.
Qed.
Lemma coalesced_pool_lookup_exists:forall(threads:list barrier_thread)index,
 (index<List.length threads)%nat->exists thread,nth_error threads index=Some thread.
Proof.
 intros threads index Bound;destruct(nth_error threads index)as[thread|]eqn:Lookup;[eauto|].
 apply nth_error_None in Lookup;lia.
Qed.
Theorem coalesced_pool_order_replace:forall shape threads index old next,
 coalesced_pool_order shape threads->nth_error threads index=Some old->
 thread_context(collective_thread next)=thread_context(collective_thread old)->
 coalesced_pool_order shape(replace_collective index next threads).
Proof.
 intros shape threads index old next Order Lookup Context;unfold coalesced_pool_order in *.
 rewrite(replace_collective_contexts _ _ _ _ Lookup Context);exact Order.
Qed.
Theorem coalesced_pool_order_map:forall shape threads transform,
 coalesced_pool_order shape threads->
 (forall thread,thread_context(collective_thread(transform thread))=thread_context(collective_thread thread))->
 coalesced_pool_order shape(map transform threads).
Proof.
 intros shape threads transform Order Context;unfold coalesced_pool_order in *;rewrite map_map.
 transitivity(map(fun thread=>thread_context(collective_thread thread))threads);[apply map_ext;exact Context|exact Order].
Qed.
Section Correspondence.
Variable limits:Launch.launch_limits.
Variable groups:BinNums.Z.
Variable original:Launch.launch_shape.
Variable pair:nat->barrier_thread->barrier_thread->Prop.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Record coalesced_pools_related old_pool new_pool:Prop:={
 cpr_source_order:coalesced_pool_order original old_pool;
 cpr_target_order:coalesced_pool_order(coalesced_launch groups original)new_pool;
 cpr_pairs:forall index old new,nth_error old_pool(coalesced_source_index groups original index)=Some old->
 nth_error new_pool index=Some new->pair index old new
}.
Theorem coalesced_pool_source_lookup:forall old_pool new_pool index new,
 coalesced_pools_related old_pool new_pool->nth_error new_pool index=Some new->
 exists old,nth_error old_pool(coalesced_source_index groups original index)=Some old /\pair index old new.
Proof.
 intros old_pool new_pool index new Related Lookup.
 assert(Bound:(index<List.length new_pool)%nat)by(apply nth_error_Some;rewrite Lookup;discriminate).
 pose proof(coalesced_pool_order_length _ _(cpr_source_order _ _ Related))as OldLength.
 pose proof(coalesced_pool_order_length _ _(cpr_target_order _ _ Related))as NewLength.
 destruct(coalesced_pool_lookup_exists old_pool(coalesced_source_index groups original index)
 ltac:(rewrite OldLength;eapply coalesced_source_index_bound;[exact Checked|lia]))as[old Old].
 exists old;split;[exact Old|eapply cpr_pairs;eassumption].
Qed.
Theorem coalesced_pool_target_lookup:forall old_pool new_pool index old,
 coalesced_pools_related old_pool new_pool->nth_error old_pool index=Some old->
 exists new,nth_error new_pool(coalesced_target_index groups original index)=Some new /\pair(coalesced_target_index groups original index)old new.
Proof.
 intros old_pool new_pool index old Related Lookup.
 assert(Bound:(index<List.length old_pool)%nat)by(apply nth_error_Some;rewrite Lookup;discriminate).
 pose proof(coalesced_pool_order_length _ _(cpr_source_order _ _ Related))as OldLength.
 pose proof(coalesced_pool_order_length _ _(cpr_target_order _ _ Related))as NewLength.
 destruct(coalesced_pool_lookup_exists new_pool(coalesced_target_index groups original index)
 ltac:(rewrite NewLength;eapply coalesced_target_index_bound;[exact Checked|lia]))as[new New].
 exists new;split;[exact New|].
 eapply cpr_pairs;[exact Related| |exact New].
 rewrite(coalesced_source_target_index limits groups original index Checked ltac:(lia));exact Lookup.
Qed.
Theorem coalesced_pool_pair_context:forall old_pool new_pool index old new,
 coalesced_pools_related old_pool new_pool->nth_error old_pool(coalesced_source_index groups original index)=Some old->
 nth_error new_pool index=Some new->
 thread_context(collective_thread old)=coalesced_virtual_context groups original(thread_context(collective_thread new)).
Proof.
 intros old_pool new_pool index old new Related Old New.
 assert(Bound:(index<List.length new_pool)%nat)by(apply nth_error_Some;rewrite New;discriminate).
 pose proof(coalesced_pool_order_length _ _(cpr_target_order _ _ Related))as Length.
 rewrite(coalesced_pool_order_context _ _ _ _(cpr_source_order _ _ Related)Old),
 (coalesced_pool_order_context _ _ _ _(cpr_target_order _ _ Related)New).
 unfold coalesced_source_index;rewrite Z2Nat.id by
 (pose proof(coalesced_virtual_ordinal_bounds limits groups original(Z.of_nat index)Checked ltac:(lia));lia).
 eapply coalesced_virtual_participant;[exact Checked|lia].
Qed.
Theorem coalesced_pool_stutter_update:forall old_pool new_pool index old new after,
 coalesced_pools_related old_pool new_pool->nth_error old_pool(coalesced_source_index groups original index)=Some old->
 nth_error new_pool index=Some new->thread_context(collective_thread after)=thread_context(collective_thread new)->
 pair index old after->coalesced_pools_related old_pool(replace_collective index after new_pool).
Proof.
 intros old_pool new_pool index old new after Related Old New Context Updated.
 constructor;[exact(cpr_source_order _ _ Related)|eapply coalesced_pool_order_replace;[exact(cpr_target_order _ _ Related)|exact New|exact Context]|].
 intros position first second First Second.
 destruct(nth_error_replace_cases _ _ _ _ _ Second)as[[Same Changed]|[Different Previous]].
 - subst position second;rewrite Old in First;inversion First;subst first;exact Updated.
 - eapply cpr_pairs;eassumption.
Qed.
Theorem coalesced_pool_paired_update:forall old_pool new_pool index old new old_after new_after,
 coalesced_pools_related old_pool new_pool->nth_error old_pool(coalesced_source_index groups original index)=Some old->
 nth_error new_pool index=Some new->thread_context(collective_thread old_after)=thread_context(collective_thread old)->
 thread_context(collective_thread new_after)=thread_context(collective_thread new)->pair index old_after new_after->
 coalesced_pools_related(replace_collective(coalesced_source_index groups original index)old_after old_pool)(replace_collective index new_after new_pool).
Proof.
 intros old_pool new_pool index old new old_after new_after Related Old New OldContext NewContext Updated.
 assert(IndexBound:(index<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat).
 { rewrite <-(coalesced_pool_order_length _ _(cpr_target_order _ _ Related));apply nth_error_Some;rewrite New;discriminate. }
 constructor;[eapply coalesced_pool_order_replace;[exact(cpr_source_order _ _ Related)|exact Old|exact OldContext]|eapply coalesced_pool_order_replace;[exact(cpr_target_order _ _ Related)|exact New|exact NewContext]|].
 intros position first second First Second.
 destruct(nth_error_replace_cases _ _ _ _ _ Second)as[[Same Changed]|[Different Previous]].
 - subst position second;rewrite(replace_collective_lookup _ _ _ _ Old)in First;inversion First;subst first;exact Updated.
 - assert(PositionBound:(position<Z.to_nat(launch_participant_count(coalesced_launch groups original)))%nat).
   { rewrite <-(coalesced_pool_order_length _ _(cpr_target_order _ _ Related));apply nth_error_Some;rewrite Previous;discriminate. }
   rewrite replace_collective_frame in First.
   + eapply cpr_pairs;eassumption.
   + intro Same;apply Different;eapply coalesced_source_index_injective;eassumption.
Qed.
Theorem coalesced_pool_mapped_update:forall old_pool new_pool old_transform new_transform,
 coalesced_pools_related old_pool new_pool->
 (forall thread,thread_context(collective_thread(old_transform thread))=thread_context(collective_thread thread))->
 (forall thread,thread_context(collective_thread(new_transform thread))=thread_context(collective_thread thread))->
 (forall index old new,nth_error old_pool(coalesced_source_index groups original index)=Some old->nth_error new_pool index=Some new->
 pair index old new->pair index(old_transform old)(new_transform new))->
 coalesced_pools_related(map old_transform old_pool)(map new_transform new_pool).
Proof.
 intros old_pool new_pool old_transform new_transform Related OldContext NewContext Update.
 constructor;[eapply coalesced_pool_order_map;[exact(cpr_source_order _ _ Related)|exact OldContext]|eapply coalesced_pool_order_map;[exact(cpr_target_order _ _ Related)|exact NewContext]|].
 intros index old new Old New;rewrite nth_error_map in Old,New.
 destruct(nth_error old_pool(coalesced_source_index groups original index))as[first|]eqn:First;cbn in Old;[|discriminate];
 destruct(nth_error new_pool index)as[second|]eqn:Second;cbn in New;[|discriminate];inversion Old;inversion New;subst old new.
 eapply Update;[exact First|exact Second|eapply cpr_pairs;eassumption].
Qed.
End Correspondence.
