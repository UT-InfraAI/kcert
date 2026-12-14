(** Whole-pool updates for finite logical-member groups. A cell relation can
    track its active cursor and retained source setup independently of peers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence collective.CollectivePoolExecution collective.CollectiveThreadExecution.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_cell_members factor(pool:list barrier_thread)index:=
 map(fun member=>nth_error pool(coarsened_source_index factor index member))(seq 0(Z.to_nat factor)).

Theorem coarsened_cell_members_length:forall factor pool index,
 length(coarsened_cell_members factor pool index)=Z.to_nat factor.
Proof. intros;unfold coarsened_cell_members;rewrite length_map,length_seq;reflexivity. Qed.

Theorem coarsened_cell_member_lookup:forall factor pool index member,
 (member<Z.to_nat factor)%nat ->nth_error(coarsened_cell_members factor pool index)member=
 Some(nth_error pool(coarsened_source_index factor index member)).
Proof.
 intros factor pool index member Member;unfold coarsened_cell_members;
 rewrite nth_error_map,coalesced_sequence_lookup by exact Member;reflexivity.
Qed.

Theorem coarsened_cell_other_update:forall factor pool index member next other,
 0<factor ->(member<Z.to_nat factor)%nat ->other<>index ->
 coarsened_cell_members factor(replace_collective(coarsened_source_index factor index member)next pool)other=
 coarsened_cell_members factor pool other.
Proof.
 intros factor pool index member next other Factor Member Different;unfold coarsened_cell_members.
 apply map_ext_in;intros slot Inside;apply in_seq in Inside;cbn in Inside.
 apply replace_collective_frame.
 eapply coarsened_source_indices_distinct;[exact Factor|lia|exact Member|exact Different].
Qed.

Theorem coarsened_cell_members_map:forall factor pool index transform,
 coarsened_cell_members factor(map transform pool)index=
 map(option_map transform)(coarsened_cell_members factor pool index).
Proof.
 intros;unfold coarsened_cell_members;rewrite map_map;apply map_ext;intro member;apply nth_error_map.
Qed.

Section Pools.
Variable limits:launch_limits.
Variable factor:Z.
Variable original:launch_shape.
Variable pair:nat->list(option barrier_thread)->barrier_thread->Prop.
Hypothesis Checked:checked_coarsened_launch limits factor original.

Record coarsened_grouped_pools old_pool new_pool:Prop:={
 cgp_source_order:coalesced_pool_order original old_pool;
 cgp_target_order:coalesced_pool_order(coarsened_launch factor original)new_pool;
 cgp_cells:forall index thread,nth_error new_pool index=Some thread ->
 pair index(coarsened_cell_members factor old_pool index)thread
}.

Theorem coarsened_grouped_lookup:forall old_pool new_pool index physical member,
 coarsened_grouped_pools old_pool new_pool ->nth_error new_pool index=Some physical ->(member<Z.to_nat factor)%nat ->
 exists virtual,nth_error(coarsened_cell_members factor old_pool index)member=Some(Some virtual) /\
 nth_error old_pool(coarsened_source_index factor index member)=Some virtual /\
 thread_context(collective_thread virtual)=coarsened_virtual_context factor original(thread_context(collective_thread physical))(Z.of_nat member).
Proof.
 intros old_pool new_pool index physical member Related Physical Member.
 destruct(coarsened_pool_member_lookup _ _ _ _ _ _ _ _ Checked(cgp_source_order _ _ Related)
 (cgp_target_order _ _ Related)Physical Member)as[virtual[Virtual Context]].
 exists virtual;split;[rewrite coarsened_cell_member_lookup by exact Member;rewrite Virtual;reflexivity|auto].
Qed.

Theorem coarsened_grouped_target_update:forall old_pool new_pool index before after,
 coarsened_grouped_pools old_pool new_pool ->nth_error new_pool index=Some before ->
 thread_context(collective_thread after)=thread_context(collective_thread before) ->
 pair index(coarsened_cell_members factor old_pool index)after ->
 coarsened_grouped_pools old_pool(replace_collective index after new_pool).
Proof.
 intros old_pool new_pool index before after Related Selected Context Updated;constructor.
 - exact(cgp_source_order _ _ Related).
 - eapply coalesced_pool_order_replace;[exact(cgp_target_order _ _ Related)|exact Selected|exact Context].
 - intros position thread Found;destruct(nth_error_replace_cases _ _ _ _ _ Found)as[[Same Changed]|[Different Previous]].
   + subst position thread;exact Updated.
   + exact(cgp_cells _ _ Related _ _ Previous).
Qed.

Theorem coarsened_grouped_source_update:forall old_pool new_pool index member old after physical,
 coarsened_grouped_pools old_pool new_pool ->nth_error old_pool(coarsened_source_index factor index member)=Some old ->
 nth_error new_pool index=Some physical ->(member<Z.to_nat factor)%nat ->
 thread_context(collective_thread after)=thread_context(collective_thread old) ->
 pair index(coarsened_cell_members factor(replace_collective(coarsened_source_index factor index member)after old_pool)index)physical ->
 coarsened_grouped_pools(replace_collective(coarsened_source_index factor index member)after old_pool)new_pool.
Proof.
 intros old_pool new_pool index member old after physical Related Old Physical Member Context Updated;constructor.
 - eapply coalesced_pool_order_replace;[exact(cgp_source_order _ _ Related)|exact Old|exact Context].
 - exact(cgp_target_order _ _ Related).
 - intros position thread Found;destruct(Nat.eq_dec position index)as[Same|Different].
   + subst position;rewrite Physical in Found;inversion Found;subst thread;exact Updated.
   + rewrite coarsened_cell_other_update;[exact(cgp_cells _ _ Related _ _ Found)| |exact Member|exact Different].
     destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]];lia.
Qed.

Theorem coarsened_grouped_paired_update:forall old_pool new_pool index member old before old_after after,
 coarsened_grouped_pools old_pool new_pool ->nth_error old_pool(coarsened_source_index factor index member)=Some old ->
 nth_error new_pool index=Some before ->(member<Z.to_nat factor)%nat ->
 thread_context(collective_thread old_after)=thread_context(collective_thread old) ->
 thread_context(collective_thread after)=thread_context(collective_thread before) ->
 pair index(coarsened_cell_members factor(replace_collective(coarsened_source_index factor index member)old_after old_pool)index)after ->
 coarsened_grouped_pools(replace_collective(coarsened_source_index factor index member)old_after old_pool)
 (replace_collective index after new_pool).
Proof.
 intros old_pool new_pool index member old before old_after after Related Old New Member OldContext NewContext Updated;constructor.
 - eapply coalesced_pool_order_replace;[exact(cgp_source_order _ _ Related)|exact Old|exact OldContext].
 - eapply coalesced_pool_order_replace;[exact(cgp_target_order _ _ Related)|exact New|exact NewContext].
 - intros position thread Found;destruct(nth_error_replace_cases _ _ _ _ _ Found)as[[Same Changed]|[Different Previous]].
   + subst position thread;exact Updated.
   + rewrite coarsened_cell_other_update;[exact(cgp_cells _ _ Related _ _ Previous)| |exact Member|exact Different].
     destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]];lia.
Qed.

Theorem coarsened_grouped_map:forall old_pool new_pool old_transform new_transform,
 coarsened_grouped_pools old_pool new_pool ->
 (forall thread,thread_context(collective_thread(old_transform thread))=thread_context(collective_thread thread)) ->
 (forall thread,thread_context(collective_thread(new_transform thread))=thread_context(collective_thread thread)) ->
 (forall index thread,nth_error new_pool index=Some thread ->pair index(coarsened_cell_members factor old_pool index)thread ->
 pair index(map(option_map old_transform)(coarsened_cell_members factor old_pool index))(new_transform thread)) ->
 coarsened_grouped_pools(map old_transform old_pool)(map new_transform new_pool).
Proof.
 intros old_pool new_pool old_transform new_transform Related OldContext NewContext Update;constructor.
 - eapply coalesced_pool_order_map;[exact(cgp_source_order _ _ Related)|exact OldContext].
 - eapply coalesced_pool_order_map;[exact(cgp_target_order _ _ Related)|exact NewContext].
 - intros index thread Found;rewrite nth_error_map in Found.
   destruct(nth_error new_pool index)as[before|]eqn:Previous;cbn in Found;[|discriminate];inversion Found;subst thread.
   rewrite coarsened_cell_members_map;apply Update;[exact Previous|exact(cgp_cells _ _ Related _ _ Previous)].
Qed.
End Pools.
