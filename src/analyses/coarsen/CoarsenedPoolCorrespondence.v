(** Ordinal groups in actual complete-launch pools. Each active physical
    participant selects one distinct logical member of the admitted source. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch scheduling.ParticipantCoarseningCounts coalesce.CoalescedBlockLayout coalesce.CoalescedPoolCorrespondence.
Import ListNotations.
Open Scope Z_scope.

Definition coarsened_source_index factor index member := (Z.to_nat factor*index+member)%nat.

Theorem coarsened_source_indices_distinct:forall factor first first_member second second_member,
 0<factor ->(first_member<Z.to_nat factor)%nat ->(second_member<Z.to_nat factor)%nat ->first<>second ->
 coarsened_source_index factor first first_member<>coarsened_source_index factor second second_member.
Proof. intros factor first first_member second second_member Factor First Second Different;unfold coarsened_source_index;nia. Qed.

Theorem coarsened_source_index_coordinates:forall factor index member,
 0<factor ->(member<Z.to_nat factor)%nat ->
 (coarsened_source_index factor index member/Z.to_nat factor=index)%nat /\
 (coarsened_source_index factor index member mod Z.to_nat factor=member)%nat.
Proof.
 intros factor index member Factor Member;unfold coarsened_source_index.
 replace(Z.to_nat factor*index)%nat with(index*Z.to_nat factor)%nat by lia.
 split.
 - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact Member;lia.
 - rewrite Nat.add_comm,Nat.Div0.mod_add by lia;apply Nat.mod_small;exact Member.
Qed.

Theorem coarsened_launch_population:forall limits factor original,
 checked_coarsened_launch limits factor original ->
 launch_participant_count original=factor*launch_participant_count(coarsened_launch factor original).
Proof.
 intros limits factor original Checked.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 unfold launch_participant_count,dimensions_volume;cbn[coarsened_launch launch_grid launch_block dim_x dim_y dim_z].
 rewrite Y,Z;change(dim_x(launch_block original)=dim_x(launch_block original)/factor*factor)in Count.
 nia.
Qed.

Theorem coarsened_source_index_bound:forall limits factor original index member,
 checked_coarsened_launch limits factor original ->
 (index<Z.to_nat(launch_participant_count(coarsened_launch factor original)))%nat ->
 (member<Z.to_nat factor)%nat ->(coarsened_source_index factor index member<Z.to_nat(launch_participant_count original))%nat.
Proof.
 intros limits factor original index member Checked Index Member.
 pose proof(coarsened_launch_population _ _ _ Checked)as Count.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor Rest]]].
 unfold coarsened_source_index;rewrite Count,Z2Nat.inj_mul;nia.
Qed.

Theorem coarsened_source_index_coverage:forall limits factor original source_index,
 checked_coarsened_launch limits factor original ->(source_index<Z.to_nat(launch_participant_count original))%nat ->
 exists index member,(index<Z.to_nat(launch_participant_count(coarsened_launch factor original)))%nat /\
 (member<Z.to_nat factor)%nat /\source_index=coarsened_source_index factor index member.
Proof.
 intros limits factor original source_index Checked Bound.
 pose proof(coarsened_launch_population _ _ _ Checked)as Count.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor Rest]]].
 rewrite Count,Z2Nat.inj_mul in Bound by nia.
 exists(source_index/Z.to_nat factor)%nat,(source_index mod Z.to_nat factor)%nat.
 split;[apply Nat.Div0.div_lt_upper_bound;nia|];split;[apply Nat.mod_upper_bound;lia|].
 unfold coarsened_source_index;pose proof(Nat.div_mod source_index(Z.to_nat factor)ltac:(lia));nia.
Qed.

Theorem coarsened_virtual_context_ordinal:forall limits factor original physical member,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 launch_context_valid limits physical ->0<=member<factor ->
 launch_context_ordinal(coarsened_virtual_context factor original physical member)=factor*launch_context_ordinal physical+member.
Proof.
 intros limits factor original physical member Checked Shape[_[_[Block[Tx[Ty Tz]]]]]Member.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 rewrite Shape in Ty,Tz;cbn[coarsened_launch launch_block dim_y dim_z]in Ty,Tz.
 assert(Py:dim_y(context_thread_coordinates physical)=0)by lia.
 assert(Pz:dim_z(context_thread_coordinates physical)=0)by lia.
 unfold launch_context_ordinal;cbn[coarsened_virtual_context context_launch context_block_coordinates context_thread_coordinates].
 rewrite Shape;unfold linearize_coordinates,dimensions_volume,coarsened_virtual_thread,coalesced_word.
 cbn[coarsened_launch launch_grid launch_block dim_x dim_y dim_z]in Count|-*.
 rewrite Py,Pz,Y,Z;nia.
Qed.

Theorem coarsened_complete_context_member:forall limits factor original index member,
 checked_coarsened_launch limits factor original ->
 (index<Z.to_nat(launch_participant_count(coarsened_launch factor original)))%nat ->(member<Z.to_nat factor)%nat ->
 launch_participant_context original(Z.of_nat(coarsened_source_index factor index member))=
 coarsened_virtual_context factor original(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))(Z.of_nat member).
Proof.
 intros limits factor original index member Checked Index Member.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 assert(Physical:launch_context_valid limits(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))).
 { eapply launch_participant_context_valid;[exact Limits|exact New|lia]. }
 pose proof(coarsened_virtual_context_valid limits factor original(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))(Z.of_nat member) Checked eq_refl Physical ltac:(lia))as Virtual.
 pose proof(coarsened_virtual_context_ordinal limits factor original(launch_participant_context(coarsened_launch factor original)(Z.of_nat index))(Z.of_nat member) Checked eq_refl Physical ltac:(lia))as Ordinal.
 rewrite launch_participant_lookup_unique in Ordinal by(destruct New as[Grid[Threads _]];assumption).
 unfold coarsened_source_index;rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia.
 rewrite<-Ordinal;exact(launch_participant_lookup_complete _ _ Virtual).
Qed.

Theorem coarsened_pool_member_lookup:forall limits factor original old_pool new_pool index member physical,
 checked_coarsened_launch limits factor original ->coalesced_pool_order original old_pool ->
 coalesced_pool_order(coarsened_launch factor original)new_pool ->nth_error new_pool index=Some physical ->
 (member<Z.to_nat factor)%nat ->
 exists virtual,nth_error old_pool(coarsened_source_index factor index member)=Some virtual /\
 thread_context(collective_thread virtual)=coarsened_virtual_context factor original(thread_context(collective_thread physical))(Z.of_nat member).
Proof.
 intros limits factor original old_pool new_pool index member physical Checked OldOrder NewOrder Selected Member.
 pose proof(coalesced_pool_order_length _ _ OldOrder)as OldLength.
 pose proof(coalesced_pool_order_length _ _ NewOrder)as NewLength.
 assert(Index:(index<Z.to_nat(launch_participant_count(coarsened_launch factor original)))%nat).
 { rewrite<-NewLength;apply nth_error_Some;rewrite Selected;discriminate. }
 destruct(coalesced_pool_lookup_exists old_pool(coarsened_source_index factor index member)
 ltac:(rewrite OldLength;eapply coarsened_source_index_bound;eassumption))as[virtual Found].
 exists virtual;split;[exact Found|].
 rewrite(coalesced_pool_order_context _ _ _ _ OldOrder Found),(coalesced_pool_order_context _ _ _ _ NewOrder Selected).
 eapply coarsened_complete_context_member;eassumption.
Qed.
