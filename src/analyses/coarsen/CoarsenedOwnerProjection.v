(** Logical access owners project to their checked coarsened physical owners. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier.
From Kcert.Analyses Require Import coarsen.CoarsenedLaunch scheduling.ParticipantCoarseningCounts coarsen.CoarsenedPoolCorrespondence coalesce.CoalescedPoolCorrespondence coarsen.CoarsenedCursorFrontier.
Open Scope Z_scope.

Definition coarsened_owner factor(owner:access_context):access_context:={|
 context_block:=context_block owner;context_thread:=Z.to_N(Z.of_N(context_thread owner)/factor)|}.
Theorem coarsened_owner_block:forall factor owner,context_block(coarsened_owner factor owner)=context_block owner.
Proof. reflexivity. Qed.

Lemma one_dimensional_owner_thread:forall context,
 dim_y(context_thread_coordinates context)=0 ->dim_z(context_thread_coordinates context)=0 ->
 context_thread(physical_access_context context)=Z.to_N(dim_x(context_thread_coordinates context)).
Proof.
 intros context Y Z;unfold physical_access_context;cbn[context_thread];unfold linearize_coordinates;rewrite Y,Z;f_equal;ring.
Qed.

Theorem coarsened_virtual_owner_projected:forall limits factor original physical member,
 checked_coarsened_launch limits factor original ->context_launch physical=coarsened_launch factor original ->
 launch_context_valid limits physical ->0<=member<factor ->
 coarsened_owner factor(physical_access_context(coarsened_virtual_context factor original physical member))=physical_access_context physical.
Proof.
 intros limits factor original physical member Checked Shape Valid Member.
 destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor[Count[Y[Z New]]]]]].
 destruct Valid as[_[_[Block[Tx[Ty Tz]]]]].
 rewrite Shape in Tx,Ty,Tz;cbn[coarsened_launch launch_block dim_x dim_y dim_z]in Tx,Ty,Tz.
 assert(Py:dim_y(context_thread_coordinates physical)=0)by lia.
 assert(Pz:dim_z(context_thread_coordinates physical)=0)by lia.
 apply(proj1(owner_eqb_spec _ _));unfold owner_eqb;apply Bool.andb_true_iff;split;apply N.eqb_eq.
 - apply coarsened_virtual_context_keeps_block_owner;exact Shape.
 - change(Z.to_N(Z.of_N(context_thread(physical_access_context(coarsened_virtual_context factor original physical member)))/factor)=
 context_thread(physical_access_context physical)).
   rewrite(one_dimensional_owner_thread physical Py Pz).
   rewrite(one_dimensional_owner_thread(coarsened_virtual_context factor original physical member)Py Pz).
   cbn[coarsened_virtual_context context_thread_coordinates dim_x].
   rewrite Z2N.id by(unfold coarsened_virtual_thread,CoalescedBlockLayout.coalesced_word;nia).
   rewrite(proj1(coarsened_thread_member_inverse factor(dim_x(context_thread_coordinates physical))member ltac:(lia)Member));reflexivity.
Qed.

Theorem coarsened_publication_owners_covered:forall limits factor original old_pool new_pool block owner,
 checked_coarsened_launch limits factor original ->
 coalesced_pool_order original old_pool ->coalesced_pool_order(coarsened_launch factor original)new_pool ->
 In owner(collective_owners(block_participants block old_pool)) ->
 In(coarsened_owner factor owner)(collective_owners(block_participants block new_pool)).
Proof.
 intros limits factor original old_pool new_pool block owner Checked OldOrder NewOrder Member.
 unfold collective_owners,pool_owners in Member;rewrite map_map in Member.
 apply in_map_iff in Member as[virtual[<- Inside]].
 unfold block_participants in Inside;apply filter_In in Inside as[Inside Block];apply N.eqb_eq in Block.
 apply In_nth_error in Inside as[position Selected].
 assert(Bound:(position<Z.to_nat(launch_participant_count original))%nat).
 { rewrite<-(coalesced_pool_order_length _ _ OldOrder);apply nth_error_Some;rewrite Selected;discriminate. }
 destruct(coarsened_source_index_coverage _ _ _ _ Checked Bound)as[index[member[Index[Range Position]]]];subst position.
 destruct(coalesced_pool_lookup_exists new_pool index ltac:(rewrite(coalesced_pool_order_length _ _ NewOrder);exact Index))as[physical Physical].
 destruct(coarsened_pool_member_lookup _ _ _ _ _ _ _ _ Checked OldOrder NewOrder Physical Range)
 as[actual[Original Context]];rewrite Selected in Original;injection Original as <-.
 pose proof(coarsened_ordered_pool_contexts _ _ _ _ Checked NewOrder)as Contexts.
 apply Forall_forall with(x:=physical)in Contexts;[|eapply nth_error_In;exact Physical].
 destruct(check_bound_launch_context_sound _ _ _ Contexts)as[Shape Valid].
 assert(RangeZ:0<=Z.of_nat member<factor).
 { destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor Rest]]].
   apply Nat2Z.inj_lt in Range;rewrite Z2Nat.id in Range by lia;lia. }
 rewrite Context.
 rewrite(coarsened_virtual_owner_projected limits factor original(thread_context(collective_thread physical))(Z.of_nat member)Checked Shape Valid RangeZ).
 unfold collective_owners,pool_owners;rewrite map_map;apply in_map_iff;exists physical;split;[reflexivity|].
 unfold block_participants;apply filter_In;split;[eapply nth_error_In;exact Physical|].
 apply N.eqb_eq;unfold block_of_thread in Block|-*.
 rewrite Context,coarsened_virtual_context_keeps_block_owner in Block by exact Shape;exact Block.
Qed.
