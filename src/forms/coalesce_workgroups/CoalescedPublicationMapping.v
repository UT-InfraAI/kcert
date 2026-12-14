(** Legal physical publications cover the mapped logical participants. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace AccessEvents Ordering BlockCommutation.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch.
From Kcert.Analyses Require Import coalesce.CoalescedOwnerMapping.
Import ListNotations.
Definition coalesced_publication_mapping limits groups original old new:=
 publication_occurrence old=publication_occurrence new /\
 (Z.of_N(publication_block old)/groups=Z.of_N(publication_block new))%Z /\
 forall first second,coalesced_owner_mapping limits groups original first second->
 context_block first=publication_block old->
 context_block second=publication_block new /\In second(publication_participants new).
Lemma coalesced_block_owner_member:forall threads block owner,
 In owner(collective_owners threads)->context_block owner=block->
 In owner(collective_owners(block_participants block threads)).
Proof.
 intros threads block owner Member Block;unfold collective_owners,pool_owners in *;rewrite !map_map in *.
 apply in_map_iff in Member as[thread[Owner Member]];apply in_map_iff;exists thread;split;[exact Owner|].
 apply filter_In;split;[exact Member|];apply N.eqb_eq;unfold block_of_thread;rewrite Owner;exact Block.
Qed.
Lemma coalesced_complete_block_owner:forall limits shape context threads block,
 context_launch context=shape->launch_context_valid limits context->
 block_completeb shape block(collective_owners threads)=true->
 context_block(physical_access_context context)=block->
 In(physical_access_context context)(collective_owners(block_participants block threads)).
Proof.
 intros limits shape context threads block Shape Valid Complete Block.
 pose proof(proj1(proj2 Valid))as Launch;pose proof(proj2(proj2(proj2 Valid)))as Thread.
 pose proof(linearize_coordinates_bounds _ _(proj1(proj2 Launch))Thread)as Bound.
 assert(Range:(Z.of_N(context_thread(physical_access_context context))<dimensions_volume(launch_block shape))%Z).
 { unfold physical_access_context;cbn[context_thread];rewrite Z2N.id by lia;rewrite <-Shape;lia. }
 destruct(block_completeb_sound _ _ _ Complete)as[Length Members].
 specialize(Members(N.to_nat(context_thread(physical_access_context context))));rewrite N_nat_Z in Members.
 specialize(Members Range);rewrite N2Nat.id in Members.
 apply coalesced_block_owner_member;[|exact Block].
 destruct(physical_access_context context)as[b t]eqn:Owner;cbn in Block;subst b;exact Members.
Qed.
Theorem coalesced_release_publication_mapping:forall limits groups original state thread wait old,
 checked_coalesced_launch limits groups original->
 settings_shape(collective_settings state)=coalesced_launch groups original->
 block_completeb(settings_shape(collective_settings state))(block_of_thread thread)(collective_owners(collective_threads state))=true->
 publication_occurrence old=wait_occurrence wait->
 (Z.of_N(publication_block old)/groups=Z.of_N(block_of_thread thread))%Z->
 coalesced_publication_mapping limits groups original old(release_publication thread wait(collective_threads state)).
Proof.
 intros limits groups original state thread wait old Checked Shape Complete Occurrence Parent.
 split;[exact Occurrence|];split;[exact Parent|];intros first second Mapped Block.
 assert(NewBlock:context_block second=block_of_thread thread).
 { apply N2Z.inj;pose proof(coalesced_owner_mapping_block _ _ _ _ _ Checked Mapped)as Quotient;rewrite Block,Parent in Quotient;congruence. }
 split;[exact NewBlock|];cbn[release_publication publication_participants].
 destruct Mapped as[physical[PhysicalShape[Valid[First Second]]]];subst second.
 eapply coalesced_complete_block_owner;[exact PhysicalShape|exact Valid| |exact NewBlock].
 now rewrite <-Shape.
Qed.
Theorem coalesced_publication_orders_transport:forall limits groups original old new a b c d,
 coalesced_publication_mapping limits groups original old new->
 coalesced_owner_mapping limits groups original(event_owner a)(event_owner c)->
 coalesced_owner_mapping limits groups original(event_owner b)(event_owner d)->
 publication_orders old a b->publication_orders new c d.
Proof.
 intros limits groups original old new a b c d[Occurrence[Blocks Members]]First Second[ABlock[BBlock Rest]].
 destruct(Members _ _ First ABlock)as[FirstBlock FirstMember];destruct(Members _ _ Second BBlock)as[SecondBlock SecondMember].
 repeat split;assumption.
Qed.
