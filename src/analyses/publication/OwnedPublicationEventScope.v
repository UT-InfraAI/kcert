(** * Dense lane event scope from actual descriptor and publication stores. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryTotality LaunchContext AccessEvents Trace Ordering.
From Kcert.Analyses Require Import collective.BlockPhaseConflicts.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
Import ListNotations.
Lemma dense_workgroup_access_allocation : forall iw cfg owner memory view extent,
  dense_owned_word_access iw cfg owner memory view extent ->view_space view=WorkgroupSpace ->
  exists allocation,memory(view_allocation view)=Some allocation /\allocation_domain allocation=WorkgroupDomain(context_block owner).
Proof.
  intros iw cfg owner memory view extent Access Space.
  destruct(admit_descriptor_sound _ _ _ _(dense_word_descriptor _ _ _ _ _ _ Access))as [_ [actual[At[_[ActualSpace _]]]]].
  destruct(dense_word_allocation _ _ _ _ _ _ Access)as [allocation[Lookup[_[_[_[Visible _]]]]]].
  rewrite At in Lookup;inversion Lookup;subst allocation;exists actual;split;[exact At|].
  rewrite Space in ActualSpace;destruct(allocation_domain actual)as [|block|block thread];cbn [domain_space]in ActualSpace;
    try discriminate;cbn [domain_visible]in Visible;congruence.
Qed.
Theorem actual_dense_publication_event_scope : forall iw cfg owner memory view extent event lane,
  dense_owned_word_access iw cfg owner memory view extent ->view_space view=WorkgroupSpace ->
  event_valid iw cfg memory event ->event_allocation event=view_allocation view ->event_owner event=owner ->
  event_mode event=WriteAccess ->event_width event=Store32 ->event_offset event=4*lane ->
  lane=Z.of_N(context_thread owner) ->dense_lane_publication_event event.
Proof.
  intros iw cfg owner memory view extent event lane Access Space [allocation[Lookup[Domain _]]]Id Owner Mode Width Offset Lane.
  destruct(dense_workgroup_access_allocation _ _ _ _ _ _ Access Space)as [actual[Actual ActualDomain]].
  rewrite Id,Actual in Lookup;inversion Lookup;subst actual.
  unfold dense_lane_publication_event;rewrite Owner,Mode,Width,Offset,Lane;repeat split;congruence.
Qed.
Theorem other_dense_owner_separates_publication_lane : forall iw cfg owner memory view extent event,
  dense_owned_word_access iw cfg owner memory view extent ->view_space view=WorkgroupSpace ->
  event_valid iw cfg memory event ->dense_lane_publication_event event ->event_owner event<>owner ->
  event_allocation event=view_allocation view ->context_thread(event_owner event)<>context_thread owner.
Proof.
  intros iw cfg owner memory view extent event Access Space Valid [Domain _]Different Id.
  destruct(dense_workgroup_access_allocation _ _ _ _ _ _ Access Space)as [actual[Actual ActualDomain]].
  destruct Valid as [allocation[Lookup[EventDomain _]]];rewrite Id,Actual in Lookup;inversion Lookup;subst allocation.
  assert(Blocks:context_block(event_owner event)=context_block owner)by congruence.
  intros Threads;apply Different;destruct(event_owner event),owner;cbn in *;congruence.
Qed.
