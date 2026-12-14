(** * Dense word publication from the actual owned scratch realization.
    The owned producer supplies fresh checked headers. Sequential stores retain
    those headers and add initialized bytes, so subsequent stores always exist. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence MemoryTotality AccessEvents FiniteMemory
  StaticScratch StaticAttributions AttributedInvocation Interleaving.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction publication.BlockWordPublication publication.ScopedWordPublication.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Lemma descriptor_admission_single_allocation : forall iw cfg first second view a b,
  first(view_allocation view)=Some a ->second(view_allocation view)=Some b ->allocation_header a=allocation_header b ->
  admit_descriptor iw cfg first view=admit_descriptor iw cfg second view.
Proof.
  intros iw cfg first second view [ad ab az al ar aw ac][bd bb bz bl br bw bc]First Second Header.
  unfold allocation_header in Header;cbn in Header;inversion Header;subst.
  unfold admit_descriptor;rewrite First,Second;reflexivity.
Qed.
Lemma initialized_extension_preserves_known_header : forall first second id allocation,
  memory_initialized_extension first second ->first id=Some allocation ->exists actual,
  second id=Some actual /\allocation_header allocation=allocation_header actual.
Proof.
  intros first second id allocation Extension Lookup;specialize(Extension id);rewrite Lookup in Extension.
  destruct(second id)as [actual|]eqn:Actual;[exists actual;tauto|contradiction].
Qed.
Theorem owned_dense_word_publication_total : forall settings declarations caller(plan:owned_workgroup_plan settings declarations)
  (realization:owned_scratch_realization settings declarations caller) owner declaration extent memory index bits,
  In owner(owned_workgroup_owners(settings_shape settings)) ->In declaration declarations ->
  attribution_kind_id declaration=WorkgroupAttribution ->attribution_element declaration=Store32 ->
  attribution_offset declaration=0 ->attribution_extents declaration=[extent] ->attribution_strides declaration=[1] ->
  config_alignment(settings_memory settings)Store32=4 ->
  memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization)))memory ->
  0<=index<extent ->value_well_formed(launch_index_width(settings_limits settings))(Bits(Integer W32)bits) ->
  exists instance final event,
  lookup_instance(realized_owned_instances _ _ _ realization)(attribution_key declaration owner)=Some instance /\
  traced_memref_store(launch_index_width(settings_limits settings))(settings_memory settings)owner memory
    (attribution_descriptor declaration(instance_reservation instance))[Bits Index index](Bits(Integer W32)bits)=Returned(final,event) /\
  memory_initialized_extension memory final /\event_owner event=owner /\
  event_allocation event=scratch_identity(instance_reservation instance) /\event_width event=Store32 /\event_offset event=4*index /\
  initialized_word(settings_memory settings)final(scratch_identity(instance_reservation instance))(4*index)bits.
Proof.
  intros settings declarations caller plan realization owner declaration extent memory index bits Owner Declaration Kind Width Offset Extents Strides
    Alignment Extension Range Wellformed.
  destruct(owned_workgroup_declared_layout _ _ plan caller owner declaration Owner Declaration)
    as [instance[Instance[Valid Domain]]].
  rewrite <-(realized_owned_generated _ _ _ realization)in Instance.
  pose proof(lookup_instance_in _ _ _ Instance)as [Member Key].
  pose proof(checked_scratch_lookup _ _ _ _(realized_owned_extension _ _ _ realization)
    ltac:(unfold invocation_reservations;apply in_map;exact Member))as Lookup.
  change(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ realization))
    (scratch_identity(instance_reservation instance))=Some(scratch_allocation(instance_reservation instance)))in Lookup.
  destruct(initialized_extension_preserves_known_header _ _ _ _ Extension Lookup)as [actual[Actual Header]].
  assert(DescriptorChecked:admit_descriptor(launch_index_width(settings_limits settings))(settings_memory settings)memory
    (attribution_descriptor declaration(instance_reservation instance))=Returned tt).
  { destruct Valid as [_[_[_[_[_ DescriptorChecked]]]]].
    rewrite <-DescriptorChecked;apply descriptor_admission_single_allocation with
      (a:=actual)(b:=scratch_allocation(instance_reservation instance));[exact Actual| |symmetry;exact Header].
    unfold listed_memory,scratch_entry,lookup_allocation;cbn;rewrite Nat.eqb_refl;reflexivity. }
  assert(ActualFields:allocation_live actual=true /\allocation_writable actual=true /\
    domain_visible owner(allocation_domain actual) /\allocation_base actual mod 4=0).
  { pose proof(owned_workgroup_alignment_checked _ _ plan caller instance Store32
      ltac:(rewrite <-(realized_owned_generated _ _ _ realization);exact Member))as [_ Aligned].
    rewrite Alignment in Aligned.
    assert(Visible:domain_visible owner(scratch_domain(scratch_owner_id(instance_reservation instance)))).
    { rewrite Domain;unfold attribution_domain;rewrite Kind;cbn;reflexivity. }
    destruct actual as [ad ab az al ar aw ac];unfold allocation_header,scratch_allocation in Header;cbn in Header;
      inversion Header;subst;auto. }
  destruct ActualFields as [Live[Writable[Visible Base]]].
  destruct(scoped_rank_one_word_publication_total _ _ owner memory
    (attribution_descriptor declaration(instance_reservation instance))actual extent index bits DescriptorChecked Actual
    Width Offset Extents Strides Live Visible Writable Alignment Base Range Wellformed)
    as [final[event[Traced[Extended[EventOwner[Allocation[EventWidth[EventOffset Ready]]]]]]]].
  exists instance,final,event;repeat split;assumption.
Qed.
