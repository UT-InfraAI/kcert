(** Semantic owner/declaration keys define slices independently of allocator numbering. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.machine Require Import StaticScratch StaticAttributions.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout coalesce.CoalescedMemoryRelation.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_instance_id instance:=scratch_identity(instance_reservation instance).
Definition coalesced_instance_relation groups source parent slot:=
 instance_declaration source=instance_declaration parent /\0<=slot<groups /\
 exists old_block new_block,
 scratch_owner_id(instance_reservation source)=BlockScratch old_block /\
 scratch_owner_id(instance_reservation parent)=BlockScratch new_block /\
 Z.of_N old_block=Z.of_N new_block*groups+slot.
Record coalesced_owned_pair:={pair_source:attribution_instance;pair_parent:attribution_instance;pair_slot:Z}.
Definition coalesced_pair_key pair:coalesced_memory_key:=
 {|slice_source:=coalesced_instance_id(pair_source pair);slice_parent:=coalesced_instance_id(pair_parent pair);slice_slot:=pair_slot pair|}.
Lemma coalesced_projection_unique:forall(A B:Type)(f:A->B)values,
 NoDup(map f values)->forall first second,In first values->In second values->f first=f second->first=second.
Proof.
 intros A B f values;induction values as[|head rest IH];intros Unique first second First Second Equal;[contradiction|].
 inversion Unique as[|mapped tail Absent Rest];subst mapped tail.
 destruct First as[SameFirst|First],Second as[SameSecond|Second].
 - congruence.
 - subst first;exfalso;apply Absent;rewrite Equal;apply in_map;exact Second.
 - subst second;exfalso;apply Absent;rewrite <-Equal;apply in_map;exact First.
 - eapply IH;eassumption.
Qed.
Theorem coalesced_pair_same_source:forall groups source first first_slot second second_slot,
 0<groups->coalesced_instance_relation groups source first first_slot->
 coalesced_instance_relation groups source second second_slot->
 instance_key first=instance_key second /\first_slot=second_slot.
Proof.
 intros groups source first first_slot second second_slot Groups
 [DeclA[SlotA[old_a[new_a[SourceA[ParentA CoordinatesA]]]]]]
 [DeclB[SlotB[old_b[new_b[SourceB[ParentB CoordinatesB]]]]]].
 assert(Old:old_a=old_b)by congruence;subst old_b.
 destruct(coalesced_quotient_remainder_unique(Z.of_N old_a)groups(Z.of_N new_a)first_slot Groups SlotA CoordinatesA)as[A B].
 destruct(coalesced_quotient_remainder_unique(Z.of_N old_a)groups(Z.of_N new_b)second_slot Groups SlotB CoordinatesB)as[C D].
 assert(New:new_a=new_b)by(apply N2Z.inj;congruence).
 split;[|congruence];unfold instance_key;rewrite ParentA,ParentB;cbn[scratch_domain];rewrite New;f_equal;congruence.
Qed.
Theorem coalesced_pair_same_parent:forall groups parent first second slot,
 coalesced_instance_relation groups first parent slot->coalesced_instance_relation groups second parent slot->
 instance_key first=instance_key second.
Proof.
 intros groups parent first second slot
 [DeclA[SlotA[old_a[new_a[SourceA[ParentA CoordinatesA]]]]]]
 [DeclB[SlotB[old_b[new_b[SourceB[ParentB CoordinatesB]]]]]].
 assert(New:new_a=new_b)by congruence;subst new_b.
 assert(Old:old_a=old_b)by(apply N2Z.inj;lia).
 unfold instance_key;rewrite SourceA,SourceB;cbn[scratch_domain];rewrite Old;f_equal;congruence.
Qed.
Definition coalesced_pair_valid groups sources parents pair:=
 In(pair_source pair)sources /\In(pair_parent pair)parents /\
 coalesced_instance_relation groups(pair_source pair)(pair_parent pair)(pair_slot pair).
Theorem coalesced_pairs_memory_layout:forall groups callers sources parents pairs,
 0<groups->NoDup(map coalesced_instance_id sources)->NoDup(map instance_key sources)->
 NoDup(map coalesced_instance_id parents)->NoDup(map instance_key parents)->
 Forall(coalesced_pair_valid groups sources parents)pairs->
 (forall instance id,In instance sources->In id callers->coalesced_instance_id instance<>id)->
 (forall instance id,In instance parents->In id callers->coalesced_instance_id instance<>id)->
 coalesced_memory_layout groups callers(map coalesced_pair_key pairs).
Proof.
 intros groups callers sources parents pairs Groups SourceIDs SourceKeys ParentIDs ParentKeys Valid SourceFresh ParentFresh.
 rewrite Forall_forall in Valid.
 constructor;[exact Groups| | | | |].
 - intros key Member;apply in_map_iff in Member as[pair[<- Member]].
   destruct(Valid pair Member)as[_[_[_[Slot _]]]];exact Slot.
 - intros first second First Second Same.
   apply in_map_iff in First as[a[<- First]];apply in_map_iff in Second as[b[<- Second]].
   destruct(Valid a First)as[SourceA[ParentA RelationA]],(Valid b Second)as[SourceB[ParentB RelationB]].
   change(coalesced_instance_id(pair_source a)=coalesced_instance_id(pair_source b))in Same.
   assert(Source:pair_source a=pair_source b).
   { eapply coalesced_projection_unique;[exact SourceIDs|exact SourceA|exact SourceB|exact Same]. }
   rewrite <-Source in RelationB.
   destruct(coalesced_pair_same_source _ _ _ _ _ _ Groups RelationA RelationB)as[Parent Slot].
   assert(Parents:pair_parent a=pair_parent b).
   { eapply coalesced_projection_unique;[exact ParentKeys|exact ParentA|exact ParentB|exact Parent]. }
   unfold coalesced_pair_key;rewrite Source,Parents,Slot;reflexivity.
 - intros first second First Second Same Slot.
   apply in_map_iff in First as[a[<- First]];apply in_map_iff in Second as[b[<- Second]].
   destruct(Valid a First)as[SourceA[ParentA RelationA]],(Valid b Second)as[SourceB[ParentB RelationB]].
   change(coalesced_instance_id(pair_parent a)=coalesced_instance_id(pair_parent b))in Same.
   change(pair_slot a=pair_slot b)in Slot.
   assert(Parent:pair_parent a=pair_parent b).
   { eapply coalesced_projection_unique;[exact ParentIDs|exact ParentA|exact ParentB|exact Same]. }
   rewrite <-Parent,<-Slot in RelationB.
   pose proof(coalesced_pair_same_parent _ _ _ _ _ RelationA RelationB)as Source.
   assert(Sources:pair_source a=pair_source b).
   { eapply coalesced_projection_unique;[exact SourceKeys|exact SourceA|exact SourceB|exact Source]. }
   change(coalesced_instance_id(pair_source a)=coalesced_instance_id(pair_source b));rewrite Sources;reflexivity.
 - intros key id Member Caller;apply in_map_iff in Member as[pair[<- Member]].
   destruct(Valid pair Member)as[Source Rest];apply SourceFresh;assumption.
 - intros key id Member Caller;apply in_map_iff in Member as[pair[<- Member]].
   destruct(Valid pair Member)as[_[Parent Rest]];apply ParentFresh;assumption.
Qed.
