(** Prepared owned declarations supply current dense accesses and exact entry roots. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory MemoryTotality StaticScratch StaticAttributions AttributedInvocation
 Invocation Interleaving Memref LaunchContext.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction coalesce.CoalescedAttributionLayout coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs coalesce.CoalescedMemoryRelation coalesce.CoalescedRuntimeMemory.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray correspondence.SourceOwnedScratch.
Import ListNotations.
Open Scope Z_scope.
Lemma coalesced_collected_source_pair:forall groups parents sources pairs source,
 coalesced_collect_pairs groups parents sources=Some pairs->In source sources->exists pairing,
 In pairing pairs /\coalesced_pair_instance groups parents source=Some pairing.
Proof.
 intros groups parents sources;induction sources as[|head tail IH];intros pairs source Collected Member;[contradiction|].
 cbn[coalesced_collect_pairs]in Collected.
 destruct(coalesced_pair_instance groups parents head)as[pairing|]eqn:Head;[|discriminate].
 destruct(coalesced_collect_pairs groups parents tail)as[rest|]eqn:Tail;[|discriminate];inversion Collected;subst pairs.
 destruct Member as[Same|Member].
 - subst source;exists pairing;split;[now left|exact Head].
 - destruct(IH _ _ eq_refl Member)as[item[Present Computed]];exists item;split;[now right|exact Computed].
Qed.
Lemma coalesced_instance_workgroup_lookup:forall instances declaration owner instance,
 attribution_kind_id declaration=WorkgroupAttribution->lookup_instance instances(attribution_key declaration owner)=Some instance->
 instance_declaration instance=attribution_identity declaration /\scratch_owner_id(instance_reservation instance)=BlockScratch(context_block owner).
Proof.
 intros instances declaration owner instance Kind Lookup;destruct(lookup_instance_in _ _ _ Lookup)as[Member Key].
 unfold instance_key,attribution_key,attribution_domain in Key;rewrite Kind in Key.
 injection Key as Identity Domain;split;[exact Identity|].
 destruct(scratch_owner_id(instance_reservation instance))as[block|block thread]eqn:Scratch;cbn[scratch_domain]in Domain;[|discriminate].
 injection Domain as Block;subst block;reflexivity.
Qed.
Theorem coalesced_owned_entry_word_access:forall before after declarations changed caller
 (old_plan:owned_workgroup_plan before declarations)(new_plan:owned_workgroup_plan after changed)
 (old_realization:owned_scratch_realization before declarations caller)(new_realization:owned_scratch_realization after changed caller)
 groups source_owner parent_owner old_arguments new_arguments source_entry parent_entry old_memory new_memory pairs declaration proposed,
 0<groups->settings_limits after=settings_limits before->settings_memory after=settings_memory before->
 In source_owner(owned_workgroup_owners(settings_shape before))->In parent_owner(owned_workgroup_owners(settings_shape after))->
 Z.of_N(context_block parent_owner)=Z.of_N(context_block source_owner)/groups->
 In declaration declarations->In proposed changed->coalesced_attribution_proposal groups declaration=Some proposed->
 config_alignment(settings_memory before)Store32=4->
 bind_attributions old_arguments declarations(realized_owned_instances _ _ _ old_realization)source_owner=Returned source_entry->
 bind_attributions new_arguments changed(realized_owned_instances _ _ _ new_realization)parent_owner=Returned parent_entry->
 memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ old_realization)))old_memory->
 memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ new_realization)))new_memory->
 coalesced_collect_pairs groups(realized_owned_instances _ _ _ new_realization)(realized_owned_instances _ _ _ old_realization)=Some pairs->
 exists format old_view new_view extent key,
 In key(map coalesced_pair_key pairs) /\slice_slot key=Z.of_N(context_block source_owner)mod groups /\
 view_allocation old_view=slice_source key /\view_allocation new_view=slice_parent key /\
 dense_owned_word_access(Launch.launch_index_width(settings_limits before))(settings_memory before)source_owner old_memory old_view extent /\
 dense_owned_word_access(Launch.launch_index_width(settings_limits before))(settings_memory before)parent_owner new_memory new_view(extent*groups) /\
 source_entry(attribution_identity declaration)=Some(coalesced_word_binding format old_view) /\
 parent_entry(attribution_identity declaration)=Some(coalesced_word_binding format new_view).
Proof.
 intros before after declarations changed caller old_plan new_plan old_realization new_realization groups source_owner parent_owner
 old_arguments new_arguments source_entry parent_entry old_memory new_memory pairs declaration proposed
 Groups Limits Config SourceOwner ParentOwner Quotient Declaration Proposed Proposal Alignment SourceBound ParentBound SourceExtension ParentExtension Collected.
 destruct(coalesced_attribution_layout_facts _ _ _ Proposal)as(extent & Identity & Kind & ParentKind & Width & ParentWidth & Format & Supported & Offset & ParentOffset & Extents & ParentExtents & Strides & ParentStrides).
 destruct(owned_dense_word_access_derived _ _ _ old_plan old_realization source_owner declaration extent old_memory
 SourceOwner Declaration Kind Width Offset Extents Strides Alignment SourceExtension)as[source[SourceLookup SourceAccess]].
 destruct(owned_dense_word_access_derived _ _ _ new_plan new_realization parent_owner proposed(extent*groups)new_memory
 ParentOwner Proposed ParentKind ParentWidth ParentOffset ParentExtents ParentStrides ltac:(now rewrite Config)ParentExtension)
 as[parent[ParentLookup ParentAccess]].
 rewrite Limits,Config in ParentAccess.
 destruct(coalesced_instance_workgroup_lookup _ _ _ _ Kind SourceLookup)as[SourceIdentity SourceDomain].
 destruct(coalesced_instance_workgroup_lookup _ _ _ _ ParentKind ParentLookup)as[ParentIdentity ParentDomain].
 destruct(lookup_instance_in _ _ _ SourceLookup)as[SourceMember SourceKey].
 destruct(coalesced_collected_source_pair _ _ _ _ _ Collected SourceMember)as[pairing[PairMember Pair]].
 assert(ParentKey:attribution_key proposed parent_owner=(instance_declaration source,WorkgroupDomain(Z.to_N(Z.of_N(context_block source_owner)/groups)))).
 { unfold attribution_key,attribution_domain;rewrite ParentKind,Identity,SourceIdentity,<-Quotient,N2Z.id;reflexivity. }
 assert(PairValue:pairing={|pair_source:=source;pair_parent:=parent;pair_slot:=Z.of_N(context_block source_owner)mod groups|}).
 { unfold coalesced_pair_instance,coalesced_parent_key in Pair;rewrite SourceDomain,<-ParentKey,ParentLookup in Pair;congruence. }
 subst pairing.
 assert(UniqueSource:NoDup(map attribution_identity declarations)).
 { pose proof(owned_plan_coverage _ _ old_plan)as Coverage;apply check_attribution_coverage_spec in Coverage as[[Unique Rest]More];exact Unique. }
 assert(UniqueParent:NoDup(map attribution_identity changed)).
 { pose proof(owned_plan_coverage _ _ new_plan)as Coverage;apply check_attribution_coverage_spec in Coverage as[[Unique Rest]More];exact Unique. }
 destruct(bind_attributions_exact _ _ _ _ _ UniqueSource SourceBound declaration Declaration)as[known_source[KnownSource SourceBinding]].
 rewrite SourceLookup in KnownSource;inversion KnownSource;subst known_source.
 destruct(bind_attributions_exact _ _ _ _ _ UniqueParent ParentBound proposed Proposed)as[known_parent[KnownParent ParentBinding]].
 rewrite ParentLookup in KnownParent;inversion KnownParent;subst known_parent.
 exists(attribution_format declaration),(attribution_descriptor declaration(instance_reservation source)),
 (attribution_descriptor proposed(instance_reservation parent)),extent,
 (coalesced_pair_key{|pair_source:=source;pair_parent:=parent;pair_slot:=Z.of_N(context_block source_owner)mod groups|}).
 split;[apply in_map;exact PairMember|];split;[reflexivity|];split;[reflexivity|];split;[reflexivity|];split;[exact SourceAccess|];split;[exact ParentAccess|].
 split.
 - rewrite SourceBinding;unfold attribution_binding,coalesced_word_binding;destruct(attribution_format declaration);reflexivity.
 - rewrite <-Identity,ParentBinding;unfold attribution_binding,coalesced_word_binding;rewrite Format;destruct(attribution_format declaration);reflexivity.
Qed.

From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedOwnerBlocks.
From Kcert.Analyses Require Import coalesce.CoalescedPrimitiveProgress.
Theorem coalesced_owned_root_accesses:forall before after declarations changed caller
 (old_plan:owned_workgroup_plan before declarations)(new_plan:owned_workgroup_plan after changed)
 (old_realization:owned_scratch_realization before declarations caller)(new_realization:owned_scratch_realization after changed caller)
 groups physical old_context new_context old_arguments new_arguments source_entry parent_entry old_memory new_memory pairs,
 0<groups->settings_limits after=settings_limits before->settings_memory after=settings_memory before->
 In(execution_access_context old_context)(owned_workgroup_owners(settings_shape before))->
 In(execution_access_context new_context)(owned_workgroup_owners(settings_shape after))->
 Z.of_N(context_block(execution_access_context new_context))=Z.of_N(context_block(execution_access_context old_context))/groups->
 Z.of_N(context_block(execution_access_context old_context))mod groups=Launch.dim_x(context_thread_coordinates physical)mod groups->
 Forall2(fun original proposed=>coalesced_attribution_proposal groups original=Some proposed)declarations changed->
 config_alignment(settings_memory before)Store32=4->
 bind_attributions old_arguments declarations(realized_owned_instances _ _ _ old_realization)(execution_access_context old_context)=Returned source_entry->
 bind_attributions new_arguments changed(realized_owned_instances _ _ _ new_realization)(execution_access_context new_context)=Returned parent_entry->
 memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ old_realization)))old_memory->
 memory_initialized_extension(listed_memory(invocation_entries caller(realized_owned_instances _ _ _ new_realization)))new_memory->
 coalesced_collect_pairs groups(realized_owned_instances _ _ _ new_realization)(realized_owned_instances _ _ _ old_realization)=Some pairs->
 coalesced_scratch_accesses(Launch.launch_index_width(settings_limits before))(settings_memory before)old_context new_context groups physical
 (map attribution_identity declarations)source_entry parent_entry(map coalesced_pair_key pairs)old_memory new_memory.
Proof.
 intros before after declarations changed caller old_plan new_plan old_realization new_realization groups physical old_context new_context
 old_arguments new_arguments source_entry parent_entry old_memory new_memory pairs Groups Limits Config SourceOwner ParentOwner Quotient Slot
 Declarations Alignment SourceBound ParentBound SourceExtension ParentExtension Collected view Root.
 apply in_map_iff in Root as[declaration[Identity Member]];subst view.
 destruct(coalesced_attribution_member _ _ _ _ Declarations Member)as[proposed[Present Proposal]].
 destruct(coalesced_owned_entry_word_access before after declarations changed caller old_plan new_plan old_realization new_realization
 groups(execution_access_context old_context)(execution_access_context new_context)old_arguments new_arguments source_entry parent_entry old_memory new_memory pairs declaration proposed
 Groups Limits Config SourceOwner ParentOwner Quotient Member Present Proposal Alignment SourceBound ParentBound SourceExtension ParentExtension Collected)
 as(format & old_view & new_view & extent & key & Key & Slice & OldID & NewID & OldAccess & NewAccess & SourceRoot & ParentRoot).
 exists format,old_view,new_view,extent,key;split;[exact Key|];split;[now rewrite <-Slot|];split;[exact OldID|];split;[exact NewID|];split;[exact OldAccess|];split;[exact NewAccess|auto].
Qed.
