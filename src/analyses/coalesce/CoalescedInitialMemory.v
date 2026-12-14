(** Initial caller allocations and compiler-owned slices satisfy the memory relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence StaticScratch StaticAttributions AttributedInvocation SerialInvocation Invocation Interleaving.
From Kcert.Analyses Require Import correspondence.OwnedScratchConstruction coalesce.CoalescedLaunch coalesce.CoalescedAttributionLayout coalesce.CoalescedMemoryRelation coalesce.CoalescedWordMemory.
From Kcert.Analyses Require Import coalesce.CoalescedOwnedKeys coalesce.CoalescedOwnedPairs.
Import ListNotations.
Theorem coalesced_initialized_memory:forall source_cfg parent_cfg groups caller sources parents pairs,
 check_scratch_extension source_cfg caller(invocation_reservations sources)=true->
 check_scratch_extension parent_cfg caller(invocation_reservations parents)=true->
 Forall(coalesced_pair_valid groups sources parents)pairs->
 coalesced_memory_related groups(map entry_identity caller)(map coalesced_pair_key pairs)
 (listed_memory(invocation_entries caller sources))(listed_memory(invocation_entries caller parents)).
Proof.
 intros source_cfg parent_cfg groups caller sources parents pairs SourceChecked ParentChecked Valid.
 split.
 - intros id Member;apply in_map_iff in Member as[entry[<- Member]].
   exists(entry_allocation entry),(entry_allocation entry);split.
   + eapply checked_caller_lookup_preserved;eassumption.
   + split;[eapply checked_caller_lookup_preserved;eassumption|apply allocation_equiv_refl].
 - intros key Member;apply in_map_iff in Member as[pairing[<- Member]].
   rewrite Forall_forall in Valid;destruct(Valid pairing Member)as[SourceMember[ParentMember Relation]].
   exists(scratch_allocation(instance_reservation(pair_source pairing))),
   (scratch_allocation(instance_reservation(pair_parent pairing)));split.
   + eapply checked_scratch_lookup;[exact SourceChecked|apply in_map;exact SourceMember].
   + split;[eapply checked_scratch_lookup;[exact ParentChecked|apply in_map;exact ParentMember]|].
     intros offset;reflexivity.
Qed.
Theorem coalesced_owned_initial_correspondence:forall before after groups declarations changed
 (old_plan:owned_workgroup_plan before declarations)(new_plan:owned_workgroup_plan after changed)caller,
 checked_coalesced_launch(settings_limits before)groups(settings_shape before)->
 settings_shape after=coalesced_launch groups(settings_shape before)->
 Forall2(fun a b=>coalesced_attribution_proposal groups a=Some b)declarations changed->
 check_finite_memory(settings_memory before)caller=true->
 check_finite_memory(settings_memory after)caller=true->caller_globalsb caller=true->
 exists pairs,
 coalesced_collect_pairs groups
 (owned_workgroup_instances(settings_memory after)(settings_shape after)changed caller)
 (owned_workgroup_instances(settings_memory before)(settings_shape before)declarations caller)=Some pairs /\
 coalesced_memory_layout groups(map entry_identity caller)(map coalesced_pair_key pairs) /\
 coalesced_memory_related groups(map entry_identity caller)(map coalesced_pair_key pairs)
 (listed_memory(invocation_entries caller(owned_workgroup_instances(settings_memory before)(settings_shape before)declarations caller)))
 (listed_memory(invocation_entries caller(owned_workgroup_instances(settings_memory after)(settings_shape after)changed caller))).
Proof.
 intros before after groups declarations changed old_plan new_plan caller Checked Shape Declarations SourceFinite ParentFinite Globals.
 destruct(coalesced_owned_pairs_exist _ _ _ _ _ old_plan new_plan caller Checked Shape Declarations)as[pairs Pairs].
 pose proof(coalesced_launch_facts _ _ _ Checked)as[_[_[Groups Rest]]].
 pose proof(coalesced_collect_pairs_valid _ _ _ _ Groups Pairs)as Valid.
 pose proof(owned_workgroup_coverage_checked _ _ old_plan caller)as SourceCoverage.
 pose proof(owned_workgroup_coverage_checked _ _ new_plan caller)as ParentCoverage.
 apply check_attribution_coverage_spec in SourceCoverage as[[_[SourceKeys _]]_].
 apply check_attribution_coverage_spec in ParentCoverage as[[_[ParentKeys _]]_].
 exists pairs;split;[exact Pairs|];split.
 - apply coalesced_pairs_memory_layout with
   (sources:=owned_workgroup_instances(settings_memory before)(settings_shape before)declarations caller)
   (parents:=owned_workgroup_instances(settings_memory after)(settings_shape after)changed caller);
   try assumption;try apply owned_workgroup_instances_unique.
   + intros instance id Member Caller Same;apply(owned_workgroup_instances_fresh _ _ _ _ _ Member).
     unfold coalesced_instance_id in Same;rewrite Same;exact Caller.
   + intros instance id Member Caller Same;apply(owned_workgroup_instances_fresh _ _ _ _ _ Member).
     unfold coalesced_instance_id in Same;rewrite Same;exact Caller.
 - eapply coalesced_initialized_memory;[| |exact Valid];eapply owned_workgroup_extension_checked;eassumption.
Qed.
