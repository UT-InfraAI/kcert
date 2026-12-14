(** Canonical owner correspondence transports program and block order. *)
From Stdlib Require Import ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Trace AccessEvents.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedOwnerBlocks.
Definition coalesced_owner_mapping limits groups original old new:=exists physical,
 context_launch physical=coalesced_launch groups original /\launch_context_valid limits physical /\
 old=physical_access_context(coalesced_virtual_context groups original physical) /\new=physical_access_context physical.
Theorem coalesced_owner_mapping_block:forall limits groups original old new,
 checked_coalesced_launch limits groups original->coalesced_owner_mapping limits groups original old new->
 (Z.of_N(context_block old)/groups=Z.of_N(context_block new))%Z.
Proof.
 intros limits groups original old new Checked[physical[Shape[Valid[Old New]]]];subst old new.
 exact(proj1(coalesced_owner_block_quotient _ _ _ _ Checked Shape Valid)).
Qed.
Theorem coalesced_owner_mapping_functional:forall limits groups original old first second,
 checked_coalesced_launch limits groups original->
 coalesced_owner_mapping limits groups original old first->coalesced_owner_mapping limits groups original old second->first=second.
Proof.
 intros limits groups original old first second Checked[left[LeftShape[LeftValid[OldLeft First]]]][right[RightShape[RightValid[OldRight Second]]]].
 pose proof(coalesced_virtual_context_valid _ _ _ _ Checked LeftShape LeftValid)as LeftVirtual.
 pose proof(coalesced_virtual_context_valid _ _ _ _ Checked RightShape RightValid)as RightVirtual.
 destruct(physical_owner_coordinates_unique limits _ _ LeftVirtual RightVirtual eq_refl ltac:(congruence))as[Blocks Threads].
 assert(Virtual:coalesced_virtual_context groups original left=coalesced_virtual_context groups original right).
 { assert(Shapes:context_launch(coalesced_virtual_context groups original left)=context_launch(coalesced_virtual_context groups original right))by reflexivity.
   destruct(coalesced_virtual_context groups original left)as[a b c],(coalesced_virtual_context groups original right)as[d e f];cbn in Blocks,Threads,Shapes;subst d e f;reflexivity. }
 pose proof(coalesced_virtual_context_injective _ _ _ _ _ Checked LeftShape RightShape Virtual)as Equal;congruence.
Qed.
Theorem coalesced_access_owner_mapping:forall limits groups original physical cfg first second old_memory new_memory old new,
 context_launch physical=coalesced_launch groups original->launch_context_valid limits physical->
 thread_access(launch_index_width limits)cfg(PhysicalContext limits(coalesced_virtual_context groups original physical))first old_memory=Returned(Some old)->
 thread_access(launch_index_width limits)cfg(PhysicalContext limits physical)second new_memory=Returned(Some new)->
 coalesced_owner_mapping limits groups original(event_owner old)(event_owner new).
Proof.
 intros limits groups original physical cfg first second old_memory new_memory old new Shape Valid Old New.
 destruct(thread_access_valid _ _ _ _ _ _ Old)as[_ OldOwner];destruct(thread_access_valid _ _ _ _ _ _ New)as[_ NewOwner].
 exists physical;split;[exact Shape|];split;[exact Valid|];split;[exact OldOwner|exact NewOwner].
Qed.
