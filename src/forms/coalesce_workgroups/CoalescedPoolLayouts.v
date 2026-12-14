(** Prepared dense scratch roots and paired controls preserve layout admission. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref RankedLayout LaunchContext CompactParticipants ThreadStep Interleaving Barrier PhaseAdmission.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch coalesce.CoalescedRuntimeMemory coalesce.CoalescedPrimitiveProgress coalesce.CoalescedPoolCorrespondence coalesce.CoalescedWholePool coalesce.CoalescedThreadCoupling coalesce.CoalescedPoolProgress.
From Kcert.Forms.coalesce_workgroups Require Import CoalescedDescriptorProperties CoalescedControlLayouts.
Import ListNotations.
Lemma coalesced_dense_descriptor_injective:forall iw cfg owner memory view extent,
 dense_owned_word_access iw cfg owner memory view extent->descriptor_injective view.
Proof.
 intros iw cfg owner memory view extent Dense;apply identity_descriptor_injective.
 unfold row_major_layout;rewrite(dense_word_offset _ _ _ _ _ _ Dense),(dense_word_extents _ _ _ _ _ _ Dense),(dense_word_strides _ _ _ _ _ _ Dense).
 split;reflexivity.
Qed.
Theorem coalesced_scratch_root_layouts:forall iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory,
 coalesced_scratch_accesses iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory->
 forall id descriptor,In id roots->parent_entry id=Some(MemrefBinding descriptor)->descriptor_injective descriptor.
Proof.
 intros iw cfg old_context new_context groups physical roots source_entry parent_entry keys old_memory new_memory Access id descriptor Root Known.
 destruct(Access id Root)as(format &old_view &new_view &extent &key &Member &Slot &OldID &NewID &Old &New &OldBinding &NewBinding).
 destruct format;cbn[coalesced_word_binding]in NewBinding;rewrite NewBinding in Known;[discriminate|].
 inversion Known;subst descriptor;eapply coalesced_dense_descriptor_injective;exact New.
Qed.
Section Pool.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable setup:nat.
Variable roots:list nat.
Variable source_entries parent_entries:nat->runtime_environment.
Variable cfg:byte_memory_config.
Variable keys:list CoalescedMemoryRelation.coalesced_memory_key.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Theorem coalesced_whole_pool_layouts:forall source target,
 coalesced_whole_pool limits groups original setup roots source_entries parent_entries(collective_threads source)(collective_threads target)->
 coalesced_current_accesses limits groups original roots source_entries parent_entries cfg keys source target->
 state_layouts_valid source->state_layouts_valid target.
Proof.
 intros source target Related Access Layouts;unfold state_layouts_valid in *;apply Forall_forall;intros second Member.
 apply In_nth_error in Member as[index Second].
 destruct(coalesced_pool_source_lookup limits groups original
 (coalesced_pool_thread_pair limits groups original setup roots source_entries parent_entries)Checked _ _ _ _ Related Second)
 as[first[First Pair]].
 pose proof(Access index first second First Second)as Scratch.
 apply Forall_forall with(x:=first)in Layouts;[|eapply nth_error_In;exact First].
 change(coalesced_control_descriptor_property descriptor_injective(thread_state(collective_thread first)))in Layouts.
 change(coalesced_control_descriptor_property descriptor_injective(thread_state(collective_thread second))).
 eapply coalesced_coupled_descriptor_property;[|exact(proj1 Pair)|exact Layouts].
 eapply coalesced_scratch_root_layouts;exact Scratch.
Qed.
End Pool.
