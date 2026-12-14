(** Compact participant transport for the checked coalesced launch.
    These laws quantify over ordinals and do not enumerate thread contexts. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext CompactParticipants.
From Kcert.Analyses Require Import coalesce.CoalescedLaunch.
Open Scope Z_scope.
Definition coalesced_virtual_ordinal groups original ordinal :=
 launch_context_ordinal(coalesced_virtual_context groups original
  (launch_participant_context(coalesced_launch groups original)ordinal)).
Definition coalesced_physical_ordinal groups original ordinal :=
 launch_context_ordinal(coalesced_physical_context groups original
  (launch_participant_context original ordinal)).
Theorem coalesced_virtual_ordinal_bounds:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->
 0<=ordinal<launch_participant_count(coalesced_launch groups original)->
 0<=coalesced_virtual_ordinal groups original ordinal<launch_participant_count original.
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[_[_[_[_ New]]]]]].
 pose proof(launch_participant_context_valid limits _ ordinal Limits New Range)as Physical.
 pose proof(coalesced_virtual_context_valid limits groups original (launch_participant_context(coalesced_launch groups original)ordinal) Checked eq_refl Physical)as Virtual.
 exact(launch_participant_ordinal_bounds _ _ Virtual).
Qed.
Theorem coalesced_physical_ordinal_bounds:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->0<=ordinal<launch_participant_count original->
 0<=coalesced_physical_ordinal groups original ordinal<launch_participant_count(coalesced_launch groups original).
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[_[_[_[_ New]]]]]].
 pose proof(launch_participant_context_valid limits _ ordinal Limits Old Range)as Virtual.
 pose proof(coalesced_physical_context_valid limits groups original (launch_participant_context original ordinal) Checked eq_refl Virtual)as Physical.
 exact(launch_participant_ordinal_bounds _ _ Physical).
Qed.
Theorem coalesced_virtual_participant:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->
 0<=ordinal<launch_participant_count(coalesced_launch groups original)->
 launch_participant_context original(coalesced_virtual_ordinal groups original ordinal)=
 coalesced_virtual_context groups original(launch_participant_context(coalesced_launch groups original)ordinal).
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[_[_[_[_ New]]]]]].
 pose proof(launch_participant_context_valid limits _ ordinal Limits New Range)as Physical.
 pose proof(coalesced_virtual_context_valid limits groups original (launch_participant_context(coalesced_launch groups original)ordinal) Checked eq_refl Physical)as Virtual.
 exact(launch_participant_lookup_complete _ _ Virtual).
Qed.
Theorem coalesced_physical_participant:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->0<=ordinal<launch_participant_count original->
 launch_participant_context(coalesced_launch groups original)(coalesced_physical_ordinal groups original ordinal)=
 coalesced_physical_context groups original(launch_participant_context original ordinal).
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[_[_[_[_ New]]]]]].
 pose proof(launch_participant_context_valid limits _ ordinal Limits Old Range)as Virtual.
 pose proof(coalesced_physical_context_valid limits groups original (launch_participant_context original ordinal) Checked eq_refl Virtual)as Physical.
 exact(launch_participant_lookup_complete _ _ Physical).
Qed.
Theorem coalesced_physical_virtual_ordinal:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->
 0<=ordinal<launch_participant_count(coalesced_launch groups original)->
 coalesced_physical_ordinal groups original(coalesced_virtual_ordinal groups original ordinal)=ordinal.
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Positive[_[_[_ New]]]]]].
 unfold coalesced_physical_ordinal;rewrite(coalesced_virtual_participant _ _ _ _ Checked Range).
 rewrite coalesced_physical_virtual_context by(try exact Positive;reflexivity).
 apply launch_participant_lookup_unique;destruct New as[Grid[Block _]];assumption.
Qed.
Theorem coalesced_virtual_physical_ordinal:forall limits groups original ordinal,
 checked_coalesced_launch limits groups original ->0<=ordinal<launch_participant_count original->
 coalesced_virtual_ordinal groups original(coalesced_physical_ordinal groups original ordinal)=ordinal.
Proof.
 intros limits groups original ordinal Checked Range.
 destruct(coalesced_launch_facts _ _ _ Checked)as[Limits[Old[Positive[_[_[_ New]]]]]].
 unfold coalesced_virtual_ordinal;rewrite(coalesced_physical_participant _ _ _ _ Checked Range).
 rewrite coalesced_virtual_physical_context by(try exact Positive;reflexivity).
 apply launch_participant_lookup_unique;destruct Old as[Grid[Block _]];assumption.
Qed.
Theorem coalesced_virtual_ordinal_injective:forall limits groups original first second,
 checked_coalesced_launch limits groups original ->
 0<=first<launch_participant_count(coalesced_launch groups original)->
 0<=second<launch_participant_count(coalesced_launch groups original)->
 coalesced_virtual_ordinal groups original first=coalesced_virtual_ordinal groups original second->first=second.
Proof.
 intros limits groups original first second Checked First Second Equal.
 pose proof(coalesced_physical_virtual_ordinal _ _ _ _ Checked First)as A.
 pose proof(coalesced_physical_virtual_ordinal _ _ _ _ Checked Second)as B.
 rewrite Equal in A;congruence.
Qed.
Theorem coalesced_virtual_ordinal_complete:forall limits groups original virtual,
 checked_coalesced_launch limits groups original ->0<=virtual<launch_participant_count original->
 exists physical,0<=physical<launch_participant_count(coalesced_launch groups original) /\
 coalesced_virtual_ordinal groups original physical=virtual.
Proof.
 intros limits groups original virtual Checked Range;exists(coalesced_physical_ordinal groups original virtual).
 split;[eapply coalesced_physical_ordinal_bounds|eapply coalesced_virtual_physical_ordinal];eassumption.
Qed.
