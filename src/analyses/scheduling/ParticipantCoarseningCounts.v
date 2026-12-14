(** Finite participant groups reuse the checked interleaved-coordinate laws. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses Require Import coalesce.CoalescedBlockLayout.
Open Scope Z_scope.
Definition coarsened_virtual_thread factor physical member:=coalesced_word factor member physical.
Definition participant_coarsening_countsb old_threads factor:=
 (1<?factor)&&(0<?old_threads)&&(old_threads mod factor=?0).
Lemma participant_coarsening_counts_spec:forall old_threads factor,
 participant_coarsening_countsb old_threads factor=true<->
 1<factor/\0<old_threads/\old_threads mod factor=0.
Proof.
 intros;unfold participant_coarsening_countsb;rewrite !Bool.andb_true_iff,!Z.ltb_lt,Z.eqb_eq;tauto.
Qed.
Theorem coarsened_thread_member_inverse:forall factor physical member,
 0<factor->0<=member<factor->
 coarsened_virtual_thread factor physical member/factor=physical/\
 coarsened_virtual_thread factor physical member mod factor=member.
Proof. intros;eapply coalesced_word_coordinates;eassumption. Qed.
Theorem coarsened_thread_members_injective:forall factor first first_member second second_member,
 0<factor->0<=first_member<factor->0<=second_member<factor->
 coarsened_virtual_thread factor first first_member=coarsened_virtual_thread factor second second_member->
 first=second/\first_member=second_member.
Proof.
 intros;destruct(coalesced_words_injective factor first_member first second_member second H H0 H1 H2);auto.
Qed.
Theorem coarsened_virtual_thread_range:forall factor physical_count physical member,
 0<factor->0<=physical<physical_count->0<=member<factor->
 0<=coarsened_virtual_thread factor physical member<physical_count*factor.
Proof. intros;eapply coalesced_word_in_range;eassumption. Qed.
Theorem coarsened_virtual_thread_coverage:forall factor physical_count virtual,
 0<factor->0<=virtual<physical_count*factor->
 exists physical member,0<=physical<physical_count/\0<=member<factor/\
 virtual=coarsened_virtual_thread factor physical member.
Proof.
 intros factor physical_count virtual Positive Range.
 pose proof(Z.div_mod virtual factor ltac:(lia))as Equation.
 pose proof(Z.mod_pos_bound virtual factor Positive)as Member.
 assert(Nonnegative:0<=virtual/factor)by(apply Z.div_pos;lia).
 exists(virtual/factor),(virtual mod factor);unfold coarsened_virtual_thread,coalesced_word;repeat split;nia.
Qed.
Theorem coarsened_count_positive_and_exact:forall old_threads factor,
 participant_coarsening_countsb old_threads factor=true->
 0<old_threads/factor<=old_threads/\old_threads=(old_threads/factor)*factor.
Proof.
 intros old_threads factor Checked;apply participant_coarsening_counts_spec in Checked as[Factor[Old Divides]].
 pose proof(Z.div_mod old_threads factor ltac:(lia))as Equation.
 assert(Nonnegative:0<=old_threads/factor)by(apply Z.div_pos;lia).
 rewrite Divides in Equation;split;nia.
Qed.
Record checked_participant_coarsening_counts old_threads factor:={
 coarsened_physical_threads:Z;
 coarsened_factor_positive:1<factor;
 coarsened_physical_count_positive:0<coarsened_physical_threads;
 coarsened_physical_count_bound:coarsened_physical_threads<=old_threads;
 coarsened_full_virtual_count:old_threads=coarsened_physical_threads*factor
}.
Definition certify_participant_coarsening_counts old_threads factor:
 option(checked_participant_coarsening_counts old_threads factor).
Proof.
 destruct(participant_coarsening_countsb old_threads factor)eqn:Checked;[|exact None].
 refine(Some{|coarsened_physical_threads:=old_threads/factor|}).
 - exact(proj1(proj1(participant_coarsening_counts_spec _ _)Checked)).
 - exact(proj1(proj1(coarsened_count_positive_and_exact _ _ Checked))).
 - exact(proj2(proj1(coarsened_count_positive_and_exact _ _ Checked))).
 - exact(proj2(coarsened_count_positive_and_exact _ _ Checked)).
Defined.

Theorem coarsened_members_share_reduction_lane:forall factor groups physical member,
 1<factor->0<groups->groups mod factor=0->0<=physical->0<=member<factor->
 coarsened_virtual_thread factor physical member/groups=physical/(groups/factor)/\
 coarsened_virtual_thread factor physical member mod groups=
 (physical mod(groups/factor))*factor+member.
Proof.
 intros factor groups physical member Factor Groups Divides Physical Member.
 assert(Checked:participant_coarsening_countsb groups factor=true).
 { apply participant_coarsening_counts_spec;auto. }
 destruct(coarsened_count_positive_and_exact _ _ Checked)as[Count Exact].
 set(width:=groups/factor)in *.
 pose proof(Z.mod_pos_bound physical width(proj1 Count))as Slot.
 pose proof(Z.div_mod physical width ltac:(lia))as Equation.
 set(quotient:=physical/width)in *;set(slot:=physical mod width)in *.
 pose proof(coalesced_word_in_range factor width member slot ltac:(lia)Member Slot)as Range.
 rewrite<-Exact in Range.
 eapply coalesced_quotient_remainder_unique;[exact Groups|exact Range|].
 unfold coarsened_virtual_thread,coalesced_word;rewrite Exact,Equation;ring.
Qed.
