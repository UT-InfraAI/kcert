(** A full warp advances locally, rendezvous exchanges exact register words,
    and only the selected completed leader can publish. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.reduction Require Import OrderedSubgroupTree.
Import ListNotations.
Open Scope nat_scope.
Definition ordered_lane_invariant count operation partials epoch lane entry : Prop :=
 match subgroup_control_at entry with
 | SubgroupReady stage | SubgroupWaiting stage=>stage=epoch /\ stage<count /\
   subgroup_accumulator entry=ordered_values operation partials stage lane
 | SubgroupExchanged stage received=>S stage=epoch /\ stage<count /\
   subgroup_accumulator entry=ordered_values operation partials stage lane /\
   received=ordered_values operation partials stage (subgroup_peer stage lane)
 | SubgroupDone=>epoch=count /\ subgroup_accumulator entry=ordered_values operation partials count lane
 | _=>False end.
Record ordered_invariant count operation partials leader state : Prop := {
 ordered_count_limit:count<=5;
 ordered_leader_bound:leader<32;
 ordered_epoch_bound:subgroup_epoch state<=count;
 ordered_lanes_correct:forall lane,lane<32->ordered_lane_invariant count operation partials
   (subgroup_epoch state) lane (subgroup_lanes state lane);
 ordered_publication_correct:forall value,subgroup_published state=Some value->
   value=ordered_values operation partials count leader
}.
Theorem ordered_configurationb_exact : forall count config,
 ordered_configurationb count config=true <-> count<=5 /\ config=ordered_configuration count.
Proof.
 intros;unfold ordered_configurationb.
 destruct(subgroup_configuration_eq_dec config (ordered_configuration count));
 rewrite Bool.andb_true_iff,Nat.leb_le;split;intros;intuition discriminate.
Qed.
Theorem ordered_initial_invariant : forall count operation partials leader,
 count<=5 -> leader<32 -> ordered_invariant count operation partials leader (ordered_initial count partials).
Proof.
 intros count operation partials leader Count Leader;constructor;try assumption;cbn;try lia.
 - intros lane Lane;unfold ordered_lane_invariant;cbn.
   destruct(Nat.eqb count 0)eqn:Empty.
   + apply Nat.eqb_eq in Empty;subst;cbn;auto.
   + apply Nat.eqb_neq in Empty;cbn;repeat split;try reflexivity;lia.
 - intros value Impossible;discriminate.
Qed.
Lemma ordered_invariant_update : forall count operation partials leader state lane entry,
 ordered_invariant count operation partials leader state ->
 ordered_lane_invariant count operation partials (subgroup_epoch state) lane entry ->
 ordered_invariant count operation partials leader (subgroup_with_lane state lane entry).
Proof.
 intros count operation partials leader state lane entry Inv Entry.
 destruct Inv as[Count Leader Epoch Lanes Published];constructor;cbn;try assumption.
 intros other Other;destruct(Nat.eq_dec other lane)as[Same|Different].
 - subst;rewrite subgroup_set_selected;exact Entry.
 - rewrite subgroup_set_other by exact Different;apply Lanes;exact Other.
Qed.
Theorem ordered_local_preserves_invariant : forall count operation partials leader state lane next,
 ordered_invariant count operation partials leader state ->
 ordered_local_step count operation state lane=Some next ->
 ordered_invariant count operation partials leader next.
Proof.
 intros count operation partials leader state lane next Inv Step.
 unfold ordered_local_step in Step.
 destruct(Nat.ltb lane 32)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
 pose proof(ordered_lanes_correct _ _ _ _ _ Inv lane Lane)as Old.
 unfold ordered_lane_invariant in Old.
 destruct(subgroup_control_at(subgroup_lanes state lane))eqn:Control;try discriminate.
 - destruct(_&&_)eqn:Guard;[|discriminate].
   injection Step as <-;apply ordered_invariant_update;[exact Inv|].
   cbn[ordered_lane_invariant];exact Old.
 - destruct(_&&_)eqn:Guard;[|discriminate].
   injection Step as <-;apply ordered_invariant_update;[exact Inv|].
   destruct Old as[Epoch[Stage[Value Received]]].
   destruct count as [|remaining_count];[lia|].
   cbn[ordered_lane_invariant].
   destruct(Nat.eqb stage remaining_count)eqn:Last;cbn[ordered_lane_invariant].
   + apply Nat.eqb_eq in Last;subst remaining_count;split;[lia|].
     cbn[ordered_values];rewrite Value,Received;reflexivity.
   + apply Nat.eqb_neq in Last;repeat split;try lia.
     cbn[ordered_values];rewrite Value,Received;reflexivity.
Qed.
Lemma ordered_all_waiting_control : forall state lane,
 subgroup_all_waiting state=true -> lane<32 ->
 subgroup_control_at(subgroup_lanes state lane)=SubgroupWaiting(subgroup_epoch state).
Proof.
 intros state lane All Lane;unfold subgroup_all_waiting,subgroup_members in All.
 apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
 unfold subgroup_waiting_at in All;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
 apply Nat.eqb_eq in All;subst;reflexivity.
Qed.
Lemma ordered_waiting_values : forall count operation partials leader state lane,
 ordered_invariant count operation partials leader state ->
 subgroup_all_waiting state=true -> lane<32 ->
 subgroup_accumulator(subgroup_lanes state lane)=ordered_values operation partials (subgroup_epoch state) lane.
Proof.
 intros count operation partials leader state lane Inv All Lane.
 pose proof(ordered_lanes_correct _ _ _ _ _ Inv lane Lane)as Old.
 unfold ordered_lane_invariant in Old.
 rewrite(ordered_all_waiting_control state lane All Lane)in Old;tauto.
Qed.
Theorem ordered_exchange_preserves_invariant : forall count operation partials leader state,
 ordered_invariant count operation partials leader state ->
 subgroup_epoch state<count -> subgroup_all_waiting state=true ->
 ordered_invariant count operation partials leader (subgroup_exchange state).
Proof.
 intros count operation partials leader state Inv Stage All;constructor.
 - exact(ordered_count_limit _ _ _ _ _ Inv).
 - exact(ordered_leader_bound _ _ _ _ _ Inv).
 - change(S(subgroup_epoch state)<=count);lia.
 - intros lane Lane.
   change(S(subgroup_epoch state)=S(subgroup_epoch state) /\ subgroup_epoch state<count /\
    subgroup_accumulator(subgroup_lanes state lane)=ordered_values operation partials (subgroup_epoch state) lane /\
    subgroup_accumulator(subgroup_lanes state(subgroup_peer(subgroup_epoch state)lane))=
      ordered_values operation partials (subgroup_epoch state) (subgroup_peer(subgroup_epoch state)lane)).
   repeat split;try reflexivity;try exact Stage.
   + eapply ordered_waiting_values;eauto.
   + eapply ordered_waiting_values;[exact Inv|exact All|].
     apply subgroup_peer_in_range;[pose proof(ordered_count_limit _ _ _ _ _ Inv);lia|exact Lane].
 - exact(ordered_publication_correct _ _ _ _ _ Inv).
Qed.
Lemma ordered_publish_preserves_invariant : forall count operation partials leader state,
 ordered_invariant count operation partials leader state ->
 subgroup_control_at(subgroup_lanes state leader)=SubgroupDone ->
 ordered_invariant count operation partials leader
 {|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_lanes state;
   subgroup_published:=Some(subgroup_accumulator(subgroup_lanes state leader))|}.
Proof.
 intros count operation partials leader state Inv Done;constructor;cbn.
 - exact(ordered_count_limit _ _ _ _ _ Inv).
 - exact(ordered_leader_bound _ _ _ _ _ Inv).
 - exact(ordered_epoch_bound _ _ _ _ _ Inv).
 - exact(ordered_lanes_correct _ _ _ _ _ Inv).
 - intros value Published;injection Published as <-.
   pose proof(ordered_lanes_correct _ _ _ _ _ Inv leader(ordered_leader_bound _ _ _ _ _ Inv))as Old.
   unfold ordered_lane_invariant in Old;rewrite Done in Old;tauto.
Qed.
Theorem ordered_step_preserves_invariant : forall count operation partials leader config action state next,
 ordered_invariant count operation partials leader state ->
 ordered_step count operation leader config action state=Some next ->
 ordered_invariant count operation partials leader next.
Proof.
 intros count operation partials leader config action state next Inv Step;unfold ordered_step in Step.
 destruct(ordered_configurationb count config && Nat.ltb leader 32)eqn:Config;[|discriminate].
 destruct action.
 - eapply ordered_local_preserves_invariant;eauto.
 - destruct(Nat.ltb(subgroup_epoch state)count && subgroup_all_waiting state)eqn:Ready;[|discriminate].
   apply Bool.andb_true_iff in Ready as[Stage All];apply Nat.ltb_lt in Stage.
   injection Step as <-;apply ordered_exchange_preserves_invariant;assumption.
 - destruct(subgroup_published state)eqn:Published;[discriminate|].
   destruct(subgroup_control_at(subgroup_lanes state leader))eqn:Done;try discriminate.
   injection Step as <-;apply ordered_publish_preserves_invariant;assumption.
Qed.
Theorem ordered_reachable_invariant : forall count operation partials leader config state,
 count<=5 -> leader<32 ->
 ordered_reachable count operation leader config (ordered_initial count partials) state ->
 ordered_invariant count operation partials leader state.
Proof.
 intros count operation partials leader config state Count Leader Reach.
 induction Reach;[apply ordered_initial_invariant;assumption|].
 eapply ordered_step_preserves_invariant;eauto.
Qed.
Theorem ordered_completed_publication : forall count operation partials leader config state value,
 count<=5 -> leader<32 ->
 ordered_reachable count operation leader config (ordered_initial count partials) state ->
 subgroup_published state=Some value -> value=ordered_values operation partials count leader.
Proof.
 intros;pose proof(ordered_reachable_invariant _ _ _ _ _ _ H H0 H1)as Inv.
 exact(ordered_publication_correct _ _ _ _ _ Inv value H2).
Qed.
Lemma ordered_values_evaluate_native_tree : forall layout operation input stage lane,
 ordered_values operation
 (fun physical=>ordered_word_tree_eval operation input (ordered_native_tree layout 0 physical)) stage lane=
 ordered_word_tree_eval operation input (ordered_native_tree layout stage lane).
Proof.
 intros layout operation input stage;induction stage;intro lane;cbn[ordered_values ordered_native_tree ordered_word_tree_eval];
 [reflexivity|rewrite !IHstage;reflexivity].
Qed.
Theorem ordered_actual_publication_matches_source_tree : forall layout operation input leader config state value,
 In layout ordered_layouts -> leader<ordered_output_groups layout ->
 ordered_reachable (ordered_shuffle_levels layout) operation leader config
 (ordered_initial (ordered_shuffle_levels layout)
   (fun physical=>ordered_word_tree_eval operation input (ordered_native_tree layout 0 physical))) state ->
 subgroup_published state=Some value ->
 value=ordered_word_tree_eval operation input (ordered_source_tree 5 leader 0).
Proof.
 intros layout operation input leader config state value Layout Leader Reach Published.
 assert(Count:ordered_shuffle_levels layout<=5 /\ ordered_output_groups layout<=32).
 { unfold ordered_layouts in Layout;repeat destruct Layout as[Layout|Layout];try contradiction;subst;cbn;lia. }
 assert(Leader32:leader<32)by(pose proof(proj2 Count);lia).
 rewrite(ordered_completed_publication _ _ _ _ _ _ _ (proj1 Count) Leader32 Reach Published).
 rewrite ordered_values_evaluate_native_tree,ordered_native_leader_tree by assumption;reflexivity.
Qed.
Print Assumptions ordered_actual_publication_matches_source_tree.
