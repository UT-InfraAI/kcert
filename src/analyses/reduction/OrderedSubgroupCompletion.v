(** Reuse the existing finite-work metric and lane-frame lemmas. The ordered
    machine uses an arbitrary total operation and a checked shuffle prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup.
From Kcert.Analyses.integer Require Import I32SubgroupExecution.
From Kcert.Analyses.reduction Require Import OrderedSubgroupExecution.
Import ListNotations.
Open Scope nat_scope.
Lemma ordered_configuration_self : forall count,count<=5 ->
 ordered_configurationb count (ordered_configuration count)=true.
Proof. intros;apply ordered_configurationb_exact;auto. Qed.
Theorem ordered_step_requires_checked_configuration : forall count operation leader config action state next,
 ordered_step count operation leader config action state=Some next ->
 count<=5 /\ config=ordered_configuration count /\ leader<32.
Proof.
 intros;unfold ordered_step in H.
 destruct(ordered_configurationb count config && Nat.ltb leader 32)eqn:Guard;[|discriminate].
 apply Bool.andb_true_iff in Guard as[Config Leader].
 apply ordered_configurationb_exact in Config;apply Nat.ltb_lt in Leader;tauto.
Qed.
Lemma ordered_local_work_decreases : forall count operation state lane next,
 count<=5 -> ordered_local_step count operation state lane=Some next ->
 subgroup_lane_work next lane<subgroup_lane_work state lane /\
 (forall other,other<>lane->subgroup_lane_work next other=subgroup_lane_work state other) /\
 subgroup_published next=subgroup_published state /\ lane<32.
Proof.
 intros count operation state lane next Count Step;unfold ordered_local_step in Step.
 destruct(Nat.ltb lane 32)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
 destruct(subgroup_control_at(subgroup_lanes state lane))eqn:Control;try discriminate.
 - destruct(Nat.eqb stage(subgroup_epoch state)&&Nat.ltb stage count)eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Stage];apply Nat.ltb_lt in Stage.
   injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|].
   unfold subgroup_lane_work;rewrite Control;change(3*(5-stage)-1<3*(5-stage));lia.
 - destruct(Nat.eqb(S stage)(subgroup_epoch state)&&Nat.ltb stage count)eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Stage];apply Nat.ltb_lt in Stage.
   injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|].
   unfold subgroup_lane_work;rewrite Control.
   change(subgroup_control_work(if Nat.eqb(S stage)count then SubgroupDone else SubgroupReady(S stage))<3*(5-stage)-2).
   destruct(Nat.eqb(S stage)count);cbn[subgroup_control_work];lia.
Qed.
Theorem ordered_step_work_decreases : forall count operation leader config action state next,
 ordered_step count operation leader config action state=Some next -> subgroup_work next<subgroup_work state.
Proof.
 intros count operation leader config action state next Step.
 pose proof(ordered_step_requires_checked_configuration _ _ _ _ _ _ _ Step)as[Count _].
 unfold ordered_step in Step.
 destruct(ordered_configurationb count config && Nat.ltb leader 32);[|discriminate].
 destruct action.
 - destruct(ordered_local_work_decreases _ _ _ _ _ Count Step)as[Less[Frame[Published Lane]]].
   pose proof(subgroup_work_one_changed subgroup_members(subgroup_lane_work state)(subgroup_lane_work next)lane
    ltac:(apply in_seq;lia)(seq_NoDup 32 0)Frame Less)as Sum.
   unfold subgroup_work;rewrite Published;lia.
 - destruct(Nat.ltb(subgroup_epoch state)count&&subgroup_all_waiting state)eqn:Ready;[|discriminate].
   injection Step as <-;apply Bool.andb_true_iff in Ready as[Stage All];apply Nat.ltb_lt in Stage.
   assert(Less:forall lane,In lane subgroup_members->
    subgroup_lane_work(subgroup_exchange state)lane<subgroup_lane_work state lane).
   { intros lane Member;apply in_seq in Member.
     pose proof(ordered_all_waiting_control state lane All ltac:(lia))as Control.
     unfold subgroup_lane_work;rewrite Control.
     change(3*(5-subgroup_epoch state)-2<3*(5-subgroup_epoch state)-1);lia. }
   pose proof(subgroup_work_pointwise_strict subgroup_members(subgroup_lane_work state)
    (subgroup_lane_work(subgroup_exchange state))ltac:(discriminate)Less)as Sum.
   assert(Published:subgroup_published(subgroup_exchange state)=subgroup_published state)by reflexivity.
   unfold subgroup_work;rewrite Published;lia.
 - destruct(subgroup_published state)eqn:Published;[discriminate|].
   destruct(subgroup_control_at(subgroup_lanes state leader));try discriminate.
   injection Step as <-.
   change(fold_right Nat.add 0(map(subgroup_lane_work state)subgroup_members)+0<
    fold_right Nat.add 0(map(subgroup_lane_work state)subgroup_members)+
      match subgroup_published state with None=>1|Some _=>0 end).
   rewrite Published;lia.
Qed.
Lemma ordered_valid_local_enabled : forall count operation partials leader state lane,
 ordered_invariant count operation partials leader state -> lane<32 ->
 subgroup_locally_ready(subgroup_lanes state lane)=true ->
 exists next,ordered_local_step count operation state lane=Some next.
Proof.
 intros count operation partials leader state lane Inv Lane Ready.
 pose proof(ordered_lanes_correct _ _ _ _ _ Inv lane Lane)as Local.
 unfold subgroup_locally_ready in Ready;unfold ordered_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane).
 unfold ordered_lane_invariant in Local;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
 - contradiction.
 - destruct Local as[Phase[Stage _]];rewrite<-Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Stage);eexists;reflexivity.
 - destruct Local as[Phase[Stage _]];rewrite<-Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Stage);eexists;reflexivity.
Qed.
Theorem ordered_valid_progress : forall count operation partials leader state,
 ordered_invariant count operation partials leader state -> ~subgroup_finished state ->
 exists action next,ordered_step count operation leader (ordered_configuration count) action state=Some next.
Proof.
 intros count operation partials leader state Inv Unfinished.
 assert(Config:ordered_configurationb count(ordered_configuration count)&&Nat.ltb leader 32=true).
 { rewrite ordered_configuration_self by exact(ordered_count_limit _ _ _ _ _ Inv).
   change(Nat.ltb leader 32=true);apply Nat.ltb_lt;exact(ordered_leader_bound _ _ _ _ _ Inv). }
 destruct(existsb(fun lane=>subgroup_locally_ready(subgroup_lanes state lane))subgroup_members)eqn:Enabled.
 - apply existsb_exists in Enabled as[lane[Member Ready]].
   destruct(ordered_valid_local_enabled count operation partials leader state lane Inv ltac:(apply in_seq in Member;lia)Ready)as[next Step].
   exists(SubgroupLocal lane),next;unfold ordered_step;rewrite Config;exact Step.
 - assert(Disabled:forall lane,lane<32->subgroup_locally_ready(subgroup_lanes state lane)=false).
   { intros lane Lane;destruct(subgroup_locally_ready(subgroup_lanes state lane))eqn:Ready;[|reflexivity].
     assert(Found:existsb(fun selected=>subgroup_locally_ready(subgroup_lanes state selected))subgroup_members=true).
     { apply existsb_exists;exists lane;split;[apply in_seq;lia|exact Ready]. } congruence. }
   pose proof(ordered_lanes_correct _ _ _ _ _ Inv)as Lanes.
   pose proof(ordered_leader_bound _ _ _ _ _ Inv)as Leader.
   pose proof(Disabled leader Leader)as Zero;unfold subgroup_locally_ready in Zero.
   destruct(subgroup_control_at(subgroup_lanes state leader))eqn:Control;try discriminate.
   + pose proof(Lanes leader Leader)as Local;unfold ordered_lane_invariant in Local;rewrite Control in Local.
     destruct Local as[Phase[Stage _]].
     assert(All:subgroup_all_waiting state=true).
     { apply forallb_forall;intros lane Member;apply in_seq in Member.
       pose proof(Disabled lane ltac:(lia))as NotReady;unfold subgroup_locally_ready in NotReady.
       pose proof(Lanes lane ltac:(lia))as LaneValid;unfold ordered_lane_invariant in LaneValid.
       unfold subgroup_waiting_at;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
       - destruct LaneValid as[Same _];rewrite Same;apply Nat.eqb_refl.
       - destruct LaneValid as[Last _];lia. }
     exists SubgroupRendezvous,(subgroup_exchange state);unfold ordered_step.
     rewrite Config,All,<-Phase,(proj2(Nat.ltb_lt _ _)Stage);reflexivity.
   + assert(All:forall lane,lane<32->subgroup_control_at(subgroup_lanes state lane)=SubgroupDone).
     { intros lane Lane;pose proof(Disabled lane Lane)as NotReady;unfold subgroup_locally_ready in NotReady.
       pose proof(Lanes lane Lane)as LaneValid;unfold ordered_lane_invariant in LaneValid.
       pose proof(Lanes leader Leader)as LeaderValid;unfold ordered_lane_invariant in LeaderValid;rewrite Control in LeaderValid.
       destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate;[|reflexivity].
       destruct LaneValid as[Phase[Stage _]];destruct LeaderValid as[Last _];lia. }
     destruct(subgroup_published state)as[value|]eqn:Published.
     * exfalso;apply Unfinished;split;[exact All|exists value;exact Published].
     * exists SubgroupPublish,{|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_lanes state;
         subgroup_published:=Some(subgroup_accumulator(subgroup_lanes state leader))|}.
       unfold ordered_step;rewrite Config,Published,Control;reflexivity.
Qed.
Theorem ordered_valid_completes : forall count operation partials leader state,
 ordered_invariant count operation partials leader state -> exists actions final,
 ordered_run count operation leader (ordered_configuration count) actions state=Some final /\ subgroup_finished final.
Proof.
 intros count operation partials leader state Valid.
 assert(Complete:forall work state,subgroup_work state<=work ->
 ordered_invariant count operation partials leader state ->exists actions final,
 ordered_run count operation leader (ordered_configuration count) actions state=Some final /\ subgroup_finished final).
 { induction work using lt_wf_ind;intros current Budget Inv.
   destruct(subgroup_finishedb current)eqn:Finished.
   - exists [],current;split;[reflexivity|apply subgroup_finishedb_exact;exact Finished].
   - assert(Unfinished:~subgroup_finished current)by(intro Done;apply subgroup_finishedb_exact in Done;congruence).
     destruct(ordered_valid_progress _ _ _ _ _ Inv Unfinished)as[action[next Step]].
     pose proof(ordered_step_work_decreases _ _ _ _ _ _ _ Step)as Less.
     destruct(H (subgroup_work next)ltac:(lia) next(Nat.le_refl _)
      (ordered_step_preserves_invariant _ _ _ _ _ _ _ _ Inv Step))as[actions[final[Run Done]]].
     exists(action::actions),final;split;[|exact Done].
     change((match ordered_step count operation leader (ordered_configuration count) action current with
       Some middle=>ordered_run count operation leader (ordered_configuration count) actions middle
       |None=>None end)=Some final).
     rewrite Step;exact Run. }
 apply(Complete(subgroup_work state)state(Nat.le_refl _)Valid).
Qed.
Theorem ordered_run_reachable : forall count operation leader config initial state actions final,
 ordered_reachable count operation leader config initial state ->
 ordered_run count operation leader config actions state=Some final ->
 ordered_reachable count operation leader config initial final.
Proof.
 intros count operation leader config initial state actions;revert state.
 induction actions;intros state final Reach Run;cbn in Run.
 - injection Run as <-;exact Reach.
 - destruct(ordered_step count operation leader config a state)as[next|]eqn:Step;[|discriminate].
   eapply IHactions;[eapply OrderedAdvance;eassumption|exact Run].
Qed.
Theorem ordered_every_maximal_execution_finishes : forall count operation partials leader state,
 count<=5 -> leader<32 ->
 ordered_reachable count operation leader (ordered_configuration count) (ordered_initial count partials) state ->
 (forall action next,ordered_step count operation leader (ordered_configuration count) action state<>Some next) ->
 subgroup_finished state.
Proof.
 intros count operation partials leader state Count Leader Reach Maximal.
 destruct(subgroup_finishedb state)eqn:Finished.
 - apply subgroup_finishedb_exact;exact Finished.
 - exfalso;destruct(ordered_valid_progress _ _ _ _ _
    (ordered_reachable_invariant _ _ _ _ _ _ Count Leader Reach)
    ltac:(intro Done;apply subgroup_finishedb_exact in Done;congruence))as[action[next Step]].
   exact(Maximal _ _ Step).
Qed.
Theorem ordered_run_length_bound : forall count operation leader config actions state final,
 ordered_run count operation leader config actions state=Some final ->
 length actions+subgroup_work final<=subgroup_work state.
Proof.
 intros count operation leader config actions;induction actions;intros state final Run;cbn in Run.
 - injection Run as <-;apply Nat.le_refl.
 - destruct(ordered_step count operation leader config a state)as[next|]eqn:Step;[|discriminate].
   pose proof(ordered_step_work_decreases _ _ _ _ _ _ _ Step).
   specialize(IHactions _ _ Run);change(S(length actions)+subgroup_work final<=subgroup_work state);lia.
Qed.
Theorem ordered_initial_work_bound : forall count partials,
 subgroup_work(ordered_initial count partials)<=481.
Proof. intros [|count]partials;vm_compute;lia. Qed.
Theorem ordered_initial_complete_source_tree : forall layout operation input leader,
 In layout ordered_layouts -> leader<ordered_output_groups layout ->
 exists actions final result,
 ordered_run (ordered_shuffle_levels layout) operation leader (ordered_configuration(ordered_shuffle_levels layout))
 actions (ordered_initial (ordered_shuffle_levels layout)
   (fun physical=>ordered_word_tree_eval operation input (ordered_native_tree layout 0 physical)))=Some final /\
 subgroup_finished final /\ subgroup_published final=Some result /\
 result=ordered_word_tree_eval operation input (ordered_source_tree 5 leader 0) /\ length actions<=481.
Proof.
 intros layout operation input leader Layout Leader.
 assert(Bounds:ordered_shuffle_levels layout<=5 /\ ordered_output_groups layout<=32).
 { unfold ordered_layouts in Layout;repeat destruct Layout as[Layout|Layout];try contradiction;subst;cbn;lia. }
 assert(Leader32:leader<32)by(pose proof(proj2 Bounds);lia).
 set(partials:=fun physical=>ordered_word_tree_eval operation input(ordered_native_tree layout 0 physical)).
 pose proof(ordered_initial_invariant (ordered_shuffle_levels layout) operation partials leader
   (proj1 Bounds) Leader32)as Initial.
 destruct(ordered_valid_completes (ordered_shuffle_levels layout) operation partials leader
   (ordered_initial (ordered_shuffle_levels layout) partials) Initial)as[actions[final[Run Finished]]].
 destruct Finished as[Done[result Published]].
 exists actions,final,result;split;[exact Run|split;[split;[exact Done|exists result;exact Published]|]].
 split;[exact Published|split].
 - eapply ordered_actual_publication_matches_source_tree;[exact Layout|exact Leader| |exact Published].
   eapply ordered_run_reachable;[constructor|exact Run].
 - pose proof(ordered_run_length_bound _ _ _ _ _ _ _ Run).
   pose proof(ordered_initial_work_bound (ordered_shuffle_levels layout) partials);lia.
Qed.
Print Assumptions ordered_initial_complete_source_tree.
Print Assumptions ordered_every_maximal_execution_finishes.
