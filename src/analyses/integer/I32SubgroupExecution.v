(** Reachability invariants and exact completion of the full-warp machine. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import I32Subgroup.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Analyses.integer Require Import I32SubgroupArithmetic.

Definition subgroup_partials (indices:nat->list nat) (term:nat->Z) lane:=subgroup_i32_fold(map term(indices lane))0.
Definition subgroup_lane_valid indices term epoch lane value:Prop:=
 match subgroup_control_at value with
 | SubgroupLoop remaining=>epoch=0%nat /\ subgroup_reads value++remaining=indices lane /\
     subgroup_accumulator value=subgroup_i32_fold(map term(subgroup_reads value))0
 | SubgroupReady stage|SubgroupWaiting stage=>epoch=stage /\ (stage<5)%nat /\ subgroup_reads value=indices lane /\
     subgroup_accumulator value=subgroup_values(subgroup_partials indices term)stage lane
 | SubgroupExchanged stage received=>epoch=S stage /\ (stage<5)%nat /\ subgroup_reads value=indices lane /\
     subgroup_accumulator value=subgroup_values(subgroup_partials indices term)stage lane /\
     received=subgroup_values(subgroup_partials indices term)stage(subgroup_peer stage lane)
 | SubgroupDone=>epoch=5%nat /\ subgroup_reads value=indices lane /\
     subgroup_accumulator value=subgroup_values(subgroup_partials indices term)5 lane end.
Definition subgroup_state_valid indices term state:Prop:=
 (subgroup_epoch state<=5)%nat /\
 (forall lane,(lane<32)%nat ->subgroup_lane_valid indices term(subgroup_epoch state)lane(subgroup_lanes state lane)) /\
 (forall result,subgroup_published state=Some result ->subgroup_epoch state=5%nat /\
   result=subgroup_values(subgroup_partials indices term)5 0).
Lemma subgroup_initial_valid:forall indices term,subgroup_state_valid indices term(subgroup_initial indices).
Proof.
 intros;split;[cbn;lia|split;[intros;cbn;repeat split;reflexivity|intros;discriminate]].
Qed.
Lemma subgroup_replace_valid:forall indices term state lane value,
 subgroup_state_valid indices term state ->(lane<32)%nat ->
 subgroup_lane_valid indices term(subgroup_epoch state)lane value ->
 subgroup_state_valid indices term(subgroup_with_lane state lane value).
Proof.
 intros indices term state lane value [Epoch [Lanes Published]] Lane Valid.
 split;[exact Epoch|split;[|exact Published]].
 intros other Bound;cbn [subgroup_with_lane subgroup_lanes subgroup_epoch].
 destruct(Nat.eq_dec other lane)as[->|Different];[rewrite subgroup_set_selected;exact Valid|].
 rewrite subgroup_set_other by exact Different;apply Lanes;exact Bound.
Qed.
Lemma subgroup_local_preserves_valid:forall indices term state lane next,
 subgroup_state_valid indices term state ->subgroup_local_step term state lane=Some next ->
 subgroup_state_valid indices term next.
Proof.
 intros indices term state lane next Valid Step;destruct Valid as [Epoch [Lanes Published]].
 unfold subgroup_local_step in Step;destruct(Nat.ltb lane 32)eqn:Bound;[|discriminate];apply Nat.ltb_lt in Bound.
 specialize(Lanes lane Bound)as Local;unfold subgroup_lane_valid in Local.
 destruct(subgroup_control_at(subgroup_lanes state lane))eqn:Control;try discriminate.
 - destruct remaining as[|index rest];injection Step as <-;apply subgroup_replace_valid;try exact Bound;
    try (split;[exact Epoch|split;assumption]);cbn [subgroup_lane_valid subgroup_control_at subgroup_accumulator subgroup_reads].
   + destruct Local as[Phase [Reads Acc]];rewrite app_nil_r in Reads;rewrite Reads in Acc.
     split;[exact Phase|split;[lia|split;[exact Reads|]]].
     change(subgroup_accumulator(subgroup_lanes state lane)=subgroup_partials indices term lane mod subgroup_i32_modulus).
     unfold subgroup_partials;rewrite subgroup_fold_canonical;exact Acc.
   + destruct Local as[Phase [Reads Acc]];split;[exact Phase|split].
     * rewrite <-app_assoc;exact Reads.
     * rewrite map_app;cbn [map];rewrite subgroup_fold_snoc;rewrite Acc;reflexivity.
 - destruct(Nat.eqb stage(subgroup_epoch state)&&Nat.ltb stage 5);[|discriminate].
   injection Step as <-;apply subgroup_replace_valid;try exact Bound;[split;[exact Epoch|split;assumption]|exact Local].
 - destruct(Nat.eqb(S stage)(subgroup_epoch state)&&Nat.ltb stage 5);[|discriminate].
   injection Step as <-;apply subgroup_replace_valid;try exact Bound;[split;[exact Epoch|split;assumption]|].
   destruct Local as[Phase [Stage [Reads [Acc Received]]]].
   destruct(Nat.eqb stage 4)eqn:Last.
   + cbn [subgroup_lane_valid subgroup_control_at subgroup_accumulator subgroup_reads];apply Nat.eqb_eq in Last;split;[lia|split;[exact Reads|]].
     rewrite Acc,Received;replace 5%nat with (S stage) by lia;reflexivity.
   + cbn [subgroup_lane_valid subgroup_control_at subgroup_accumulator subgroup_reads];apply Nat.eqb_neq in Last;split;[exact Phase|split;[lia|split;[exact Reads|]]].
     rewrite Acc,Received;reflexivity.
Qed.

Lemma subgroup_waiting_values:forall indices term state stage lane,
 subgroup_state_valid indices term state ->subgroup_epoch state=stage ->(lane<32)%nat ->
 subgroup_control_at(subgroup_lanes state lane)=SubgroupWaiting stage ->
 subgroup_reads(subgroup_lanes state lane)=indices lane /\
 subgroup_accumulator(subgroup_lanes state lane)=subgroup_values(subgroup_partials indices term)stage lane.
Proof.
 intros indices term state stage lane [_ [Lanes _]] Epoch Lane Waiting.
 specialize(Lanes lane Lane);unfold subgroup_lane_valid in Lanes;rewrite Waiting in Lanes;tauto.
Qed.
Theorem subgroup_step_preserves_valid:forall indices term config action state next,
 subgroup_state_valid indices term state ->subgroup_step config term action state=Some next ->
 subgroup_state_valid indices term next.
Proof.
 intros indices term config action state next Valid Step.
 pose proof Valid as[Epoch [Lanes Published]];unfold subgroup_step in Step.
 destruct(subgroup_configurationb config)eqn:Config;[|discriminate];destruct action.
 - eapply subgroup_local_preserves_valid;eassumption.
 - destruct(Nat.ltb(subgroup_epoch state)5&&subgroup_all_waiting state)eqn:Ready;[|discriminate].
   injection Step as <-;apply Bool.andb_true_iff in Ready as[Stage All];apply Nat.ltb_lt in Stage.
   assert(Waiting:forall lane,(lane<32)%nat ->subgroup_control_at(subgroup_lanes state lane)=SubgroupWaiting(subgroup_epoch state)).
   { intros lane Lane;unfold subgroup_all_waiting in All;apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
     unfold subgroup_waiting_at in All;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
     apply Nat.eqb_eq in All;subst;reflexivity. }
   split;[cbn;lia|split].
   + intros lane Lane;pose proof(subgroup_peer_in_range _ _ Stage Lane)as Peer.
     destruct(subgroup_waiting_values _ _ _ _ _ Valid eq_refl Lane(Waiting lane Lane))as[Reads Acc].
     destruct(subgroup_waiting_values _ _ _ _ _ Valid eq_refl Peer(Waiting _ Peer))as[_ Received].
     cbn[subgroup_exchange subgroup_lanes subgroup_epoch subgroup_lane_valid subgroup_control_at subgroup_accumulator subgroup_reads].
     repeat split;try reflexivity;assumption.
   + intros result Value;cbn[subgroup_exchange subgroup_published]in Value.
     destruct(Published _ Value)as[Phase _];lia.
 - destruct(subgroup_published state)as[value|]eqn:Value;[discriminate|].
   destruct(subgroup_control_at(subgroup_lanes state 0))eqn:Control;try discriminate.
   injection Step as <-;split;[exact Epoch|split;[exact Lanes|]].
   intros result Result;cbn[subgroup_published]in Result;injection Result as <-.
   specialize(Lanes 0%nat ltac:(lia));unfold subgroup_lane_valid in Lanes;rewrite Control in Lanes;tauto.
Qed.
Theorem subgroup_reachable_valid:forall indices term config state,
 subgroup_reachable config term(subgroup_initial indices)state ->subgroup_state_valid indices term state.
Proof. intros indices term config state Reach;induction Reach;[apply subgroup_initial_valid|eapply subgroup_step_preserves_valid;eassumption]. Qed.
Theorem subgroup_publication_exact:forall indices term config state result,
 subgroup_reachable config term(subgroup_initial indices)state ->subgroup_published state=Some result ->
 result=subgroup_i32_fold(map(subgroup_partials indices term)subgroup_members)0.
Proof.
 intros indices term config state result Reach Published.
 destruct(subgroup_reachable_valid _ _ _ _ Reach)as[_ [_ Value]].
 destruct(Value _ Published)as[_ Exact];rewrite Exact,subgroup_tree_exact;reflexivity.
Qed.
Theorem subgroup_completed_reads:forall indices term config state,
 subgroup_reachable config term(subgroup_initial indices)state ->subgroup_finished state ->
 forall lane,(lane<32)%nat ->subgroup_reads(subgroup_lanes state lane)=indices lane.
Proof.
 intros indices term config state Reach[Finished _]lane Lane.
 destruct(subgroup_reachable_valid _ _ _ _ Reach)as[_ [Lanes _]];specialize(Lanes lane Lane).
 unfold subgroup_lane_valid in Lanes;rewrite(Finished lane Lane)in Lanes;tauto.
Qed.

Definition subgroup_control_work control:nat:=match control with
 | SubgroupLoop remaining=>(List.length remaining+16)%nat
 | SubgroupReady stage=>(3*(5-stage))%nat
 | SubgroupWaiting stage=>(3*(5-stage)-1)%nat
 | SubgroupExchanged stage _=>(3*(5-stage)-2)%nat
 | SubgroupDone=>0%nat end.
Definition subgroup_lane_work state lane:=subgroup_control_work(subgroup_control_at(subgroup_lanes state lane)).
Definition subgroup_work state:nat:=(fold_right Nat.add 0(map(subgroup_lane_work state)subgroup_members)+
 match subgroup_published state with None=>1|Some _=>0 end)%nat.
Lemma subgroup_work_one_changed:forall (members:list nat) (old new:nat->nat) selected,
 In selected members ->NoDup members ->
 (forall other,other<>selected ->new other=old other) ->(new selected<old selected)%nat ->
 (fold_right Nat.add 0(map new members)<fold_right Nat.add 0(map old members))%nat.
Proof.
 induction members as[|head rest IH];intros old new selected Member Distinct Frame Less;[contradiction|].
 inversion Distinct as[|? ? Outside Tail];subst;cbn.
 destruct Member as[<-|Member].
 - assert(Same:map new rest=map old rest).
   { apply map_ext_in;intros other Inside;apply Frame;intro Same;subst;contradiction. }
   rewrite Same;lia.
 - rewrite Frame by(intro Same;subst;contradiction).
   specialize(IH _ _ _ Member Tail Frame Less);lia.
Qed.
Lemma subgroup_replacement_work_facts:forall state lane value,
 (lane<32)%nat ->
 (subgroup_control_work(subgroup_control_at value)<subgroup_lane_work state lane)%nat ->
 (subgroup_lane_work(subgroup_with_lane state lane value)lane<subgroup_lane_work state lane)%nat /\
 (forall other,other<>lane ->subgroup_lane_work(subgroup_with_lane state lane value)other=subgroup_lane_work state other) /\
 subgroup_published(subgroup_with_lane state lane value)=subgroup_published state /\(lane<32)%nat.
Proof.
 intros state lane value Lane Less;split.
 - unfold subgroup_lane_work;cbn[subgroup_with_lane subgroup_lanes];rewrite subgroup_set_selected;exact Less.
 - split.
   + intros other Different;unfold subgroup_lane_work;cbn[subgroup_with_lane subgroup_lanes];rewrite subgroup_set_other by exact Different;reflexivity.
   + split;[reflexivity|exact Lane].
Qed.
Lemma subgroup_local_work_decreases:forall term state lane next,
 subgroup_local_step term state lane=Some next ->
 (subgroup_lane_work next lane<subgroup_lane_work state lane)%nat /\
 (forall other,other<>lane ->subgroup_lane_work next other=subgroup_lane_work state other) /\
 subgroup_published next=subgroup_published state /\(lane<32)%nat.
Proof.
 intros term state lane next Step;unfold subgroup_local_step in Step.
 destruct(Nat.ltb lane 32)eqn:Lane;[|discriminate];apply Nat.ltb_lt in Lane.
 destruct(subgroup_control_at(subgroup_lanes state lane))eqn:Control;try discriminate.
 - destruct remaining as[|index rest].
   + injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|unfold subgroup_lane_work;rewrite Control;cbn;lia].
   + injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|unfold subgroup_lane_work;rewrite Control;cbn;lia].
 - destruct(Nat.eqb stage(subgroup_epoch state)&&Nat.ltb stage 5)eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Stage];apply Nat.ltb_lt in Stage.
   injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|].
   unfold subgroup_lane_work;rewrite Control;change(3*(5-stage)-1<3*(5-stage))%nat;lia.
 - destruct(Nat.eqb(S stage)(subgroup_epoch state)&&Nat.ltb stage 5)eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Stage];apply Nat.ltb_lt in Stage.
   injection Step as <-;apply subgroup_replacement_work_facts;[exact Lane|].
   unfold subgroup_lane_work;rewrite Control.
   destruct(Nat.eqb stage 4)eqn:Last.
   + apply Nat.eqb_eq in Last;change(0<3*(5-stage)-2)%nat;lia.
   + apply Nat.eqb_neq in Last;change(3*(5-S stage)<3*(5-stage)-2)%nat;lia.
Qed.

Lemma subgroup_work_pointwise_le:forall (members:list nat)(old new:nat->nat),
 (forall lane,In lane members ->(new lane<=old lane)%nat) ->
 (fold_right Nat.add 0(map new members)<=fold_right Nat.add 0(map old members))%nat.
Proof. induction members;intros;cbn;[lia|assert(Head:(new a<=old a)%nat) by(apply H;left;reflexivity);specialize(IHmembers old new ltac:(intros;apply H;right;assumption));lia]. Qed.
Lemma subgroup_work_pointwise_strict:forall (members:list nat)(old new:nat->nat),
 members<>[] ->(forall lane,In lane members ->(new lane<old lane)%nat) ->
 (fold_right Nat.add 0(map new members)<fold_right Nat.add 0(map old members))%nat.
Proof.
 intros[|head rest]old new Nonempty Less;[contradiction|];cbn.
 assert(Head:(new head<old head)%nat) by(apply Less;left;reflexivity).
 pose proof(subgroup_work_pointwise_le rest old new ltac:(intros;apply Nat.lt_le_incl,Less;right;assumption));lia.
Qed.
Theorem subgroup_step_work_decreases:forall config term action state next,
 subgroup_step config term action state=Some next ->(subgroup_work next<subgroup_work state)%nat.
Proof.
 intros config term action state next Step;unfold subgroup_step in Step.
 destruct(subgroup_configurationb config);[|discriminate];destruct action.
 - destruct(subgroup_local_work_decreases _ _ _ _ Step)as[Less [Frame [Published Lane]]].
   pose proof(subgroup_work_one_changed subgroup_members(subgroup_lane_work state)(subgroup_lane_work next)lane
     ltac:(apply in_seq;lia)(seq_NoDup 32 0)Frame Less)as Sum.
   unfold subgroup_work;rewrite Published;lia.
 - destruct(Nat.ltb(subgroup_epoch state)5&&subgroup_all_waiting state)eqn:Ready;[|discriminate].
   injection Step as <-;apply Bool.andb_true_iff in Ready as[Stage All];apply Nat.ltb_lt in Stage.
   assert(Less:forall lane,In lane subgroup_members ->
    (subgroup_lane_work(subgroup_exchange state)lane<subgroup_lane_work state lane)%nat).
   { intros lane Lane;unfold subgroup_all_waiting in All;apply forallb_forall with(x:=lane)in All;[|exact Lane].
     unfold subgroup_waiting_at in All;destruct(subgroup_control_at(subgroup_lanes state lane))eqn:Control;try discriminate.
     apply Nat.eqb_eq in All;subst stage;unfold subgroup_lane_work;rewrite Control.
     change(3*(5-subgroup_epoch state)-2<3*(5-subgroup_epoch state)-1)%nat;lia. }
   pose proof(subgroup_work_pointwise_strict subgroup_members(subgroup_lane_work state)(subgroup_lane_work(subgroup_exchange state))ltac:(discriminate)Less)as Sum.
   assert(Published:subgroup_published(subgroup_exchange state)=subgroup_published state)by reflexivity.
   unfold subgroup_work;rewrite Published;lia.
 - destruct(subgroup_published state)eqn:Published;[discriminate|].
   destruct(subgroup_control_at(subgroup_lanes state 0));try discriminate.
   injection Step as <-.
   change(fold_right Nat.add 0(map(subgroup_lane_work state)subgroup_members)+0<
    fold_right Nat.add 0(map(subgroup_lane_work state)subgroup_members)+match subgroup_published state with None=>1|Some _=>0 end)%nat.
   rewrite Published;lia.
Qed.
Definition subgroup_locally_ready value:=match subgroup_control_at value with
 |SubgroupLoop _|SubgroupReady _|SubgroupExchanged _ _=>true|_=>false end.
Lemma subgroup_valid_local_enabled:forall indices term state lane,
 subgroup_state_valid indices term state ->(lane<32)%nat ->
 subgroup_locally_ready(subgroup_lanes state lane)=true ->exists next,subgroup_local_step term state lane=Some next.
Proof.
 intros indices term state lane[_ [Lanes _]]Lane Ready;specialize(Lanes lane Lane).
 unfold subgroup_locally_ready in Ready;unfold subgroup_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane).
 unfold subgroup_lane_valid in Lanes;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
 - destruct remaining;eexists;reflexivity.
 - destruct Lanes as[Phase [Stage _]];rewrite Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Stage);eexists;reflexivity.
 - destruct Lanes as[Phase [Stage _]];rewrite Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Stage);eexists;reflexivity.
Qed.
Theorem subgroup_valid_progress:forall indices term state,
 subgroup_state_valid indices term state ->~subgroup_finished state ->
 exists action next,subgroup_step subgroup_full32 term action state=Some next.
Proof.
 intros indices term state Valid Unfinished.
 assert(Config:subgroup_configurationb subgroup_full32=true)by(apply subgroup_configurationb_exact;reflexivity).
 destruct(existsb(fun lane=>subgroup_locally_ready(subgroup_lanes state lane))subgroup_members)eqn:Enabled.
 - apply existsb_exists in Enabled as[lane[Member Ready]].
   destruct(subgroup_valid_local_enabled indices term state lane Valid ltac:(apply in_seq in Member;lia)Ready)as[next Step].
   exists(SubgroupLocal lane),next;unfold subgroup_step;rewrite Config;exact Step.
 - assert(Disabled:forall lane,(lane<32)%nat ->subgroup_locally_ready(subgroup_lanes state lane)=false).
   { intros lane Lane;destruct(subgroup_locally_ready(subgroup_lanes state lane))eqn:Ready;[|reflexivity].
     assert(Found:existsb(fun selected=>subgroup_locally_ready(subgroup_lanes state selected))subgroup_members=true).
     { apply existsb_exists;exists lane;split;[apply in_seq;lia|exact Ready]. } congruence. }
   pose proof Valid as[Epoch [Lanes Published]].
   pose proof(Disabled 0%nat ltac:(lia))as Zero;unfold subgroup_locally_ready in Zero.
   destruct(subgroup_control_at(subgroup_lanes state 0))eqn:Control;try discriminate.
   + pose proof(Lanes 0%nat ltac:(lia))as Local;unfold subgroup_lane_valid in Local;rewrite Control in Local.
     destruct Local as[Phase [Stage _]].
     assert(All:subgroup_all_waiting state=true).
     { apply forallb_forall;intros lane Member;apply in_seq in Member.
       pose proof(Disabled lane ltac:(lia))as NotReady;unfold subgroup_locally_ready in NotReady.
       pose proof(Lanes lane ltac:(lia))as LaneValid;unfold subgroup_lane_valid in LaneValid.
       unfold subgroup_waiting_at;destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate.
       - destruct LaneValid as[Same _];rewrite Same;apply Nat.eqb_refl.
       - destruct LaneValid as[Last _];lia. }
     exists SubgroupRendezvous,(subgroup_exchange state);unfold subgroup_step;rewrite Config,All,Phase,(proj2(Nat.ltb_lt _ _)Stage);reflexivity.
   + assert(All:forall lane,(lane<32)%nat ->subgroup_control_at(subgroup_lanes state lane)=SubgroupDone).
     { intros lane Lane;pose proof(Disabled lane Lane)as NotReady;unfold subgroup_locally_ready in NotReady.
       pose proof(Lanes lane Lane)as LaneValid;unfold subgroup_lane_valid in LaneValid.
       pose proof(Lanes 0%nat ltac:(lia))as ZeroValid;unfold subgroup_lane_valid in ZeroValid;rewrite Control in ZeroValid.
       destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate;[|reflexivity].
       destruct LaneValid as[Phase [Stage _]];destruct ZeroValid as[Last _];lia. }
     destruct(subgroup_published state)as[value|]eqn:Value.
     * exfalso;apply Unfinished;split;[exact All|exists value;exact Value].
     * exists SubgroupPublish,{|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_lanes state;
         subgroup_published:=Some(subgroup_accumulator(subgroup_lanes state 0))|}.
       unfold subgroup_step;rewrite Config,Value,Control;reflexivity.
Qed.

Lemma subgroup_finishedb_exact:forall state,subgroup_finishedb state=true <->subgroup_finished state.
Proof.
 intros state;unfold subgroup_finishedb,subgroup_finished;rewrite Bool.andb_true_iff.
 split.
 - intros[All Published];split.
   + intros lane Lane;apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
     destruct(subgroup_control_at(subgroup_lanes state lane));try discriminate;reflexivity.
   + destruct(subgroup_published state)eqn:Value;[eexists;reflexivity|discriminate].
 - intros[All [result Published]];split;[|rewrite Published;reflexivity].
   apply forallb_forall;intros lane Member;apply in_seq in Member;rewrite All by lia;reflexivity.
Qed.
Theorem subgroup_valid_completes:forall indices term state,
 subgroup_state_valid indices term state ->exists actions final,
 subgroup_run subgroup_full32 term actions state=Some final /\subgroup_finished final.
Proof.
 intros indices term state Valid.
 assert(Complete:forall work state,(subgroup_work state<=work)%nat ->subgroup_state_valid indices term state ->
  exists actions final,subgroup_run subgroup_full32 term actions state=Some final /\subgroup_finished final).
 { induction work using lt_wf_ind;intros current Budget Invariant.
   destruct(subgroup_finishedb current)eqn:Finished.
   - exists [],current;split;[reflexivity|apply subgroup_finishedb_exact;exact Finished].
   - assert(Unfinished:~subgroup_finished current)by(intro Done;apply subgroup_finishedb_exact in Done;congruence).
     destruct(subgroup_valid_progress _ _ _ Invariant Unfinished)as[action[next Step]].
     pose proof(subgroup_step_work_decreases _ _ _ _ _ Step)as Less.
     destruct(H (subgroup_work next)ltac:(lia) next(Nat.le_refl _) (subgroup_step_preserves_valid _ _ _ _ _ _ Invariant Step))as[actions[final[Run Done]]].
     exists(action::actions),final;split;[|exact Done].
     change((match subgroup_step subgroup_full32 term action current with
       Some middle=>subgroup_run subgroup_full32 term actions middle|None=>None end)=Some final).
     rewrite Step;exact Run. }
 apply(Complete(subgroup_work state)state(Nat.le_refl _)Valid).
Qed.
Lemma subgroup_run_reachable:forall config term initial state actions final,
 subgroup_reachable config term initial state ->subgroup_run config term actions state=Some final ->
 subgroup_reachable config term initial final.
Proof.
 intros config term initial state actions;revert state;induction actions;intros state final Reach Run;cbn in Run.
 - injection Run as <-;exact Reach.
 - destruct(subgroup_step config term a state)as[next|]eqn:Step;[|discriminate].
   eapply IHactions;[eapply SubgroupAdvance;eassumption|exact Run].
Qed.
Theorem subgroup_every_maximal_execution_finishes:forall indices term state,
 subgroup_reachable subgroup_full32 term(subgroup_initial indices)state ->
 (forall action next,subgroup_step subgroup_full32 term action state<>Some next) ->subgroup_finished state.
Proof.
 intros indices term state Reach Maximal;destruct(subgroup_finishedb state)eqn:Finished.
 - apply subgroup_finishedb_exact;exact Finished.
 - exfalso;destruct(subgroup_valid_progress _ _ _ (subgroup_reachable_valid _ _ _ _ Reach)
     ltac:(intro Done;apply subgroup_finishedb_exact in Done;congruence))as[action[next Step]].
   exact(Maximal _ _ Step).
Qed.
Theorem subgroup_run_length_bound:forall config term actions state final,
 subgroup_run config term actions state=Some final ->
 (List.length actions+subgroup_work final<=subgroup_work state)%nat.
Proof.
 intros config term actions;induction actions;intros state final Run;cbn in Run.
 - injection Run as <-;apply Nat.le_refl.
 - destruct(subgroup_step config term a state)as[next|]eqn:Step;[|discriminate].
   pose proof(subgroup_step_work_decreases _ _ _ _ _ Step).
   specialize(IHactions _ _ Run);change(S(List.length actions)+subgroup_work final<=subgroup_work state)%nat;lia.
Qed.
Theorem subgroup_initial_complete_exact:forall indices term,
 exists actions final result,
 subgroup_run subgroup_full32 term actions(subgroup_initial indices)=Some final /\
 subgroup_finished final /\subgroup_published final=Some result /\
 result=subgroup_i32_fold(map(subgroup_partials indices term)subgroup_members)0.
Proof.
 intros indices term;destruct(subgroup_valid_completes _ _ _ (subgroup_initial_valid indices term))as[actions[final[Run Finished]]].
 destruct Finished as[Done[result Published]].
 exists actions,final,result;split;[exact Run|split;[split;[exact Done|exists result;exact Published]|split;[exact Published|]]].
 eapply subgroup_publication_exact;[eapply subgroup_run_reachable;[constructor|exact Run]|exact Published].
Qed.
