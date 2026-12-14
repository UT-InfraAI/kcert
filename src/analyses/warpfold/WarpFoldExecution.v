(** Reachability invariants and exact completion of the ordered warp-fold
    machine. Every lane value is the source-ordered tree of the lane folds;
    no associativity or commutativity of the operation is used. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup OrderedWarpFold.
Import ListNotations.
Open Scope nat_scope.

Section Machine.
Variable families:nat.
Variable operation:Z->Z->Z.
Variable update:nat->nat->list Z->list Z.
Variable indices:nat->list nat.
Variable seeds:list Z.

Definition warp_fold_partial lane:=fold_left(fun values index=>update lane index values)(indices lane)seeds.
Definition warp_fold_family_partials family lane:=nth family(warp_fold_partial lane)0%Z.
Definition warp_fold_value family stage lane:=ordered_values operation(warp_fold_family_partials family)stage lane.
(** Families before the current one are complete, the current one is at its
    stage, and later families keep their loop results. *)
Definition warp_fold_expected epoch lane:=
 map(fun family=>warp_fold_value family
   (if family<?warp_fold_family epoch then 5 else if family=?warp_fold_family epoch then warp_fold_stage epoch else 0)lane)
  (seq 0 families).
Definition warp_fold_lane_valid epoch lane entry:Prop:=
 match warp_fold_control_at entry with
 | WarpFoldLoop remaining=>epoch=0 /\warp_fold_reads entry++remaining=indices lane /\
   warp_fold_values entry=fold_left(fun values index=>update lane index values)(warp_fold_reads entry)seeds
 | WarpFoldReady epoch'|WarpFoldWaiting epoch'=>epoch=epoch' /\epoch'<warp_fold_epochs families /\
   warp_fold_reads entry=indices lane /\warp_fold_values entry=warp_fold_expected epoch' lane
 | WarpFoldExchanged epoch' received=>epoch=S epoch' /\epoch'<warp_fold_epochs families /\
   warp_fold_reads entry=indices lane /\warp_fold_values entry=warp_fold_expected epoch' lane /\
   received=warp_fold_value(warp_fold_family epoch')(warp_fold_stage epoch')(warp_fold_peer epoch' lane)
 | WarpFoldDone=>epoch=warp_fold_epochs families /\warp_fold_reads entry=indices lane /\
   warp_fold_values entry=warp_fold_expected(warp_fold_epochs families)lane end.
Definition warp_fold_state_valid state:Prop:=
 warp_fold_epoch state<=warp_fold_epochs families /\
 (forall lane,lane<32->warp_fold_lane_valid(warp_fold_epoch state)lane(warp_fold_lanes state lane)) /\
 (forall result,warp_fold_published state=Some result->warp_fold_epoch state=warp_fold_epochs families /\
   result=warp_fold_expected(warp_fold_epochs families)0).

Lemma warp_fold_set_selected:forall lanes lane value,warp_fold_set_lane lanes lane value lane=value.
Proof. intros;unfold warp_fold_set_lane;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma warp_fold_set_other:forall lanes lane value other,other<>lane->warp_fold_set_lane lanes lane value other=lanes other.
Proof. intros;unfold warp_fold_set_lane;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.
Definition warp_fold_control_work control:nat:=match control with
 | WarpFoldLoop remaining=>List.length remaining+3*warp_fold_epochs families+1
 | WarpFoldReady epoch=>3*(warp_fold_epochs families-epoch)
 | WarpFoldWaiting epoch=>3*(warp_fold_epochs families-epoch)-1
 | WarpFoldExchanged epoch _=>3*(warp_fold_epochs families-epoch)-2
 | WarpFoldDone=>0 end.
Definition warp_fold_lane_work state lane:=warp_fold_control_work(warp_fold_control_at(warp_fold_lanes state lane)).
Definition warp_fold_work state:nat:=fold_right Nat.add 0(map(warp_fold_lane_work state)subgroup_members)+
 match warp_fold_published state with None=>1|Some _=>0 end.
Lemma warp_fold_work_one_changed:forall (members:list nat) (old new:nat->nat) selected,
 In selected members->NoDup members->
 (forall other,other<>selected->new other=old other)->new selected<old selected->
 fold_right Nat.add 0(map new members)<fold_right Nat.add 0(map old members).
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
Lemma warp_fold_replacement_work_facts:forall state lane value,
 lane<32->warp_fold_control_work(warp_fold_control_at value)<warp_fold_lane_work state lane->
 warp_fold_lane_work(warp_fold_with_lane state lane value)lane<warp_fold_lane_work state lane /\
 (forall other,other<>lane->warp_fold_lane_work(warp_fold_with_lane state lane value)other=warp_fold_lane_work state other) /\
 warp_fold_published(warp_fold_with_lane state lane value)=warp_fold_published state /\lane<32.
Proof.
 intros state lane value Lane Less;split.
 - unfold warp_fold_lane_work;cbn[warp_fold_with_lane warp_fold_lanes];rewrite warp_fold_set_selected;exact Less.
 - split.
   + intros other Different;unfold warp_fold_lane_work;cbn[warp_fold_with_lane warp_fold_lanes];
     rewrite warp_fold_set_other by exact Different;reflexivity.
   + split;[reflexivity|exact Lane].
Qed.
Lemma warp_fold_local_work_decreases:forall state lane next,
 warp_fold_local_step families operation update state lane=Some next->
 warp_fold_lane_work next lane<warp_fold_lane_work state lane /\
 (forall other,other<>lane->warp_fold_lane_work next other=warp_fold_lane_work state other) /\
 warp_fold_published next=warp_fold_published state /\lane<32.
Proof.
 intros state lane next Step;unfold warp_fold_local_step in Step.
 destruct(Nat.ltb lane 32)eqn:Lane;[|discriminate];apply Nat.ltb_lt in Lane.
 destruct(warp_fold_control_at(warp_fold_lanes state lane))eqn:Control;try discriminate.
 - destruct remaining as[|index rest];injection Step as <-;apply warp_fold_replacement_work_facts;try exact Lane;
   unfold warp_fold_lane_work;rewrite Control;cbn[warp_fold_control_work warp_fold_control_at List.length];lia.
 - destruct(Nat.eqb epoch(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families))eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Bounded];apply Nat.ltb_lt in Bounded.
   injection Step as <-;apply warp_fold_replacement_work_facts;[exact Lane|].
   unfold warp_fold_lane_work;rewrite Control;cbn[warp_fold_control_work warp_fold_control_at];lia.
 - destruct(Nat.eqb(S epoch)(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families))eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[_ Bounded];apply Nat.ltb_lt in Bounded.
   injection Step as <-;apply warp_fold_replacement_work_facts;[exact Lane|].
   unfold warp_fold_lane_work;rewrite Control;cbn[warp_fold_control_at].
   replace(match warp_fold_epochs families with 0=>false|S m'=>epoch=?m' end)with(Nat.eqb(S epoch)(warp_fold_epochs families))by reflexivity.
   destruct(Nat.eqb(S epoch)(warp_fold_epochs families))eqn:Last;cbn[warp_fold_control_work].
   + lia.
   + apply Nat.eqb_neq in Last;lia.
Qed.
Lemma warp_fold_work_pointwise_le:forall (members:list nat)(old new:nat->nat),
 (forall lane,In lane members->new lane<=old lane)->
 fold_right Nat.add 0(map new members)<=fold_right Nat.add 0(map old members).
Proof.
 induction members;intros;cbn;[lia|].
 assert(Head:new a<=old a)by(apply H;left;reflexivity).
 specialize(IHmembers old new ltac:(intros;apply H;right;assumption));lia.
Qed.
Lemma warp_fold_work_pointwise_strict:forall (members:list nat)(old new:nat->nat),
 members<>[]->(forall lane,In lane members->new lane<old lane)->
 fold_right Nat.add 0(map new members)<fold_right Nat.add 0(map old members).
Proof.
 intros[|head rest]old new Nonempty Less;[contradiction|];cbn.
 assert(Head:new head<old head)by(apply Less;left;reflexivity).
 pose proof(warp_fold_work_pointwise_le rest old new ltac:(intros;apply Nat.lt_le_incl,Less;right;assumption));lia.
Qed.
Theorem warp_fold_step_work_decreases:forall config action state next,
 warp_fold_step families operation update config action state=Some next->warp_fold_work next<warp_fold_work state.
Proof.
 intros config action state next Step;unfold warp_fold_step in Step.
 destruct(subgroup_configurationb config&&Nat.ltb 0 families);[|discriminate];destruct action.
 - destruct(warp_fold_local_work_decreases _ _ _ Step)as[Less[Frame[Published Lane]]].
   pose proof(warp_fold_work_one_changed subgroup_members(warp_fold_lane_work state)(warp_fold_lane_work next)lane
     ltac:(apply in_seq;lia)(seq_NoDup 32 0)Frame Less)as Sum.
   unfold warp_fold_work;rewrite Published;lia.
 - destruct(Nat.ltb(warp_fold_epoch state)(warp_fold_epochs families)&&warp_fold_all_waiting state)eqn:Ready;[|discriminate].
   injection Step as <-;apply Bool.andb_true_iff in Ready as[Bounded All];apply Nat.ltb_lt in Bounded.
   assert(Less:forall lane,In lane subgroup_members->
    warp_fold_lane_work(warp_fold_exchange state)lane<warp_fold_lane_work state lane).
   { intros lane Lane;unfold warp_fold_all_waiting in All;apply forallb_forall with(x:=lane)in All;[|exact Lane].
     unfold warp_fold_waiting_at in All;destruct(warp_fold_control_at(warp_fold_lanes state lane))eqn:Control;try discriminate.
     apply Nat.eqb_eq in All;subst epoch;unfold warp_fold_lane_work;rewrite Control.
     cbn[warp_fold_exchange warp_fold_lanes warp_fold_control_at warp_fold_control_work];lia. }
   pose proof(warp_fold_work_pointwise_strict subgroup_members(warp_fold_lane_work state)
    (warp_fold_lane_work(warp_fold_exchange state))ltac:(discriminate)Less)as Sum.
   assert(Published:warp_fold_published(warp_fold_exchange state)=warp_fold_published state)by reflexivity.
   unfold warp_fold_work;rewrite Published;lia.
 - destruct(warp_fold_published state)eqn:Published;[discriminate|].
   destruct(warp_fold_control_at(warp_fold_lanes state 0));try discriminate.
   injection Step as <-;unfold warp_fold_work;cbn[warp_fold_published];rewrite Published.
   assert(Same:map(warp_fold_lane_work{|warp_fold_epoch:=warp_fold_epoch state;warp_fold_lanes:=warp_fold_lanes state;
     warp_fold_published:=Some(warp_fold_values(warp_fold_lanes state 0))|})subgroup_members=
    map(warp_fold_lane_work state)subgroup_members)by reflexivity.
   rewrite Same;lia.
Qed.
Lemma warp_fold_finishedb_exact:forall state,warp_fold_finishedb state=true<->warp_fold_finished state.
Proof.
 intros state;unfold warp_fold_finishedb,warp_fold_finished;rewrite Bool.andb_true_iff.
 split.
 - intros[All Published];split.
   + intros lane Lane;apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
     destruct(warp_fold_control_at(warp_fold_lanes state lane));try discriminate;reflexivity.
   + destruct(warp_fold_published state)eqn:Value;[eexists;reflexivity|discriminate].
 - intros[All[result Published]];split;[|rewrite Published;reflexivity].
   apply forallb_forall;intros lane Member;apply in_seq in Member;rewrite All by lia;reflexivity.
Qed.
Fixpoint warp_fold_run config actions state:=match actions with
 | []=>Some state
 | action::following=>match warp_fold_step families operation update config action state with
   | Some next=>warp_fold_run config following next|None=>None end end.
Lemma warp_fold_run_reachable:forall config initial state actions final,
 warp_fold_reachable families operation update config initial state->warp_fold_run config actions state=Some final->
 warp_fold_reachable families operation update config initial final.
Proof.
 intros config initial state actions;revert state;induction actions;intros state final Reach Run;cbn in Run.
 - injection Run as <-;exact Reach.
 - destruct(warp_fold_step families operation update config a state)as[next|]eqn:Step;[|discriminate].
   eapply IHactions;[eapply WarpFoldAdvance;eassumption|exact Run].
Qed.

Section Valid.
Hypothesis seeds_length:List.length seeds=families.
Hypothesis families_positive:0<families.
Hypothesis update_length:forall lane index values,List.length values=families->List.length(update lane index values)=families.

Lemma warp_fold_prefix_length:forall lane reads,
 List.length(fold_left(fun values index=>update lane index values)reads seeds)=families.
Proof.
 intros lane reads;rewrite <-(rev_involutive reads);induction(rev reads)as[|index rest IH];cbn;[exact seeds_length|].
 rewrite fold_left_app;cbn;apply update_length;exact IH.
Qed.
Lemma warp_fold_partial_length:forall lane,List.length(warp_fold_partial lane)=families.
Proof. intros;apply warp_fold_prefix_length. Qed.
Lemma warp_fold_list_nth:forall (values:list Z),values=map(fun position=>nth position values 0%Z)(seq 0(List.length values)).
Proof.
 induction values as[|head tail IH];cbn;[reflexivity|].
 f_equal;rewrite <-seq_shift,map_map;cbn;exact IH.
Qed.
Lemma warp_fold_expected_initial:forall lane,warp_fold_expected 0 lane=warp_fold_partial lane.
Proof.
 intros lane;unfold warp_fold_expected,warp_fold_family,warp_fold_stage;cbn.
 transitivity(map(fun position=>nth position(warp_fold_partial lane)0%Z)(seq 0 families)).
 - apply map_ext_in;intros family Member;apply in_seq in Member.
   destruct(family=?0)eqn:Zero;[apply Nat.eqb_eq in Zero;subst|];reflexivity.
 - rewrite <-(warp_fold_partial_length lane);symmetry;apply warp_fold_list_nth.
Qed.
Lemma warp_fold_nth_map_seq:forall (g:nat->Z) count position,position<count->
 nth position(map g(seq 0 count))0%Z=g position.
Proof.
 intros g count position Position.
 rewrite nth_indep with(d':=g 0)by(rewrite length_map,length_seq;exact Position).
 rewrite map_nth,seq_nth by exact Position;reflexivity.
Qed.
Lemma warp_fold_expected_nth:forall epoch lane family,family<families->
 nth family(warp_fold_expected epoch lane)0%Z=warp_fold_value family
  (if family<?warp_fold_family epoch then 5 else if family=?warp_fold_family epoch then warp_fold_stage epoch else 0)lane.
Proof.
 intros epoch lane family Family;unfold warp_fold_expected.
 rewrite warp_fold_nth_map_seq by exact Family;reflexivity.
Qed.
Lemma warp_fold_replace_nth:forall (values:list Z) position value other,
 nth other(warp_fold_replace values position value)0%Z=
 if Nat.eqb other position then(if position<?List.length values then value else 0%Z)else nth other values 0%Z.
Proof.
 induction values as[|head tail IH];intros[|position]value[|other];cbn;
 try reflexivity;try(destruct(Nat.eqb other position);reflexivity).
 rewrite IH;reflexivity.
Qed.
Lemma warp_fold_replace_length:forall (values:list Z) position value,List.length(warp_fold_replace values position value)=List.length values.
Proof. induction values;intros[|position]value;cbn;auto. Qed.
Lemma warp_fold_expected_length:forall epoch lane,List.length(warp_fold_expected epoch lane)=families.
Proof. intros;unfold warp_fold_expected;rewrite length_map,length_seq;reflexivity. Qed.
Lemma warp_fold_family_bound:forall epoch,epoch<warp_fold_epochs families->warp_fold_family epoch<families.
Proof. intros epoch Bound;unfold warp_fold_family,warp_fold_epochs in *;apply Nat.Div0.div_lt_upper_bound;lia. Qed.
(** One exchange of the current family advances exactly that family. *)
Lemma warp_fold_expected_exchange:forall epoch lane,epoch<warp_fold_epochs families->
 warp_fold_replace(warp_fold_expected epoch lane)(warp_fold_family epoch)
  (operation(nth(warp_fold_family epoch)(warp_fold_expected epoch lane)0%Z)
   (warp_fold_value(warp_fold_family epoch)(warp_fold_stage epoch)(warp_fold_peer epoch lane)))=
 warp_fold_expected(S epoch)lane.
Proof.
 intros epoch lane Epoch;pose proof(warp_fold_family_bound _ Epoch)as Family.
 apply nth_ext with(d:=0%Z)(d':=0%Z);[rewrite warp_fold_replace_length,!warp_fold_expected_length;reflexivity|].
 intros other Other;rewrite warp_fold_replace_length,warp_fold_expected_length in Other.
 rewrite warp_fold_replace_nth,warp_fold_expected_length,(warp_fold_expected_nth(S epoch))by exact Other.
 rewrite(proj2(Nat.ltb_lt _ _)Family).
 rewrite warp_fold_expected_nth by exact Family;rewrite Nat.ltb_irrefl,Nat.eqb_refl.
 pose proof(Nat.div_mod_eq epoch 5)as Split.
 pose proof(Nat.mod_upper_bound epoch 5 ltac:(lia))as Stage.
 unfold warp_fold_peer,warp_fold_family,warp_fold_stage in *.
 destruct(Nat.eq_dec(epoch mod 5)4)as[Last|NotLast].
 - assert(NextFamily:S epoch/5=S(epoch/5)).
   { replace(S epoch)with(S(epoch/5)*5)by lia;apply Nat.div_mul;lia. }
   assert(NextStage:S epoch mod 5=0).
   { replace(S epoch)with(S(epoch/5)*5)by lia;apply Nat.Div0.mod_mul. }
   rewrite NextFamily,NextStage.
   destruct(Nat.eqb other(epoch/5))eqn:Same.
   + apply Nat.eqb_eq in Same;subst other.
     rewrite(proj2(Nat.ltb_lt _ _)(Nat.lt_succ_diag_r _));unfold warp_fold_value;rewrite Last;reflexivity.
   + rewrite(warp_fold_expected_nth epoch)by exact Other;unfold warp_fold_family,warp_fold_stage.
     apply Nat.eqb_neq in Same.
     destruct(other<?epoch/5)eqn:Before.
     * apply Nat.ltb_lt in Before;rewrite(proj2(Nat.ltb_lt _ _)(ltac:(lia):other<S(epoch/5)));reflexivity.
     * apply Nat.ltb_ge in Before;rewrite(proj2(Nat.eqb_neq _ _)Same).
       rewrite(proj2(Nat.ltb_ge _ _)(ltac:(lia):S(epoch/5)<=other));destruct(other=?S(epoch/5));reflexivity.
 - assert(NextFamily:S epoch/5=epoch/5).
   { symmetry;apply(Nat.div_unique(S epoch)5(epoch/5)(S(epoch mod 5)));lia. }
   assert(NextStage:S epoch mod 5=S(epoch mod 5)).
   { symmetry;apply(Nat.mod_unique(S epoch)5(epoch/5)(S(epoch mod 5)));lia. }
   rewrite NextFamily,NextStage.
   destruct(Nat.eqb other(epoch/5))eqn:Same.
   + apply Nat.eqb_eq in Same;subst other;rewrite Nat.ltb_irrefl;reflexivity.
   + rewrite(warp_fold_expected_nth epoch)by exact Other;unfold warp_fold_family,warp_fold_stage;rewrite Same;reflexivity.
Qed.

Lemma warp_fold_initial_valid:warp_fold_state_valid(warp_fold_initial indices seeds).
Proof.
 split;[cbn;lia|split;[intros;cbn;repeat split;reflexivity|intros;discriminate]].
Qed.
Lemma warp_fold_replace_valid:forall state lane value,
 warp_fold_state_valid state->lane<32->warp_fold_lane_valid(warp_fold_epoch state)lane value->
 warp_fold_state_valid(warp_fold_with_lane state lane value).
Proof.
 intros state lane value[Epoch[Lanes Published]]Lane Valid.
 split;[exact Epoch|split;[|exact Published]].
 intros other Bound;cbn[warp_fold_with_lane warp_fold_lanes warp_fold_epoch].
 destruct(Nat.eq_dec other lane)as[->|Different];[rewrite warp_fold_set_selected;exact Valid|].
 rewrite warp_fold_set_other by exact Different;apply Lanes;exact Bound.
Qed.
Lemma warp_fold_local_preserves_valid:forall state lane next,
 warp_fold_state_valid state->warp_fold_local_step families operation update state lane=Some next->
 warp_fold_state_valid next.
Proof.
 intros state lane next Valid Step;pose proof Valid as[Epoch[Lanes Published]].
 unfold warp_fold_local_step in Step;destruct(Nat.ltb lane 32)eqn:Bound;[|discriminate];apply Nat.ltb_lt in Bound.
 specialize(Lanes lane Bound)as Local;unfold warp_fold_lane_valid in Local.
 destruct(warp_fold_control_at(warp_fold_lanes state lane))eqn:Control;try discriminate.
 - destruct remaining as[|index rest];injection Step as <-;apply warp_fold_replace_valid;try exact Valid;try exact Bound;
   cbn[warp_fold_lane_valid warp_fold_control_at warp_fold_values warp_fold_reads].
   + destruct Local as[Phase[Reads Values]];rewrite app_nil_r in Reads.
     split;[exact Phase|split].
     * unfold warp_fold_epochs;pose proof families_positive;lia.
     * split;[exact Reads|];rewrite Values,Reads,warp_fold_expected_initial;reflexivity.
   + destruct Local as[Phase[Reads Values]];split;[exact Phase|split].
     * rewrite <-app_assoc;exact Reads.
     * rewrite fold_left_app,<-Values;reflexivity.
 - destruct(Nat.eqb epoch(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families));[|discriminate].
   injection Step as <-;apply warp_fold_replace_valid;try assumption.
 - destruct(Nat.eqb(S epoch)(warp_fold_epoch state)&&Nat.ltb epoch(warp_fold_epochs families));[|discriminate].
   injection Step as <-;apply warp_fold_replace_valid;try assumption.
   destruct Local as[Phase[Bounded[Reads[Values Received]]]].
   rewrite Values,Received,(warp_fold_expected_exchange epoch lane Bounded).
   replace(match warp_fold_epochs families with 0=>false|S m'=>epoch=?m' end)with(Nat.eqb(S epoch)(warp_fold_epochs families))by reflexivity.
   destruct(Nat.eqb(S epoch)(warp_fold_epochs families))eqn:Last;cbn[warp_fold_lane_valid warp_fold_control_at warp_fold_values warp_fold_reads].
   + apply Nat.eqb_eq in Last;rewrite <-Last;split;[lia|split;[exact Reads|reflexivity]].
   + apply Nat.eqb_neq in Last;split;[exact Phase|split;[lia|split;[exact Reads|reflexivity]]].
Qed.
Lemma warp_fold_waiting_values:forall state epoch lane,
 warp_fold_state_valid state->warp_fold_epoch state=epoch->lane<32->
 warp_fold_control_at(warp_fold_lanes state lane)=WarpFoldWaiting epoch->
 warp_fold_reads(warp_fold_lanes state lane)=indices lane /\
 warp_fold_values(warp_fold_lanes state lane)=warp_fold_expected epoch lane.
Proof.
 intros state epoch lane[_[Lanes _]]Epoch Lane Waiting.
 specialize(Lanes lane Lane);unfold warp_fold_lane_valid in Lanes;rewrite Waiting in Lanes;tauto.
Qed.
Theorem warp_fold_step_preserves_valid:forall config action state next,
 warp_fold_state_valid state->warp_fold_step families operation update config action state=Some next->
 warp_fold_state_valid next.
Proof.
 intros config action state next Valid Step.
 pose proof Valid as[Epoch[Lanes Published]];unfold warp_fold_step in Step.
 destruct(subgroup_configurationb config&&Nat.ltb 0 families)eqn:Config;[|discriminate];destruct action.
 - eapply warp_fold_local_preserves_valid;eassumption.
 - destruct(Nat.ltb(warp_fold_epoch state)(warp_fold_epochs families)&&warp_fold_all_waiting state)eqn:Ready;[|discriminate].
   injection Step as <-;apply Bool.andb_true_iff in Ready as[Bounded All];apply Nat.ltb_lt in Bounded.
   assert(Waiting:forall lane,lane<32->warp_fold_control_at(warp_fold_lanes state lane)=WarpFoldWaiting(warp_fold_epoch state)).
   { intros lane Lane;unfold warp_fold_all_waiting in All;apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
     unfold warp_fold_waiting_at in All;destruct(warp_fold_control_at(warp_fold_lanes state lane));try discriminate.
     apply Nat.eqb_eq in All;subst;reflexivity. }
   unfold warp_fold_state_valid;split;[cbn[warp_fold_exchange warp_fold_epoch];lia|split].
   + intros lane Lane.
     assert(Peer:warp_fold_peer(warp_fold_epoch state)lane<32).
     { apply subgroup_peer_in_range;[unfold warp_fold_stage;apply Nat.mod_upper_bound;lia|exact Lane]. }
     destruct(warp_fold_waiting_values _ _ _ Valid eq_refl Lane(Waiting lane Lane))as[Reads Values].
     destruct(warp_fold_waiting_values _ _ _ Valid eq_refl Peer(Waiting _ Peer))as[_ Received].
     cbn[warp_fold_exchange warp_fold_lanes warp_fold_epoch warp_fold_lane_valid warp_fold_control_at warp_fold_values warp_fold_reads].
     rewrite Received,warp_fold_expected_nth by(apply warp_fold_family_bound;exact Bounded).
     rewrite Nat.ltb_irrefl,Nat.eqb_refl.
     repeat split;try reflexivity;assumption.
   + intros result Value;cbn[warp_fold_exchange warp_fold_published]in Value.
     destruct(Published _ Value)as[Phase _];lia.
 - destruct(warp_fold_published state)as[value|]eqn:Value;[discriminate|].
   destruct(warp_fold_control_at(warp_fold_lanes state 0))eqn:Control;try discriminate.
   injection Step as <-;split;[exact Epoch|split;[exact Lanes|]].
   intros result Result;cbn[warp_fold_published]in Result;injection Result as <-.
   specialize(Lanes 0 ltac:(lia));unfold warp_fold_lane_valid in Lanes;rewrite Control in Lanes;tauto.
Qed.
Theorem warp_fold_reachable_valid:forall config state,
 warp_fold_reachable families operation update config(warp_fold_initial indices seeds)state->warp_fold_state_valid state.
Proof.
 intros config state Reach;induction Reach;[apply warp_fold_initial_valid|eapply warp_fold_step_preserves_valid;eassumption].
Qed.
(** The published list contains every family's complete source-ordered tree. *)
Theorem warp_fold_publication_exact:forall config state result,
 warp_fold_reachable families operation update config(warp_fold_initial indices seeds)state->
 warp_fold_published state=Some result->
 result=map(fun family=>warp_fold_value family 5 0)(seq 0 families).
Proof.
 intros config state result Reach Published.
 destruct(warp_fold_reachable_valid _ _ Reach)as[_[_ Value]].
 destruct(Value _ Published)as[_ Exact];rewrite Exact;unfold warp_fold_expected.
 apply map_ext_in;intros family Member;apply in_seq in Member.
 unfold warp_fold_family,warp_fold_epochs.
 replace(5*families/5)with families by(rewrite Nat.mul_comm,Nat.div_mul;lia).
 rewrite(proj2(Nat.ltb_lt _ _)(ltac:(lia):family<families));reflexivity.
Qed.

Definition warp_fold_locally_ready value:=match warp_fold_control_at value with
 | WarpFoldLoop _|WarpFoldReady _|WarpFoldExchanged _ _=>true|_=>false end.
Lemma warp_fold_valid_local_enabled:forall state lane,
 warp_fold_state_valid state->lane<32->
 warp_fold_locally_ready(warp_fold_lanes state lane)=true->exists next,warp_fold_local_step families operation update state lane=Some next.
Proof.
 intros state lane[_[Lanes _]]Lane Ready;specialize(Lanes lane Lane).
 unfold warp_fold_locally_ready in Ready;unfold warp_fold_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane).
 unfold warp_fold_lane_valid in Lanes;destruct(warp_fold_control_at(warp_fold_lanes state lane));try discriminate.
 - destruct remaining;eexists;reflexivity.
 - destruct Lanes as[Phase[Bounded _]];rewrite Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Bounded);eexists;reflexivity.
 - destruct Lanes as[Phase[Bounded _]];rewrite Phase,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Bounded);eexists;reflexivity.
Qed.
Theorem warp_fold_valid_progress:forall state,
 warp_fold_state_valid state->~warp_fold_finished state->
 exists action next,warp_fold_step families operation update subgroup_full32 action state=Some next.
Proof.
 intros state Valid Unfinished.
 assert(Config:subgroup_configurationb subgroup_full32&&Nat.ltb 0 families=true).
 { apply Bool.andb_true_iff;split;[apply subgroup_configurationb_exact;reflexivity|apply Nat.ltb_lt;exact families_positive]. }
 destruct(existsb(fun lane=>warp_fold_locally_ready(warp_fold_lanes state lane))subgroup_members)eqn:Enabled.
 - apply existsb_exists in Enabled as[lane[Member Ready]].
   destruct(warp_fold_valid_local_enabled state lane Valid ltac:(apply in_seq in Member;lia)Ready)as[next Step].
   exists(WarpFoldLocal lane),next;unfold warp_fold_step;rewrite Config;exact Step.
 - assert(Disabled:forall lane,lane<32->warp_fold_locally_ready(warp_fold_lanes state lane)=false).
   { intros lane Lane;destruct(warp_fold_locally_ready(warp_fold_lanes state lane))eqn:Ready;[|reflexivity].
     assert(Found:existsb(fun selected=>warp_fold_locally_ready(warp_fold_lanes state selected))subgroup_members=true).
     { apply existsb_exists;exists lane;split;[apply in_seq;lia|exact Ready]. } congruence. }
   pose proof Valid as[Epoch[Lanes Published]].
   pose proof(Disabled 0 ltac:(lia))as Zero;unfold warp_fold_locally_ready in Zero.
   destruct(warp_fold_control_at(warp_fold_lanes state 0))eqn:Control;try discriminate.
   + pose proof(Lanes 0 ltac:(lia))as Local;unfold warp_fold_lane_valid in Local;rewrite Control in Local.
     destruct Local as[Phase[Bounded _]].
     assert(All:warp_fold_all_waiting state=true).
     { apply forallb_forall;intros lane Member;apply in_seq in Member.
       pose proof(Disabled lane ltac:(lia))as NotReady;unfold warp_fold_locally_ready in NotReady.
       pose proof(Lanes lane ltac:(lia))as LaneValid;unfold warp_fold_lane_valid in LaneValid.
       unfold warp_fold_waiting_at;destruct(warp_fold_control_at(warp_fold_lanes state lane));try discriminate.
       - destruct LaneValid as[Same _];rewrite Same;apply Nat.eqb_refl.
       - destruct LaneValid as[Last _];lia. }
     exists WarpFoldRendezvous,(warp_fold_exchange state);unfold warp_fold_step;
     rewrite Config,All,Phase,(proj2(Nat.ltb_lt _ _)Bounded);reflexivity.
   + assert(All:forall lane,lane<32->warp_fold_control_at(warp_fold_lanes state lane)=WarpFoldDone).
     { intros lane Lane;pose proof(Disabled lane Lane)as NotReady;unfold warp_fold_locally_ready in NotReady.
       pose proof(Lanes lane Lane)as LaneValid;unfold warp_fold_lane_valid in LaneValid.
       pose proof(Lanes 0 ltac:(lia))as ZeroValid;unfold warp_fold_lane_valid in ZeroValid;rewrite Control in ZeroValid.
       destruct(warp_fold_control_at(warp_fold_lanes state lane));try discriminate;[|reflexivity].
       destruct LaneValid as[Phase[Bounded _]];destruct ZeroValid as[Last _];lia. }
     destruct(warp_fold_published state)as[value|]eqn:Value.
     * exfalso;apply Unfinished;split;[exact All|exists value;exact Value].
     * exists WarpFoldPublish,{|warp_fold_epoch:=warp_fold_epoch state;warp_fold_lanes:=warp_fold_lanes state;
         warp_fold_published:=Some(warp_fold_values(warp_fold_lanes state 0))|}.
       unfold warp_fold_step;rewrite Config,Value,Control;reflexivity.
Qed.
Theorem warp_fold_valid_completes:forall state,
 warp_fold_state_valid state->exists actions final,
 warp_fold_run subgroup_full32 actions state=Some final /\warp_fold_finished final.
Proof.
 intros state Valid.
 assert(Complete:forall work state,warp_fold_work state<=work->warp_fold_state_valid state->
  exists actions final,warp_fold_run subgroup_full32 actions state=Some final /\warp_fold_finished final).
 { induction work using lt_wf_ind;intros current Budget Invariant.
   destruct(warp_fold_finishedb current)eqn:Finished.
   - exists [],current;split;[reflexivity|apply warp_fold_finishedb_exact;exact Finished].
   - assert(Unfinished:~warp_fold_finished current)by(intro Done;apply warp_fold_finishedb_exact in Done;congruence).
     destruct(warp_fold_valid_progress _ Invariant Unfinished)as[action[next Step]].
     pose proof(warp_fold_step_work_decreases _ _ _ _ Step)as Less.
     destruct(H(warp_fold_work next)ltac:(lia)next(Nat.le_refl _)(warp_fold_step_preserves_valid _ _ _ _ Invariant Step))
      as[actions[final[Run Done]]].
     exists(action::actions),final;split;[|exact Done].
     cbn[warp_fold_run];rewrite Step;exact Run. }
 apply(Complete(warp_fold_work state)state(Nat.le_refl _)Valid).
Qed.
Theorem warp_fold_every_maximal_execution_finishes:forall state,
 warp_fold_reachable families operation update subgroup_full32(warp_fold_initial indices seeds)state->
 (forall action next,warp_fold_step families operation update subgroup_full32 action state<>Some next)->warp_fold_finished state.
Proof.
 intros state Reach Maximal;destruct(warp_fold_finishedb state)eqn:Finished.
 - apply warp_fold_finishedb_exact;exact Finished.
 - exfalso;destruct(warp_fold_valid_progress _(warp_fold_reachable_valid _ _ Reach)
     ltac:(intro Done;apply warp_fold_finishedb_exact in Done;congruence))as[action[next Step]].
   exact(Maximal _ _ Step).
Qed.
End Valid.
End Machine.
