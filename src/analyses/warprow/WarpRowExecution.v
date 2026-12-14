(** Reachability invariants and exact completion of one segmented warp row.
    Every lane's node is the source-ordered node of its residue, every lane
    closes each family with the source root, and the seeds of later families
    see exactly the earlier roots. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warprow Require Import WarpRowTree.
Import ListNotations.
Open Scope nat_scope.

Section Machine.
Variable kernel:warp_row_kernel.
Variable row:nat.
Notation levels:=(warp_row_levels kernel).
Notation families:=(warp_row_families kernel).
Notation width:=(warp_row_width levels).
Notation epochs:=(warp_row_epochs kernel).
Hypothesis kernel_ok:warp_row_kernel_ok kernel=true.

Lemma warp_row_levels_bound:levels<=5.
Proof. unfold warp_row_kernel_ok in kernel_ok;apply Bool.andb_true_iff in kernel_ok as[L _];apply Nat.leb_le;exact L. Qed.
Lemma warp_row_families_positive:0<families.
Proof. unfold warp_row_kernel_ok in kernel_ok;apply Bool.andb_true_iff in kernel_ok as[_ F];apply Nat.ltb_lt;exact F. Qed.

Definition warp_row_partial lane:=fold_left(fun values index=>warp_row_update kernel row lane index values)
 (warp_row_indices kernel)(warp_row_initial kernel).
Definition warp_row_leaves family roots lane:=warp_row_seed kernel row family lane(warp_row_partial lane)roots.
Fixpoint warp_row_expected_roots family:list Z:=match family with
 | O=>[]
 | S earlier=>warp_row_expected_roots earlier++
   [warp_row_root levels(warp_row_operation kernel earlier)(warp_row_leaves earlier(warp_row_expected_roots earlier))] end.
Definition warp_row_expected_node family level lane:=
 warp_row_lane_value levels(warp_row_operation kernel family)
  (warp_row_leaves family(warp_row_expected_roots family))level lane.
Definition warp_row_finished_lane lane entry:Prop:=
 warp_row_reads entry=warp_row_indices kernel /\warp_row_carries entry=warp_row_partial lane.
Definition warp_row_lane_valid epoch lane entry:Prop:=
 match warp_row_control_at entry with
 | WarpRowLoop remaining=>epoch=0 /\warp_row_reads entry++remaining=warp_row_indices kernel /\
   warp_row_carries entry=fold_left(fun values index=>warp_row_update kernel row lane index values)
    (warp_row_reads entry)(warp_row_initial kernel) /\warp_row_roots entry=[]
 | WarpRowSeed family=>family<families /\epoch=family*levels /\warp_row_finished_lane lane entry /\
   warp_row_roots entry=warp_row_expected_roots family
 | WarpRowReady epoch'|WarpRowWaiting epoch'=>epoch=epoch' /\epoch'<epochs /\warp_row_finished_lane lane entry /\
   warp_row_roots entry=warp_row_expected_roots(epoch'/levels) /\
   warp_row_node entry=warp_row_expected_node(epoch'/levels)(epoch' mod levels)lane
 | WarpRowExchanged epoch' received=>epoch=S epoch' /\epoch'<epochs /\warp_row_finished_lane lane entry /\
   warp_row_roots entry=warp_row_expected_roots(epoch'/levels) /\
   warp_row_node entry=warp_row_expected_node(epoch'/levels)(epoch' mod levels)lane /\
   received=warp_row_expected_node(epoch'/levels)(epoch' mod levels)(warp_row_peer levels(epoch' mod levels)lane)
 | WarpRowClose family=>family<families /\epoch=S family*levels /\warp_row_finished_lane lane entry /\
   warp_row_roots entry=warp_row_expected_roots family /\
   warp_row_node entry=warp_row_expected_node family levels lane
 | WarpRowFinal|WarpRowDone=>epoch=epochs /\warp_row_finished_lane lane entry /\
   warp_row_roots entry=warp_row_expected_roots families end.
Definition warp_row_state_valid state:Prop:=
 warp_row_epoch state<=epochs /\
 forall lane,lane<width->warp_row_lane_valid(warp_row_epoch state)lane(warp_row_lanes state lane).

Lemma warp_row_set_selected:forall lanes lane value,warp_row_set_lane lanes lane value lane=value.
Proof. intros;unfold warp_row_set_lane;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma warp_row_set_other:forall lanes lane value other,other<>lane->warp_row_set_lane lanes lane value other=lanes other.
Proof. intros;unfold warp_row_set_lane;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.

Lemma warp_row_epoch_split:forall family level,level<levels->
 (family*levels+level)/levels=family /\(family*levels+level)mod levels=level.
Proof.
 intros family level Level;split.
 - rewrite Nat.add_comm,Nat.div_add by lia;rewrite Nat.div_small by exact Level;reflexivity.
 - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact Level.
Qed.
Lemma warp_row_epoch_decompose:forall epoch,epoch<epochs->
 epoch/levels<families /\epoch mod levels<levels /\epoch=epoch/levels*levels+epoch mod levels.
Proof.
 intros epoch Epoch;unfold warp_row_epochs in Epoch.
 assert(Levels:0<levels)by(destruct levels;[lia|lia]).
 split;[apply Nat.Div0.div_lt_upper_bound;lia|split;[apply Nat.mod_upper_bound;lia|]].
 rewrite Nat.mul_comm;apply Nat.div_mod;lia.
Qed.
(** The control after a completed level is valid at the matching epoch. *)
Lemma warp_row_after_valid:forall family level lane entry,
 family<families->level<=levels->lane<width->
 warp_row_finished_lane lane entry->warp_row_roots entry=warp_row_expected_roots family->
 warp_row_node entry=warp_row_expected_node family level lane->
 warp_row_control_at entry=warp_row_after kernel family level->
 warp_row_lane_valid(family*levels+level)lane entry.
Proof.
 intros family level lane entry Family Level Lane Finished Roots Node Control.
 destruct Finished as[Reads Carries].
 unfold warp_row_lane_valid,warp_row_finished_lane;rewrite Control;unfold warp_row_after.
 destruct(level<?levels)eqn:Less.
 - apply Nat.ltb_lt in Less;destruct(warp_row_epoch_split family level Less)as[Div Mod].
   rewrite Div,Mod;repeat split;try assumption.
   unfold warp_row_epochs;nia.
 - apply Nat.ltb_ge in Less;assert(Same:level=levels)by lia;subst level.
   repeat split;try assumption;lia.
Qed.

Lemma warp_row_partial_reads:forall lane entry,
 warp_row_reads entry=warp_row_indices kernel->
 warp_row_carries entry=fold_left(fun values index=>warp_row_update kernel row lane index values)
  (warp_row_reads entry)(warp_row_initial kernel)->
 warp_row_finished_lane lane entry.
Proof. intros lane entry Reads Carries;split;[exact Reads|rewrite Carries,Reads;reflexivity]. Qed.

Lemma warp_row_initial_valid:warp_row_state_valid(warp_row_start kernel).
Proof. split;[cbn;lia|intros lane Lane;cbn;repeat split;reflexivity]. Qed.

Lemma warp_row_replace_valid:forall state lane value,
 warp_row_state_valid state->lane<width->warp_row_lane_valid(warp_row_epoch state)lane value->
 warp_row_state_valid(warp_row_with_lane state lane value).
Proof.
 intros state lane value[Epoch Lanes]Lane Valid;split;[exact Epoch|].
 intros other Other;cbn[warp_row_with_lane warp_row_epoch warp_row_lanes].
 destruct(Nat.eq_dec other lane)as[->|Different].
 - rewrite warp_row_set_selected;exact Valid.
 - rewrite warp_row_set_other by exact Different;apply Lanes;exact Other.
Qed.

Lemma warp_row_local_preserves_valid:forall state lane next,
 warp_row_state_valid state->warp_row_local_step kernel row state lane=Some next->warp_row_state_valid next.
Proof.
 intros state lane next Valid Step;unfold warp_row_local_step in Step.
 destruct(lane<?width)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
 pose proof(proj2 Valid lane Lane)as Entry.
 destruct(warp_row_lanes state lane)as[control carries node roots reads]eqn:Old.
 cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Step.
 unfold warp_row_lane_valid in Entry;cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Entry|-*.
 unfold warp_row_finished_lane in Entry;cbn[warp_row_reads warp_row_carries]in Entry.
 destruct control as[remaining|family|epoch|epoch|epoch received|family| |];try discriminate.
 - destruct remaining as[|index rest];injection Step as <-;apply warp_row_replace_valid;try assumption;
   unfold warp_row_lane_valid,warp_row_finished_lane;cbn.
   + destruct Entry as[Epoch[Reads[Carries Roots]]];rewrite app_nil_r in Reads.
     pose proof warp_row_families_positive as Positive.
     repeat split;try assumption;try lia;[rewrite Carries,Reads;reflexivity].
   + destruct Entry as[Epoch[Reads[Carries Roots]]].
     repeat split;try assumption;[rewrite <-app_assoc;exact Reads|rewrite fold_left_app,Carries;reflexivity].
 - destruct(family<?families)eqn:Family;[apply Nat.ltb_lt in Family|discriminate].
   injection Step as <-;apply warp_row_replace_valid;try assumption.
   destruct Entry as[_[Epoch[[Reads Carries]Roots]]].
   rewrite Epoch,<-(Nat.add_0_r(family*levels)).
   apply warp_row_after_valid;[exact Family|lia|exact Lane|split;cbn;assumption|cbn;exact Roots| |reflexivity].
   cbn[warp_row_node warp_row_lane_with];unfold warp_row_expected_node;rewrite warp_row_lane_value_initial by exact Lane.
   unfold warp_row_leaves;rewrite Carries,Roots;reflexivity.
 - destruct(Nat.eqb epoch(warp_row_epoch state)&&(epoch<?epochs))eqn:Guard;[|discriminate].
   injection Step as <-;apply warp_row_replace_valid;try assumption;unfold warp_row_lane_valid;cbn;exact Entry.
 - destruct(Nat.eqb(S epoch)(warp_row_epoch state)&&(epoch<?epochs))eqn:Guard;[|discriminate].
   apply Bool.andb_true_iff in Guard as[Same Bounded];apply Nat.eqb_eq in Same;apply Nat.ltb_lt in Bounded.
   injection Step as <-;apply warp_row_replace_valid;try assumption.
   destruct Entry as[Epoch[_[[Reads Carries][Roots[Node Received]]]]].
   destruct(warp_row_epoch_decompose epoch Bounded)as[Family[Level Split]].
   rewrite Epoch;replace(S epoch)with(epoch/levels*levels+S(epoch mod levels))by lia.
   apply warp_row_after_valid;[exact Family|lia|exact Lane|split;cbn;assumption|cbn;exact Roots| |reflexivity].
   cbn[warp_row_node warp_row_lane_with];rewrite Node,Received;unfold warp_row_expected_node.
   apply warp_row_combine_level;[apply warp_row_levels_bound|exact Level|exact Lane].
 - injection Step as <-;apply warp_row_replace_valid;try assumption.
   destruct Entry as[Family[Epoch[[Reads Carries][Roots Node]]]].
   destruct(S family<?families)eqn:Next;unfold warp_row_lane_valid,warp_row_finished_lane;cbn.
   + apply Nat.ltb_lt in Next;repeat split;try assumption;try lia.
     rewrite Roots,Node;cbn[warp_row_expected_roots];unfold warp_row_expected_node;rewrite warp_row_all_lanes_root;reflexivity.
   + apply Nat.ltb_ge in Next;assert(Last:S family=families)by lia.
     repeat split;try assumption;try(unfold warp_row_epochs;rewrite <-Last;cbn in Epoch|-*;lia).
     rewrite <-Last,Roots,Node;cbn[warp_row_expected_roots];unfold warp_row_expected_node;rewrite warp_row_all_lanes_root;reflexivity.
Qed.

Lemma warp_row_waiting_entry:forall state lane,
 warp_row_state_valid state->lane<width->warp_row_all_waiting levels state=true->
 exists carries node roots reads,warp_row_lanes state lane=
  {|warp_row_control_at:=WarpRowWaiting(warp_row_epoch state);warp_row_carries:=carries;warp_row_node:=node;
    warp_row_roots:=roots;warp_row_reads:=reads|}.
Proof.
 intros state lane Valid Lane All;unfold warp_row_all_waiting in All.
 apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
 unfold warp_row_waiting_at in All;destruct(warp_row_lanes state lane)as[control carries node roots reads].
 cbn in All;destruct control;try discriminate;apply Nat.eqb_eq in All;subst;eauto.
Qed.

Theorem warp_row_step_preserves_valid:forall action state next,
 warp_row_state_valid state->warp_row_step kernel row action state=Some next->warp_row_state_valid next.
Proof.
 intros action state next Valid Step;unfold warp_row_step in Step;rewrite kernel_ok in Step;destruct action.
 - eapply warp_row_local_preserves_valid;eassumption.
 - destruct((warp_row_epoch state<?epochs)&&warp_row_all_waiting levels state)eqn:Ready;[|discriminate].
   apply Bool.andb_true_iff in Ready as[Bounded All];apply Nat.ltb_lt in Bounded;injection Step as <-.
   split;[cbn;lia|intros lane Lane;cbn[warp_row_exchange warp_row_epoch warp_row_lanes]].
   destruct(warp_row_waiting_entry _ _ Valid Lane All)as[carries[node[roots[reads Entry]]]].
   pose proof(proj2 Valid lane Lane)as LaneValid;rewrite Entry in LaneValid|-*.
   unfold warp_row_lane_valid in LaneValid|-*;cbn in LaneValid|-*.
   destruct LaneValid as[_[_[Finished[Roots Node]]]].
   destruct(warp_row_epoch_decompose _ Bounded)as[_[Level _]].
   pose proof(warp_row_peer_in_segment levels _ lane warp_row_levels_bound Level Lane)as Peer.
   destruct(warp_row_waiting_entry _ _ Valid Peer All)as[pc[pn[pr[pd PeerEntry]]]].
   pose proof(proj2 Valid _ Peer)as PeerValid;rewrite PeerEntry in PeerValid|-*.
   unfold warp_row_lane_valid in PeerValid;cbn in PeerValid|-*.
   destruct PeerValid as[_[_[_[_ PeerNode]]]].
   repeat split;try assumption;try lia;[exact(proj1 Finished)|exact(proj2 Finished)].
 - unfold warp_row_publish_step in Step.
   destruct(lane<?width)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
   pose proof(proj2 Valid lane Lane)as Entry.
   destruct(warp_row_lanes state lane)as[control carries node roots reads]eqn:Old.
 cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Step.
   cbn in Step;destruct control;try discriminate;injection Step as <-.
   apply warp_row_replace_valid;try assumption;unfold warp_row_lane_valid in Entry|-*;cbn in Entry|-*;exact Entry.
Qed.

Inductive warp_row_reachable initial:warp_row_state->Prop:=
 | WarpRowInitial:warp_row_reachable initial initial
 | WarpRowAdvance:forall state action next,warp_row_reachable initial state->
   warp_row_step kernel row action state=Some next->warp_row_reachable initial next.
Theorem warp_row_reachable_valid:forall state,warp_row_reachable(warp_row_start kernel)state->warp_row_state_valid state.
Proof.
 intros state Reach;induction Reach;[apply warp_row_initial_valid|].
 eapply warp_row_step_preserves_valid;eassumption.
Qed.

(** Work measure: every step strictly decreases it. *)
Definition warp_row_control_work control:nat:=match control with
 | WarpRowLoop remaining=>List.length remaining+4*epochs+3*families+3
 | WarpRowSeed family=>4*(epochs-family*levels)+3*(families-family)+1
 | WarpRowReady epoch=>4*(epochs-epoch)+3*(families-epoch/levels)
 | WarpRowWaiting epoch=>4*(epochs-epoch)+3*(families-epoch/levels)-1
 | WarpRowExchanged epoch _=>4*(epochs-epoch)+3*(families-epoch/levels)-2
 | WarpRowClose family=>4*(epochs-S family*levels)+3*(families-family)-1
 | WarpRowFinal=>1
 | WarpRowDone=>0 end.
Definition warp_row_work state:nat:=
 fold_right Nat.add 0(map(fun lane=>warp_row_control_work(warp_row_control_at(warp_row_lanes state lane)))(warp_row_members levels)).
Lemma warp_row_sum_one_changed:forall(members:list nat)(old new:nat->nat)selected,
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
Lemma warp_row_sum_le:forall(members:list nat)(old new:nat->nat),
 (forall lane,In lane members->new lane<=old lane)->
 fold_right Nat.add 0(map new members)<=fold_right Nat.add 0(map old members).
Proof.
 induction members;intros;cbn;[lia|].
 assert(Head:new a<=old a)by(apply H;left;reflexivity).
 specialize(IHmembers old new ltac:(intros;apply H;right;assumption));lia.
Qed.
Lemma warp_row_sum_strict:forall(members:list nat)(old new:nat->nat),
 members<>[]->(forall lane,In lane members->new lane<old lane)->
 fold_right Nat.add 0(map new members)<fold_right Nat.add 0(map old members).
Proof.
 intros[|head rest]old new Nonempty Less;[contradiction|];cbn.
 assert(Head:new head<old head)by(apply Less;left;reflexivity).
 pose proof(warp_row_sum_le rest old new ltac:(intros;apply Nat.lt_le_incl,Less;right;assumption));lia.
Qed.
Lemma warp_row_replace_work:forall state lane value,
 lane<width->
 warp_row_control_work(warp_row_control_at value)<warp_row_control_work(warp_row_control_at(warp_row_lanes state lane))->
 warp_row_work(warp_row_with_lane state lane value)<warp_row_work state.
Proof.
 intros state lane value Lane Less;unfold warp_row_work.
 apply(warp_row_sum_one_changed _ _ _ lane);[apply in_seq;lia|apply seq_NoDup| |];
 cbn[warp_row_with_lane warp_row_lanes].
 - intros other Different;rewrite warp_row_set_other by exact Different;reflexivity.
 - rewrite warp_row_set_selected;exact Less.
Qed.
Lemma warp_row_after_work:forall family level,family<families->level<=levels->
 warp_row_control_work(warp_row_after kernel family level)<=4*(epochs-(family*levels+level))+3*(families-family).
Proof.
 intros family level Family Level;unfold warp_row_after.
 destruct(level<?levels)eqn:Less;cbn[warp_row_control_work].
 - apply Nat.ltb_lt in Less;destruct(warp_row_epoch_split family level Less)as[Div _];rewrite Div;lia.
 - apply Nat.ltb_ge in Less;assert(Same:level=levels)by lia;subst;cbn[Nat.mul];lia.
Qed.

Theorem warp_row_step_work_decreases:forall action state next,
 warp_row_state_valid state->warp_row_step kernel row action state=Some next->warp_row_work next<warp_row_work state.
Proof.
 intros action state next Valid Step;unfold warp_row_step in Step;rewrite kernel_ok in Step.
 pose proof warp_row_families_positive as Positive.
 destruct action as[lane| |lane].
 - unfold warp_row_local_step in Step.
   destruct(lane<?width)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
   pose proof(proj2 Valid lane Lane)as Entry.
   destruct(warp_row_lanes state lane)as[control carries node roots reads]eqn:Old.
 cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Step.
   unfold warp_row_lane_valid in Entry;cbn in Entry.
   destruct control as[remaining|family|epoch|epoch|epoch received|family| |];try discriminate;
   [destruct remaining as[|index rest]| | | | ];try(injection Step as <-);
   try(apply warp_row_replace_work;[exact Lane|rewrite Old;cbn[warp_row_control_at warp_row_lane_with]]).
   + cbn[warp_row_control_work List.length Nat.mul];lia.
   + cbn[warp_row_control_work List.length];lia.
   + destruct(family<?families)eqn:Family;[apply Nat.ltb_lt in Family|discriminate].
     injection Step as <-;apply warp_row_replace_work;[exact Lane|rewrite Old;cbn[warp_row_control_at warp_row_lane_with]].
     pose proof(warp_row_after_work family 0 Family ltac:(lia))as After.
     cbn[warp_row_control_work];destruct Entry as[_[Epoch _]].
     assert(family*levels<=epochs)by(unfold warp_row_epochs;nia);lia.
   + destruct(Nat.eqb epoch(warp_row_epoch state)&&(epoch<?epochs))eqn:Guard;[|discriminate].
     injection Step as <-;apply warp_row_replace_work;[exact Lane|rewrite Old;cbn[warp_row_control_at warp_row_lane_with]].
     cbn[warp_row_control_work];apply Bool.andb_true_iff in Guard as[_ Bounded];apply Nat.ltb_lt in Bounded.
     destruct(warp_row_epoch_decompose epoch Bounded)as[Family _];lia.
   + destruct(Nat.eqb(S epoch)(warp_row_epoch state)&&(epoch<?epochs))eqn:Guard;[|discriminate].
     apply Bool.andb_true_iff in Guard as[_ Bounded];apply Nat.ltb_lt in Bounded.
     injection Step as <-;apply warp_row_replace_work;[exact Lane|rewrite Old;cbn[warp_row_control_at warp_row_lane_with]].
     destruct(warp_row_epoch_decompose epoch Bounded)as[Family[Level Split]].
     pose proof(warp_row_after_work(epoch/levels)(S(epoch mod levels))Family ltac:(lia))as After.
     cbn[warp_row_control_work].
     replace(epoch/levels*levels+S(epoch mod levels))with(S epoch)in After by lia;lia.
   + cbn[warp_row_control_work].
     destruct Entry as[Family[Epoch _]].
     assert(Bound:S family*levels<=epochs)by(unfold warp_row_epochs;nia).
     destruct(S family<?families)eqn:Next;cbn[warp_row_control_work];[apply Nat.ltb_lt in Next|apply Nat.ltb_ge in Next];lia.
 - destruct((warp_row_epoch state<?epochs)&&warp_row_all_waiting levels state)eqn:Ready;[|discriminate].
   apply Bool.andb_true_iff in Ready as[Bounded All];apply Nat.ltb_lt in Bounded;injection Step as <-.
   unfold warp_row_work;apply warp_row_sum_strict;[unfold warp_row_members,warp_row_width;
    destruct(Nat.pow 2 levels)eqn:Width;[pose proof(Nat.pow_nonzero 2 levels ltac:(lia));contradiction|discriminate]|].
   intros lane Member;apply in_seq in Member.
   destruct(warp_row_waiting_entry state lane Valid ltac:(lia)All)as[carries[node[roots[reads Entry]]]].
   cbn[warp_row_exchange warp_row_lanes warp_row_lane_with warp_row_control_at];rewrite Entry;cbn[warp_row_control_at warp_row_control_work].
   destruct(warp_row_epoch_decompose _ Bounded)as[Family _];lia.
 - unfold warp_row_publish_step in Step.
   destruct(lane<?width)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
   destruct(warp_row_lanes state lane)as[control carries node roots reads]eqn:Old.
 cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Step.
   cbn in Step;destruct control;try discriminate;injection Step as <-.
   apply warp_row_replace_work;[exact Lane|rewrite Old;cbn;lia].
Qed.

Definition warp_row_finishedb state:=
 forallb(fun lane=>match warp_row_control_at(warp_row_lanes state lane)with WarpRowDone=>true|_=>false end)(warp_row_members levels).
Lemma warp_row_finishedb_exact:forall state,warp_row_finishedb state=true<->warp_row_finished levels state.
Proof.
 intros state;unfold warp_row_finishedb,warp_row_finished;split.
 - intros All lane Lane;apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
   destruct(warp_row_control_at(warp_row_lanes state lane));try discriminate;reflexivity.
 - intros All;apply forallb_forall;intros lane Member;apply in_seq in Member;rewrite All by lia;reflexivity.
Qed.
Definition warp_row_locally_ready epoch entry:=match warp_row_control_at entry with
 | WarpRowWaiting _|WarpRowDone=>false
 | WarpRowReady epoch'=>Nat.eqb epoch' epoch
 | _=>true end.
Lemma warp_row_valid_local_enabled:forall state lane,warp_row_state_valid state->lane<width->
 warp_row_locally_ready(warp_row_epoch state)(warp_row_lanes state lane)=true->
 exists action next,warp_row_step kernel row action state=Some next.
Proof.
 intros state lane Valid Lane Ready;pose proof(proj2 Valid lane Lane)as Entry.
 unfold warp_row_locally_ready in Ready.
 destruct(warp_row_lanes state lane)as[control carries node roots reads]eqn:Old.
 unfold warp_row_lane_valid in Entry;cbn in Entry,Ready.
 unfold warp_row_step;rewrite kernel_ok.
 destruct control as[remaining|family|epoch|epoch|epoch received|family| |];try discriminate.
 - exists(WarpRowLocal lane);unfold warp_row_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at].
   destruct remaining;eexists;reflexivity.
 - exists(WarpRowLocal lane);unfold warp_row_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at].
   destruct Entry as[Family _];rewrite(proj2(Nat.ltb_lt _ _)Family);eexists;reflexivity.
 - exists(WarpRowLocal lane);unfold warp_row_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at].
   destruct Entry as[Same[Bounded _]];apply Nat.eqb_eq in Ready;subst.
   rewrite Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Bounded);eexists;reflexivity.
 - exists(WarpRowLocal lane);unfold warp_row_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at].
   destruct Entry as[Same[Bounded _]];rewrite Same,Nat.eqb_refl,(proj2(Nat.ltb_lt _ _)Bounded);eexists;reflexivity.
 - exists(WarpRowLocal lane);unfold warp_row_local_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at];eexists;reflexivity.
 - exists(WarpRowPublish lane);unfold warp_row_publish_step;rewrite(proj2(Nat.ltb_lt _ _)Lane),Old;cbn[warp_row_control_at];eexists;reflexivity.
Qed.
Theorem warp_row_valid_progress:forall state,warp_row_state_valid state->
 warp_row_finishedb state=true \/exists action next,warp_row_step kernel row action state=Some next.
Proof.
 intros state Valid.
 destruct(existsb(fun lane=>warp_row_locally_ready(warp_row_epoch state)(warp_row_lanes state lane))(warp_row_members levels))eqn:Some.
 - right;apply existsb_exists in Some as[lane[Member Ready]];apply in_seq in Member.
   exact(warp_row_valid_local_enabled state lane Valid ltac:(lia) Ready).
 - assert(Blocked:forall lane,lane<width->warp_row_locally_ready(warp_row_epoch state)(warp_row_lanes state lane)=false).
   { intros lane Lane;destruct(warp_row_locally_ready _ _)eqn:Ready;[|reflexivity].
     assert(In lane(warp_row_members levels))by(apply in_seq;lia).
     assert(existsb(fun lane=>warp_row_locally_ready(warp_row_epoch state)(warp_row_lanes state lane))(warp_row_members levels)=true)
      by(apply existsb_exists;eauto);congruence. }
   destruct(warp_row_finishedb state)eqn:Finished;[left;reflexivity|right].
   assert(Shape:forall lane,lane<width->
    warp_row_control_at(warp_row_lanes state lane)=WarpRowWaiting(warp_row_epoch state) /\warp_row_epoch state<epochs \/
    warp_row_control_at(warp_row_lanes state lane)=WarpRowDone /\warp_row_epoch state=epochs).
   { intros lane Lane;pose proof(Blocked lane Lane)as NotReady;pose proof(proj2 Valid lane Lane)as Entry.
     unfold warp_row_locally_ready in NotReady;unfold warp_row_lane_valid in Entry.
     destruct(warp_row_control_at(warp_row_lanes state lane));try discriminate.
     - apply Nat.eqb_neq in NotReady;destruct Entry as[Same _];congruence.
     - left;destruct Entry as[Same[Bounded _]];subst;auto.
     - right;destruct Entry as[Same _];auto. }
   assert(Exists:exists lane,lane<width /\warp_row_control_at(warp_row_lanes state lane)<>WarpRowDone).
   { destruct(existsb(fun lane=>match warp_row_control_at(warp_row_lanes state lane)with WarpRowDone=>false|_=>true end)
      (warp_row_members levels))eqn:Found.
     - apply existsb_exists in Found as[lane[Member NotDone]];apply in_seq in Member.
       exists lane;split;[lia|destruct(warp_row_control_at _);try discriminate;congruence].
     - exfalso;assert(warp_row_finishedb state=true);[|congruence].
       unfold warp_row_finishedb;apply forallb_forall;intros lane Member.
       assert(Not:existsb(fun lane=>match warp_row_control_at(warp_row_lanes state lane)with WarpRowDone=>false|_=>true end)
        (warp_row_members levels)=false)by exact Found.
       destruct(warp_row_control_at(warp_row_lanes state lane))eqn:Control;try reflexivity;
       assert(existsb(fun lane=>match warp_row_control_at(warp_row_lanes state lane)with WarpRowDone=>false|_=>true end)
        (warp_row_members levels)=true)by(apply existsb_exists;exists lane;rewrite Control;auto);congruence. }
   destruct Exists as[pending[Pending NotDone]].
   destruct(Shape pending Pending)as[[_ Bounded]|[Done _]];[|contradiction].
   exists WarpRowRendezvous;unfold warp_row_step;rewrite kernel_ok.
   assert(All:warp_row_all_waiting levels state=true).
   { unfold warp_row_all_waiting;apply forallb_forall;intros lane Member;apply in_seq in Member.
     destruct(Shape lane ltac:(lia))as[[Waiting _]|[_ Epoch]];[|lia].
     unfold warp_row_waiting_at;rewrite Waiting;apply Nat.eqb_refl. }
   rewrite(proj2(Nat.ltb_lt _ _)Bounded),All;eexists;reflexivity.
Qed.

Fixpoint warp_row_run actions state:=match actions with
 | []=>Some state
 | action::rest=>match warp_row_step kernel row action state with Some next=>warp_row_run rest next|None=>None end end.
Theorem warp_row_valid_completes:forall state,warp_row_state_valid state->
 exists actions final,warp_row_run actions state=Some final /\warp_row_finished levels final.
Proof.
 intros state;remember(warp_row_work state)as work eqn:Work;revert state Work.
 induction work as[work IH]using lt_wf_ind;intros state Work Valid.
 destruct(warp_row_valid_progress state Valid)as[Finished|[action[next Step]]].
 - exists[],state;split;[reflexivity|apply warp_row_finishedb_exact;exact Finished].
 - pose proof(warp_row_step_work_decreases _ _ _ Valid Step)as Less.
   destruct(IH(warp_row_work next)ltac:(lia)next eq_refl(warp_row_step_preserves_valid _ _ _ Valid Step))
    as[actions[final[Run Finished]]].
   exists(action::actions),final;split;[cbn;rewrite Step;exact Run|exact Finished].
Qed.
Theorem warp_row_every_maximal_execution_finishes:forall state,
 warp_row_state_valid state->(forall action next,warp_row_step kernel row action state<>Some next)->
 warp_row_finished levels state.
Proof.
 intros state Valid Maximal;destruct(warp_row_valid_progress state Valid)as[Finished|[action[next Step]]].
 - apply warp_row_finishedb_exact;exact Finished.
 - exfalso;exact(Maximal _ _ Step).
Qed.
(** A lane publishes only once it holds every source root. *)
Theorem warp_row_publish_roots:forall state lane next,
 warp_row_state_valid state->warp_row_step kernel row(WarpRowPublish lane)state=Some next->
 lane<width /\warp_row_control_at(warp_row_lanes state lane)=WarpRowFinal /\
 warp_row_roots(warp_row_lanes state lane)=warp_row_expected_roots families.
Proof.
 intros state lane next Valid Step;unfold warp_row_step in Step;rewrite kernel_ok in Step;unfold warp_row_publish_step in Step.
 destruct(lane<?width)eqn:Lane;[apply Nat.ltb_lt in Lane|discriminate].
 pose proof(proj2 Valid lane Lane)as Entry;unfold warp_row_lane_valid in Entry.
 destruct(warp_row_control_at(warp_row_lanes state lane))eqn:Control;try discriminate.
 split;[exact Lane|split;[reflexivity|exact(proj2(proj2 Entry))]].
Qed.
End Machine.
