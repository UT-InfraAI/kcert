(** Complete launch composition for segmented warp rows. Rows share
    immutable inputs; every lane publishes the source words at the columns it
    owns, and the owned columns of all lanes and rows partition the output.
    Arbitrary interleavings give the same bytes at every address. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence OrderedWarpFold OrderedWarpRow.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.warprow Require Import WarpRowTree WarpRowExecution.
Import ListNotations.
Open Scope nat_scope.

Section Launch.
Variable kernel:warp_row_kernel.
Variable columns active:nat.
Notation levels:=(warp_row_levels kernel).
Notation width:=(warp_row_width levels).
Hypothesis kernel_ok:warp_row_kernel_ok kernel=true.
Hypothesis columns_whole:columns mod width=0.
Let initial:=warp_row_launch_initial kernel.

Lemma warp_row_width_positive:0<width.
Proof. unfold warp_row_width;pose proof(Nat.pow_nonzero 2 levels ltac:(lia));lia. Qed.
Definition warp_row_lane_outputs row lane:=map(fun column=>row*columns+column)(warp_row_owned levels columns lane).
Definition warp_row_done state row lane:=
 match warp_row_control_at(warp_row_lanes(warp_row_rows state row)lane)with WarpRowDone=>true|_=>false end.
Definition warp_row_source_words row:=warp_row_finish kernel row(warp_row_expected_roots kernel row(warp_row_families kernel)).
Definition warp_row_source_payload(payload:nat->list Z->list Z)output:=payload output(warp_row_source_words(output/columns)).

Lemma warp_row_owned_bound:forall lane column,lane<width->In column(warp_row_owned levels columns lane)->
 column<columns /\column mod width=lane.
Proof.
 intros lane column Lane Member;unfold warp_row_owned in Member;apply in_map_iff in Member as[k[<- Inside]].
 apply in_seq in Inside;pose proof warp_row_width_positive as Positive.
 assert(Whole:columns=width*(columns/width))by(rewrite(Nat.div_mod columns width)at 1 by lia;rewrite columns_whole;lia).
 split;[nia|].
 replace(lane+width*k)with(lane+k*width)by lia;rewrite Nat.Div0.mod_add;apply Nat.mod_small;exact Lane.
Qed.
Lemma warp_row_owned_nodup:forall lane,NoDup(warp_row_owned levels columns lane).
Proof.
 intros lane;unfold warp_row_owned;apply NoDup_map_inv with(f:=fun column=>(column-lane)/width).
 rewrite map_map;pose proof warp_row_width_positive as Positive.
 replace(map(fun k=>(lane+width*k-lane)/width)(seq 0(columns/width)))with(seq 0(columns/width));[apply seq_NoDup|].
 rewrite <-(map_id(seq 0 _))at 1;apply map_ext;intros k.
 replace(lane+width*k-lane)with(k*width)by lia;rewrite Nat.div_mul by lia;reflexivity.
Qed.
Lemma warp_row_owned_complete:forall column,column<columns->In column(warp_row_owned levels columns(column mod width)).
Proof.
 intros column Column;pose proof warp_row_width_positive as Positive;unfold warp_row_owned.
 apply in_map_iff;exists(column/width);split.
 - rewrite(Nat.div_mod column width)at 3 by lia;lia.
 - apply in_seq;split;[lia|].
   assert(Whole:columns=width*(columns/width))by(rewrite(Nat.div_mod columns width)at 1 by lia;rewrite columns_whole;lia).
   cbn;apply Nat.Div0.div_lt_upper_bound;nia.
Qed.
Lemma warp_row_lane_output_row:forall row lane output,lane<width->In output(warp_row_lane_outputs row lane)->
 output/columns=row /\output mod columns mod width=lane.
Proof.
 intros row lane output Lane Member;unfold warp_row_lane_outputs in Member;apply in_map_iff in Member as[column[<- Inside]].
 destruct(warp_row_owned_bound _ _ Lane Inside)as[Column Mod].
 split.
 - symmetry;apply Nat.div_unique with(r:=column);lia.
 - replace((row*columns+column)mod columns)with column;[exact Mod|].
   apply Nat.mod_unique with(q:=row);lia.
Qed.

(** Launch validity: every active row is valid; the log holds, once each,
    the outputs of the lanes that are done, with the source words. *)
Definition warp_row_launch_valid state:Prop:=
 (forall row,row<active->warp_row_state_valid kernel row(warp_row_rows state row)) /\
 (forall row,active<=row->warp_row_rows state row=warp_row_start kernel) /\
 NoDup(map fst(warp_row_write_log state)) /\
 (forall output,In output(map fst(warp_row_write_log state))<->
  exists row lane,row<active /\lane<width /\warp_row_done state row lane=true /\In output(warp_row_lane_outputs row lane)) /\
 Forall(fun entry=>snd entry=warp_row_source_words(fst entry/columns))(warp_row_write_log state).

Lemma warp_row_launch_initial_valid:warp_row_launch_valid initial.
Proof.
 split;[intros;apply warp_row_initial_valid;exact kernel_ok|].
 split;[intros;reflexivity|].
 split;[constructor|split;[|constructor]].
 intros output;split;[intros[]|intros[row[lane[_[_[Done _]]]]]].
 unfold warp_row_done in Done;cbn in Done;discriminate.
Qed.

Inductive warp_row_launch_reachable:warp_row_launch_state->Prop:=
 | WarpRowLaunchInitial:warp_row_launch_reachable initial
 | WarpRowLaunchAdvance:forall state row action next,warp_row_launch_reachable state->
   warp_row_launch_step kernel columns active row action state=Some next->warp_row_launch_reachable next.

Lemma warp_row_set_row_selected:forall rows selected value,warp_row_set_row rows selected value selected=value.
Proof. intros;unfold warp_row_set_row;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma warp_row_set_row_other:forall rows selected value other,other<>selected->warp_row_set_row rows selected value other=rows other.
Proof. intros;unfold warp_row_set_row;rewrite(proj2(Nat.eqb_neq _ _)H);reflexivity. Qed.

Definition warp_row_lane_done(state:warp_row_state)lane:=
 match warp_row_control_at(warp_row_lanes state lane)with WarpRowDone=>true|_=>false end.
(** A non-publication step changes no lane's done status. *)
Lemma warp_row_nonpublish_done:forall row action state next lane,
 (forall published,action<>WarpRowPublish published)->warp_row_step kernel row action state=Some next->lane<width->
 warp_row_lane_done next lane=warp_row_lane_done state lane.
Proof.
 intros row action state next lane NotPublish Step Lane;unfold warp_row_step in Step;rewrite kernel_ok in Step.
 destruct action as[selected| |selected];[| |exfalso;exact(NotPublish selected eq_refl)].
 - unfold warp_row_local_step in Step;destruct(selected<?width);[|discriminate].
   unfold warp_row_lane_done.
   destruct(Nat.eq_dec lane selected)as[->|Different].
   + destruct(warp_row_lanes state selected)as[control carries node roots reads]eqn:Old.
     cbn[warp_row_control_at warp_row_carries warp_row_node warp_row_roots warp_row_reads]in Step.
     destruct control as[[|index rest]|family|epoch|epoch|epoch received|family| |];try discriminate;
     repeat match type of Step with context[if ?guard then _ else _]=>destruct guard end;try discriminate;
     injection Step as <-;cbn[warp_row_with_lane warp_row_lanes];rewrite warp_row_set_selected;cbn;try reflexivity;
     unfold warp_row_after;destruct(_<?_);reflexivity.
   + destruct(warp_row_control_at(warp_row_lanes state selected));
     repeat match type of Step with context[match ?l with _=>_ end]=>destruct l end;
     repeat match type of Step with context[if ?guard then _ else _]=>destruct guard end;try discriminate;
     injection Step as <-;cbn[warp_row_with_lane warp_row_lanes];rewrite warp_row_set_other by exact Different;reflexivity.
 - destruct(_&&_)eqn:Ready;[|discriminate];injection Step as <-.
   apply Bool.andb_true_iff in Ready as[_ All];unfold warp_row_all_waiting in All.
   apply forallb_forall with(x:=lane)in All;[|apply in_seq;lia].
   unfold warp_row_lane_done;cbn.
   unfold warp_row_waiting_at in All;destruct(warp_row_control_at(warp_row_lanes state lane));try discriminate;reflexivity.
Qed.
Lemma warp_row_publish_done:forall row lane state next other,
 warp_row_step kernel row(WarpRowPublish lane)state=Some next->other<width->
 warp_row_lane_done next other=if Nat.eqb other lane then true else warp_row_lane_done state other.
Proof.
 intros row lane state next other Step Other;unfold warp_row_step in Step;rewrite kernel_ok in Step.
 unfold warp_row_publish_step in Step;destruct(lane<?width);[|discriminate].
 destruct(warp_row_control_at(warp_row_lanes state lane));try discriminate;injection Step as <-.
 unfold warp_row_lane_done;cbn[warp_row_with_lane warp_row_lanes].
 destruct(Nat.eqb other lane)eqn:Same.
 - apply Nat.eqb_eq in Same;subst;rewrite warp_row_set_selected;reflexivity.
 - apply Nat.eqb_neq in Same;rewrite warp_row_set_other by exact Same;reflexivity.
Qed.
Lemma warp_row_lane_outputs_nodup:forall row lane,NoDup(warp_row_lane_outputs row lane).
Proof.
 intros row lane;unfold warp_row_lane_outputs;apply NoDup_map_inv with(f:=fun output=>output-row*columns).
 rewrite map_map;replace(map(fun column=>row*columns+column-row*columns)(warp_row_owned levels columns lane))
  with(warp_row_owned levels columns lane);[apply warp_row_owned_nodup|].
 rewrite <-(map_id(warp_row_owned levels columns lane))at 1;apply map_ext;intros;lia.
Qed.
Lemma warp_row_publication_outputs:forall row lane state,
 map fst(warp_row_publication kernel columns row lane state)=warp_row_lane_outputs row lane.
Proof. intros;unfold warp_row_publication,warp_row_lane_outputs;rewrite map_map;reflexivity. Qed.

Theorem warp_row_launch_step_preserves_valid:forall state row action next,
 warp_row_launch_valid state->warp_row_launch_step kernel columns active row action state=Some next->
 warp_row_launch_valid next.
Proof.
 intros state row action next[Rows[Beyond[Distinct[Members Words]]]]Step.
 unfold warp_row_launch_step in Step;destruct(row<?active)eqn:Row;[apply Nat.ltb_lt in Row|discriminate].
 destruct(warp_row_step kernel row action(warp_row_rows state row))as[rnext|]eqn:RowStep;[|discriminate].
 injection Step as <-.
 assert(RowValid:warp_row_state_valid kernel row rnext)
  by(eapply warp_row_step_preserves_valid;[exact kernel_ok|apply Rows;exact Row|exact RowStep]).
 assert(RowsNext:forall other,other<active->warp_row_state_valid kernel other(warp_row_set_row(warp_row_rows state)row rnext other)).
 { intros other Other;destruct(Nat.eq_dec other row)as[->|Different];
   [rewrite warp_row_set_row_selected;exact RowValid|rewrite warp_row_set_row_other by exact Different;apply Rows;exact Other]. }
 assert(BeyondNext:forall other,active<=other->warp_row_set_row(warp_row_rows state)row rnext other=warp_row_start kernel).
 { intros other Other;rewrite warp_row_set_row_other by lia;apply Beyond;exact Other. }
 destruct(match action with WarpRowPublish _=>true|_=>false end)eqn:Kind.
 - destruct action as[| |lane];try discriminate.
   destruct(warp_row_publish_roots kernel row kernel_ok _ _ _(Rows row Row)RowStep)as[Lane[Final Roots]].
   split;[exact RowsNext|split;[exact BeyondNext|]];cbn[warp_row_write_log warp_row_rows].
   assert(Done:forall other lane',other<active->lane'<width->
    warp_row_done{|warp_row_rows:=warp_row_set_row(warp_row_rows state)row rnext;
     warp_row_write_log:=warp_row_publication kernel columns row lane(warp_row_rows state row)++warp_row_write_log state|}other lane'=
    if Nat.eqb other row&&Nat.eqb lane' lane then true else warp_row_done state other lane').
   { intros other lane' Other Lane';unfold warp_row_done;cbn[warp_row_rows].
     destruct(Nat.eqb other row)eqn:SameRow.
     - apply Nat.eqb_eq in SameRow;subst other;rewrite warp_row_set_row_selected.
       pose proof(warp_row_publish_done _ _ _ _ lane' RowStep Lane')as Effect;unfold warp_row_lane_done in Effect.
       rewrite Effect;cbn[andb];reflexivity.
     - apply Nat.eqb_neq in SameRow;rewrite warp_row_set_row_other by exact SameRow;reflexivity. }
   assert(WasNotDone:warp_row_done state row lane=false)by(unfold warp_row_done;rewrite Final;reflexivity).
   split;[|split].
   + rewrite map_app,warp_row_publication_outputs;apply NoDup_app;[apply warp_row_lane_outputs_nodup|exact Distinct|].
     intros output Fresh Old;apply Members in Old as[row'[lane'[Row'[Lane'[Done' Inside]]]]].
     destruct(warp_row_lane_output_row _ _ _ Lane Fresh)as[R1 L1].
     destruct(warp_row_lane_output_row _ _ _ Lane' Inside)as[R2 L2].
     assert(row'=row /\lane'=lane)as[-> ->]by lia;congruence.
   + intros output;rewrite map_app,warp_row_publication_outputs,in_app_iff,Members;split.
     * intros[Fresh|[row'[lane'[Row'[Lane'[Done' Inside]]]]]].
       -- exists row,lane;repeat split;try assumption;rewrite Done by assumption;rewrite !Nat.eqb_refl;reflexivity.
       -- exists row',lane';repeat split;try assumption;rewrite Done by assumption.
          destruct(Nat.eqb row' row&&Nat.eqb lane' lane);[reflexivity|exact Done'].
     * intros[row'[lane'[Row'[Lane'[Done' Inside]]]]];rewrite Done in Done' by assumption.
       destruct(Nat.eqb row' row&&Nat.eqb lane' lane)eqn:Same.
       -- apply Bool.andb_true_iff in Same as[S1 S2];apply Nat.eqb_eq in S1,S2;subst;left;exact Inside.
       -- right;exists row',lane';auto.
   + apply Forall_app;split;[|exact Words].
     apply Forall_forall;intros[output words]Member;unfold warp_row_publication in Member.
     apply in_map_iff in Member as[column[Entry Inside]];injection Entry as <- <-;cbn[fst snd].
     destruct(warp_row_lane_output_row row lane(row*columns+column)Lane
      ltac:(unfold warp_row_lane_outputs;apply in_map_iff;exists column;auto))as[R _].
     rewrite R,Roots;reflexivity.
 - assert(NotPublish:forall published,action<>WarpRowPublish published)by(intros published Same;subst;discriminate).
   replace(match action with WarpRowPublish lane=>_|_=>warp_row_write_log state end)with(warp_row_write_log state)
    by(destruct action;try reflexivity;discriminate).
   split;[exact RowsNext|split;[exact BeyondNext|split;[exact Distinct|split;[|exact Words]]]].
   intros output;rewrite Members;split;intros[row'[lane'[Row'[Lane'[Done' Inside]]]]];exists row',lane';
   repeat split;try assumption;unfold warp_row_done in Done'|-*;cbn[warp_row_rows]in Done'|-*.
   + destruct(Nat.eq_dec row' row)as[->|Different];[rewrite warp_row_set_row_selected|rewrite warp_row_set_row_other by exact Different;exact Done'].
     pose proof(warp_row_nonpublish_done _ _ _ _ lane' NotPublish RowStep Lane')as Same;unfold warp_row_lane_done in Same;rewrite Same;exact Done'.
   + destruct(Nat.eq_dec row' row)as[->|Different];[rewrite warp_row_set_row_selected in Done'|rewrite warp_row_set_row_other in Done' by exact Different;exact Done'].
     pose proof(warp_row_nonpublish_done _ _ _ _ lane' NotPublish RowStep Lane')as Same;unfold warp_row_lane_done in Same;rewrite <-Same;exact Done'.
Qed.
Theorem warp_row_launch_reachable_valid:forall state,warp_row_launch_reachable state->warp_row_launch_valid state.
Proof.
 intros state Reach;induction Reach;[apply warp_row_launch_initial_valid|].
 eapply warp_row_launch_step_preserves_valid;eassumption.
Qed.

(** Every active output is owned by exactly one lane of its row. *)
Lemma warp_row_outputs_cover:forall output,
 output<active*columns<->exists row lane,row<active /\lane<width /\In output(warp_row_lane_outputs row lane).
Proof.
 intros output;pose proof warp_row_width_positive as Positive;split.
 - intros Bound.
   assert(Columns:0<columns)by(destruct columns;[lia|lia]).
   exists(output/columns),(output mod columns mod width);split;[apply Nat.Div0.div_lt_upper_bound;lia|].
   split;[apply Nat.mod_upper_bound;lia|].
   unfold warp_row_lane_outputs;apply in_map_iff;exists(output mod columns);split.
   + rewrite(Nat.div_mod output columns)at 3 by lia;lia.
   + apply warp_row_owned_complete;apply Nat.mod_upper_bound;lia.
 - intros[row[lane[Row[Lane Inside]]]];unfold warp_row_lane_outputs in Inside.
   apply in_map_iff in Inside as[column[<- Owned]].
   destruct(warp_row_owned_bound _ _ Lane Owned)as[Column _];nia.
Qed.
Theorem warp_row_launch_publication_order:forall state,
 warp_row_launch_reachable state->warp_row_launch_finished kernel active state->
 Permutation(map fst(warp_row_write_log state))(seq 0(active*columns)).
Proof.
 intros state Reach Finished;destruct(warp_row_launch_reachable_valid _ Reach)as[_[_[Distinct[Members _]]]].
 apply NoDup_Permutation;[exact Distinct|apply seq_NoDup|].
 intros output;rewrite Members,in_seq;split.
 - intros[row[lane[Row[Lane[_ Inside]]]]];split;[lia|cbn;apply warp_row_outputs_cover;eauto].
 - intros[_ Bound];cbn in Bound;apply warp_row_outputs_cover in Bound as[row[lane[Row[Lane Inside]]]].
   exists row,lane;repeat split;try assumption.
   unfold warp_row_done;rewrite(Finished row Row lane Lane);reflexivity.
Qed.
Lemma warp_row_log_exact_payloads:forall payload log,
 Forall(fun entry=>snd entry=warp_row_source_words(fst entry/columns))log->
 forall cells address,warp_fold_log_cells payload log cells address=
 warp_fold_reference_cells(warp_row_source_payload payload)(map fst log)cells address.
Proof.
 intros payload log Values;induction Values as[|[output result]rest Value Tail IH];intros cells address;[reflexivity|].
 cbn[warp_fold_log_cells warp_fold_reference_cells map fst snd];cbn[fst snd]in Value.
 unfold warp_row_source_payload at 1;rewrite Value;apply warp_fold_write_cells_equiv;intros;apply IH.
Qed.
(** Every complete launch writes exactly the source payload of each active
    output, independently of the interleaving. *)
Theorem warp_row_complete_launch_bytes:forall payload state,
 warp_row_launch_reachable state->warp_row_launch_finished kernel active state->
 (forall output,List.length(warp_row_source_payload payload output)=4)->
 forall cells address,
 warp_fold_log_cells payload(warp_row_write_log state)cells address=
 warp_fold_reference_cells(warp_row_source_payload payload)(seq 0(active*columns))cells address.
Proof.
 intros payload state Reach Finished Length cells address.
 rewrite(warp_row_log_exact_payloads payload(warp_row_write_log state)).
 - apply warp_fold_reference_cells_permutation;[exact Length|eapply warp_row_launch_publication_order;eassumption].
 - exact(proj2(proj2(proj2(proj2(warp_row_launch_reachable_valid _ Reach))))).
Qed.

(** Progress and termination of the launch. *)
Definition warp_row_launch_work state:=
 fold_right Nat.add 0(map(fun row=>warp_row_work kernel(warp_row_rows state row))(seq 0 active)).
Theorem warp_row_launch_step_work_decreases:forall state row action next,
 warp_row_launch_valid state->warp_row_launch_step kernel columns active row action state=Some next->
 warp_row_launch_work next<warp_row_launch_work state.
Proof.
 intros state row action next Valid Step.
 unfold warp_row_launch_step in Step;destruct(row<?active)eqn:Row;[apply Nat.ltb_lt in Row|discriminate].
 destruct(warp_row_step kernel row action(warp_row_rows state row))as[rnext|]eqn:RowStep;[|discriminate].
 injection Step as <-;unfold warp_row_launch_work;cbn[warp_row_rows].
 apply(warp_row_sum_one_changed _ _ _ row);[apply in_seq;lia|apply seq_NoDup| |].
 - intros other Different;rewrite warp_row_set_row_other by exact Different;reflexivity.
 - rewrite warp_row_set_row_selected.
   eapply warp_row_step_work_decreases;[exact kernel_ok|apply(proj1 Valid);exact Row|exact RowStep].
Qed.
Definition warp_row_launch_finishedb state:=
 forallb(fun row=>warp_row_finishedb kernel(warp_row_rows state row))(seq 0 active).
Lemma warp_row_launch_finishedb_exact:forall state,
 warp_row_launch_finishedb state=true<->warp_row_launch_finished kernel active state.
Proof.
 intros state;unfold warp_row_launch_finishedb,warp_row_launch_finished;split.
 - intros All row Row;apply warp_row_finishedb_exact;apply forallb_forall with(x:=row)in All;[exact All|apply in_seq;lia].
 - intros All;apply forallb_forall;intros row Member;apply in_seq in Member;apply warp_row_finishedb_exact,All;lia.
Qed.
Theorem warp_row_launch_valid_progress:forall state,warp_row_launch_valid state->
 warp_row_launch_finishedb state=true \/exists row action next,warp_row_launch_step kernel columns active row action state=Some next.
Proof.
 intros state Valid;destruct(warp_row_launch_finishedb state)eqn:Finished;[left;reflexivity|right].
 unfold warp_row_launch_finishedb in Finished.
 destruct(existsb(fun row=>negb(warp_row_finishedb kernel(warp_row_rows state row)))(seq 0 active))eqn:Pending.
 - apply existsb_exists in Pending as[row[Member NotFinished]];apply in_seq in Member;apply Bool.negb_true_iff in NotFinished.
   destruct(warp_row_valid_progress kernel row kernel_ok _(proj1 Valid row ltac:(lia)))as[Done|[action[rnext Step]]];[congruence|].
   exists row,action;unfold warp_row_launch_step;rewrite(proj2(Nat.ltb_lt _ _)(ltac:(lia):row<active)),Step;eexists;reflexivity.
 - exfalso;assert(forallb(fun row=>warp_row_finishedb kernel(warp_row_rows state row))(seq 0 active)=true);[|congruence].
   apply forallb_forall;intros row Member;destruct(warp_row_finishedb _ _)eqn:Done;[reflexivity|].
   assert(existsb(fun row=>negb(warp_row_finishedb kernel(warp_row_rows state row)))(seq 0 active)=true)
    by(apply existsb_exists;exists row;rewrite Done;auto);congruence.
Qed.
Fixpoint warp_row_launch_run actions state:=match actions with
 | []=>Some state
 | (row,action)::following=>match warp_row_launch_step kernel columns active row action state with
   | Some next=>warp_row_launch_run following next|None=>None end end.
Theorem warp_row_launch_valid_completes:forall state,warp_row_launch_valid state->
 exists actions final,warp_row_launch_run actions state=Some final /\warp_row_launch_finished kernel active final.
Proof.
 intros state;remember(warp_row_launch_work state)as work eqn:Work;revert state Work.
 induction work as[work IH]using lt_wf_ind;intros state Work Valid.
 destruct(warp_row_launch_valid_progress state Valid)as[Finished|[row[action[next Step]]]].
 - exists[],state;split;[reflexivity|apply warp_row_launch_finishedb_exact;exact Finished].
 - pose proof(warp_row_launch_step_work_decreases _ _ _ _ Valid Step)as Less.
   destruct(IH(warp_row_launch_work next)ltac:(lia)next eq_refl(warp_row_launch_step_preserves_valid _ _ _ _ Valid Step))as[actions[final[Run Finished]]].
   exists((row,action)::actions),final;split;[cbn;rewrite Step;exact Run|exact Finished].
Qed.
Theorem warp_row_launch_every_maximal_execution_finishes:forall state,
 warp_row_launch_reachable state->
 (forall row action next,warp_row_launch_step kernel columns active row action state<>Some next)->
 warp_row_launch_finished kernel active state.
Proof.
 intros state Reach Maximal;destruct(warp_row_launch_valid_progress state(warp_row_launch_reachable_valid _ Reach))
  as[Finished|[row[action[next Step]]]];[apply warp_row_launch_finishedb_exact;exact Finished|exfalso;exact(Maximal _ _ _ Step)].
Qed.

(** Physical geometry: [warps] complete warps per block, [32*warps/width]
    rows per block. *)
Variable warps grid:nat.
Hypothesis warps_positive:0<warps.
Hypothesis geometry:active<=warp_row_groups warps levels*grid.
Lemma warp_row_groups_width:warp_row_groups warps levels*width=32*warps.
Proof.
 pose proof(warp_row_levels_bound kernel kernel_ok)as Levels.
 unfold warp_row_groups,warp_row_width.
 assert(Divides:32=Nat.pow 2 levels*Nat.pow 2(5-levels))
  by(rewrite <-Nat.pow_add_r;replace(levels+(5-levels))with 5 by lia;reflexivity).
 rewrite Divides;replace(2^levels*2^(5-levels)*warps)with((2^(5-levels)*warps)*2^levels)by ring.
 rewrite Nat.div_mul by(apply Nat.pow_nonzero;lia);ring.
Qed.
Lemma warp_row_thread_coordinates:forall group lane,lane<width->
 (group*width+lane)/width=group /\(group*width+lane)mod width=lane.
Proof.
 intros group lane Lane;pose proof warp_row_width_positive as Positive;split.
 - symmetry;apply Nat.div_unique with(r:=lane);lia.
 - rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact Lane.
Qed.
Theorem warp_row_physical_action_complete:forall row action state next,
 warp_row_launch_step kernel columns active row action state=Some next->
 exists physical,warp_row_physical_step kernel columns active warps grid physical state=Some next.
Proof.
 intros row action state next Step.
 assert(Row:row<active)by(unfold warp_row_launch_step in Step;destruct(row<?active)eqn:Bound;[apply Nat.ltb_lt;exact Bound|discriminate]).
 pose proof warp_row_groups_width as Width;pose proof warp_row_width_positive as Positive.
 set(groups:=warp_row_groups warps levels)in*.
 assert(Groups:0<groups)by(destruct groups;[lia|lia]).
 assert(Division:row=groups*(row/groups)+row mod groups)by(apply Nat.div_mod;lia).
 assert(Remainder:row mod groups<groups)by(apply Nat.mod_upper_bound;lia).
 assert(Block:(row/groups<?grid)=true)by(apply Nat.ltb_lt;apply Nat.Div0.div_lt_upper_bound;lia).
 assert(LaneOf:forall lane,warp_row_step kernel row(WarpRowLocal lane)(warp_row_rows state row)<>None \/
   warp_row_step kernel row(WarpRowPublish lane)(warp_row_rows state row)<>None->lane<width).
 { intros lane[Some|Some];unfold warp_row_step in Some;rewrite kernel_ok in Some;
   [unfold warp_row_local_step in Some|unfold warp_row_publish_step in Some];
   destruct(lane<?width)eqn:Bound;[apply Nat.ltb_lt;exact Bound|contradiction|apply Nat.ltb_lt;exact Bound|contradiction]. }
 unfold warp_row_physical_step,warp_row_physical_decode;fold groups.
 destruct action as[lane| |lane].
 - assert(Lane:lane<width).
   { apply LaneOf;left;unfold warp_row_launch_step in Step;rewrite(proj2(Nat.ltb_lt _ _)Row)in Step.
     destruct(warp_row_step _ _ _ _);[discriminate|discriminate]. }
   exists(WarpRowPhysicalLocal(row/groups)((row mod groups)*width+lane)).
   destruct(warp_row_thread_coordinates(row mod groups)lane Lane)as[Group Id].
   rewrite Block,(proj2(Nat.ltb_lt _ _)(ltac:(nia):(row mod groups)*width+lane<32*warps)),Group,Id.
   cbn[andb];replace(groups*(row/groups)+row mod groups)with row by lia;exact Step.
 - exists(WarpRowPhysicalExchange(row/groups)(row mod groups)).
   rewrite Block,(proj2(Nat.ltb_lt _ _)Remainder);cbn[andb];replace(groups*(row/groups)+row mod groups)with row by lia;exact Step.
 - assert(Lane:lane<width).
   { apply LaneOf;right;unfold warp_row_launch_step in Step;rewrite(proj2(Nat.ltb_lt _ _)Row)in Step.
     destruct(warp_row_step _ _ _ _);[discriminate|discriminate]. }
   exists(WarpRowPhysicalPublish(row/groups)((row mod groups)*width+lane)).
   destruct(warp_row_thread_coordinates(row mod groups)lane Lane)as[Group Id].
   rewrite Block,(proj2(Nat.ltb_lt _ _)(ltac:(nia):(row mod groups)*width+lane<32*warps)),Group,Id.
   cbn[andb];replace(groups*(row/groups)+row mod groups)with row by lia;exact Step.
Qed.
Theorem warp_row_physical_run_reachable:forall actions state final,
 warp_row_launch_reachable state->warp_row_physical_run kernel columns active warps grid actions state=Some final->
 warp_row_launch_reachable final.
Proof.
 induction actions as[|action following IH];intros state final Reach Run.
 - injection Run as <-;exact Reach.
 - cbn[warp_row_physical_run]in Run.
   destruct(warp_row_physical_step kernel columns active warps grid action state)as[next|]eqn:Step;[|discriminate].
   unfold warp_row_physical_step in Step;destruct(warp_row_physical_decode _ _ _ _)as[[row local]|];[|discriminate].
   eapply IH;[eapply WarpRowLaunchAdvance;[exact Reach|exact Step]|exact Run].
Qed.
Theorem warp_row_physical_implements_launch_run:forall actions state final,
 warp_row_launch_run actions state=Some final->
 exists physical,warp_row_physical_run kernel columns active warps grid physical state=Some final.
Proof.
 induction actions as[|[row action]following IH];intros state final Run.
 - injection Run as <-;exists[];reflexivity.
 - cbn[warp_row_launch_run]in Run;destruct(warp_row_launch_step kernel columns active row action state)as[next|]eqn:Step;[|discriminate].
   destruct(warp_row_physical_action_complete _ _ _ _ Step)as[physical Physical].
   destruct(IH _ _ Run)as[rest Rest];exists(physical::rest);cbn[warp_row_physical_run];rewrite Physical;exact Rest.
Qed.
(** The complete physical statement: some schedule finishes, and every
    finite maximal schedule finishes with the source payload of every output. *)
Theorem warp_row_physical_bytes:forall payload,
 (forall output,List.length(warp_row_source_payload payload output)=4)->
 (exists actions state,warp_row_physical_run kernel columns active warps grid actions initial=Some state /\
  warp_row_launch_finished kernel active state /\forall cells address,
  warp_fold_log_cells payload(warp_row_write_log state)cells address=
  warp_fold_reference_cells(warp_row_source_payload payload)(seq 0(active*columns))cells address) /\
 (forall actions state,warp_row_physical_run kernel columns active warps grid actions initial=Some state->
  (forall action next,warp_row_physical_step kernel columns active warps grid action state<>Some next)->
  warp_row_launch_finished kernel active state /\forall cells address,
  warp_fold_log_cells payload(warp_row_write_log state)cells address=
  warp_fold_reference_cells(warp_row_source_payload payload)(seq 0(active*columns))cells address).
Proof.
 intros payload Length;split.
 - destruct(warp_row_launch_valid_completes _ warp_row_launch_initial_valid)as[actions[state[Run Finished]]].
   destruct(warp_row_physical_implements_launch_run _ _ _ Run)as[physical RunPhysical].
   exists physical,state;split;[exact RunPhysical|split;[exact Finished|]].
   apply warp_row_complete_launch_bytes;[eapply warp_row_physical_run_reachable;[constructor|exact RunPhysical]|exact Finished|exact Length].
 - intros actions state Run Maximal.
   assert(Reach:warp_row_launch_reachable state)by(eapply warp_row_physical_run_reachable;[constructor|exact Run]).
   assert(Finished:warp_row_launch_finished kernel active state).
   { apply warp_row_launch_every_maximal_execution_finishes;[exact Reach|].
     intros row action next Step;destruct(warp_row_physical_action_complete _ _ _ _ Step)as[physical Physical].
     exact(Maximal _ _ Physical). }
   split;[exact Finished|apply warp_row_complete_launch_bytes;assumption].
Qed.
End Launch.
