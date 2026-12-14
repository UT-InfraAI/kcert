(** Shared-memory collection of block-cooperative row folds (#1687).

    The warps of a block run the fold phases of one row. For phase [k] a warp
    folds its columns, combines its lanes, stores its root in slot
    [warps*k+warp], waits at the block barrier and then reads all slots of the
    phase. Warps interleave freely: after a barrier one warp may already
    publish phase [k+1] while another still reads phase [k]. Every run that
    cannot continue has finished all phases, and every warp then holds the
    tree fold of every phase. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import OrderedWarpRow.
From Kcert.Analyses.warprow Require Import WarpRowTree.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan CtaRowReduceValues.
Import ListNotations.
Local Open Scope nat_scope.

Inductive rr_mode := RrFolding | RrWaiting | RrReading.
Record rr_block_state := {
  rrb_at:nat->nat*rr_mode;       (* the phase and mode of a warp *)
  rrb_totals:nat->list Z;        (* the row results a warp holds *)
  rrb_shared:nat->option Z       (* the shared slots *)
}.
Inductive rr_action := RrPublish (warp:nat) | RrBarrier | RrCollect (warp:nat).
Definition rr_set {A} (f:nat->A) key value := fun other=>if Nat.eqb other key then value else f other.

Section Block.
Variables warps phases:nat.
Hypothesis Warps:0<warps.
(** A warp's root for a phase may use the results of earlier phases. *)
Variable root:nat->list Z->nat->Z.
Variable merge:nat->Z->Z->Z.

Definition rr_block_total phase (roots:list Z) := match roots with
  | []=>0%Z | first::rest=>fold_left (merge phase) rest first end.
Definition rr_block_slots state phase := rr_all (fun warp=>rrb_shared state (warps*phase+warp)) (seq 0 warps).
Definition rr_waitingb state warp := match snd (rrb_at state warp) with RrWaiting=>true | _=>false end.
Definition rr_block_step action state : option rr_block_state := match action with
  | RrPublish warp=>match rrb_at state warp with
    | (phase,RrFolding)=>if (warp<?warps) && (phase<?phases) then Some {|
        rrb_at:=rr_set (rrb_at state) warp (phase,RrWaiting);rrb_totals:=rrb_totals state;
        rrb_shared:=rr_set (rrb_shared state) (warps*phase+warp) (Some (root phase (rrb_totals state warp) warp))|} else None
    | _=>None end
  | RrBarrier=>if forallb (rr_waitingb state) (seq 0 warps) then Some {|
      rrb_at:=fun warp=>(fst (rrb_at state warp),RrReading);rrb_totals:=rrb_totals state;rrb_shared:=rrb_shared state|} else None
  | RrCollect warp=>match rrb_at state warp,rr_block_slots state (fst (rrb_at state warp)) with
    | (phase,RrReading),Some roots=>if warp<?warps then Some {|rrb_at:=rr_set (rrb_at state) warp (S phase,RrFolding);
        rrb_totals:=rr_set (rrb_totals state) warp (rrb_totals state warp++[rr_block_total phase roots])%list;
        rrb_shared:=rrb_shared state|} else None
    | _,_=>None end end.
Fixpoint rr_block_run actions state := match actions with
  | []=>Some state
  | action::rest=>match rr_block_step action state with Some next=>rr_block_run rest next | None=>None end end.
Definition rr_block_start := {|rrb_at:=fun _=>(0,RrFolding);rrb_totals:=fun _=>[];rrb_shared:=fun _=>None|}.

Fixpoint rr_block_expected count : list Z := match count with
  | O=>[]
  | S earlier=>let totals:=rr_block_expected earlier in
    (totals++[rr_block_total earlier (map (root earlier totals) (seq 0 warps))])%list end.

Definition rr_warp_ready current state warp :=
  rrb_at state warp=(current,RrFolding) /\ rrb_totals state warp=rr_block_expected current \/
  rrb_at state warp=(current,RrWaiting) /\ current<phases /\ rrb_totals state warp=rr_block_expected current /\
    rrb_shared state (warps*current+warp)=Some (root current (rr_block_expected current) warp) \/
  exists earlier,current=S earlier /\ rrb_at state warp=(earlier,RrReading) /\ rrb_totals state warp=rr_block_expected earlier.
Definition rr_block_invariant state := exists current,current<=phases /\
  (forall phase warp,phase<current->warp<warps->
    rrb_shared state (warps*phase+warp)=Some (root phase (rr_block_expected phase) warp)) /\
  forall warp,warp<warps->rr_warp_ready current state warp.

Lemma rr_slot_unique : forall phase warp phase' warp',warp<warps->warp'<warps->
  warps*phase+warp=warps*phase'+warp'->phase=phase' /\ warp=warp'.
Proof. intros phase warp phase' warp' W W' Same;apply (Nat.div_mod_unique warps);assumption. Qed.
Lemma rr_set_same : forall (A:Type) (f:nat->A) key value,rr_set f key value key=value.
Proof. intros;unfold rr_set;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma rr_set_other : forall (A:Type) (f:nat->A) key value other,other<>key->rr_set f key value other=f other.
Proof. intros A f key value other Different;unfold rr_set;destruct (Nat.eqb_spec other key);[contradiction|reflexivity]. Qed.
Lemma rr_all_map : forall (A B:Type) (f:A->option B) g values,(forall x,In x values->f x=Some (g x))->rr_all f values=Some (map g values).
Proof.
  intros A B f g values;induction values as [|x rest IH];intros Each;[reflexivity|cbn [rr_all map]].
  rewrite (Each x (or_introl eq_refl)),IH by (intros;apply Each;right;assumption);reflexivity.
Qed.

Lemma rr_block_step_invariant : forall action state next,rr_block_invariant state->rr_block_step action state=Some next->rr_block_invariant next.
Proof.
  intros action state next [current [Bound [Slots Ready]]] Step;destruct action as [warp| |warp];cbn [rr_block_step] in Step.
  - destruct (rrb_at state warp) as [phase []] eqn:At;try discriminate.
    destruct (Nat.ltb_spec warp warps) as [W|];[|discriminate];destruct (Nat.ltb_spec phase phases) as [P|];[|discriminate].
    injection Step as <-;destruct (Ready warp W) as [[Same Totals]|[[Same _]|[e [_ [Same _]]]]];rewrite At in Same;try discriminate.
    injection Same as ->;exists current;split;[exact Bound|cbn;split].
    + intros p w Earlier Inside;rewrite rr_set_other;[apply Slots;assumption|].
      intros Same;destruct (rr_slot_unique _ _ _ _ Inside W Same);lia.
    + intros w Inside;destruct (Nat.eq_dec w warp) as [->|Other].
      * right;left;cbn;rewrite !rr_set_same,Totals;auto.
      * destruct (Ready w Inside) as [[A B]|[[A [B [C D]]]|[e [E [A B]]]]];unfold rr_warp_ready;cbn;rewrite !(rr_set_other _ (rrb_at state)) by exact Other.
        -- left;auto.
        -- right;left;repeat split;try assumption;rewrite rr_set_other;[exact D|].
           intros Same;destruct (rr_slot_unique _ _ _ _ Inside W Same);contradiction.
        -- right;right;exists e;auto.
  - destruct (forallb (rr_waitingb state) (seq 0 warps)) eqn:All;[|discriminate];injection Step as <-;rewrite forallb_forall in All.
    assert (Each:forall w,w<warps->rrb_at state w=(current,RrWaiting) /\ current<phases /\ rrb_totals state w=rr_block_expected current /\
      rrb_shared state (warps*current+w)=Some (root current (rr_block_expected current) w)).
    { intros w Inside;specialize (All w ltac:(apply in_seq;lia));unfold rr_waitingb in All.
      destruct (Ready w Inside) as [[A B]|[H|[e [E [A B]]]]];[rewrite A in All;discriminate|exact H|rewrite A in All;discriminate]. }
    destruct (Each 0 Warps) as [_ [More _]];exists (S current);split;[lia|cbn;split].
    + intros p w Earlier Inside;destruct (Nat.eq_dec p current) as [->|];[apply Each;exact Inside|apply Slots;[lia|exact Inside]].
    + intros w Inside;destruct (Each w Inside) as [A [_ [B _]]];right;right;exists current;cbn;rewrite A;auto.
  - destruct (rrb_at state warp) as [phase []] eqn:At;try discriminate;cbn [fst] in Step.
    destruct (rr_block_slots state phase) as [roots|] eqn:Read;[|discriminate].
    destruct (Nat.ltb_spec warp warps) as [W|];[|discriminate];injection Step as <-.
    destruct (Ready warp W) as [[Same _]|[[Same _]|[e [E [Same Totals]]]]];rewrite At in Same;try discriminate;injection Same as ->.
    unfold rr_block_slots in Read.
    rewrite (rr_all_map _ _ _ (root e (rr_block_expected e))) in Read by (intros w Member;apply in_seq in Member;apply Slots;lia).
    injection Read as <-;exists current;split;[exact Bound|cbn;split;[exact Slots|]].
    intros w Inside;destruct (Nat.eq_dec w warp) as [->|Other];unfold rr_warp_ready;cbn.
    + left;rewrite !rr_set_same,Totals,E;auto.
    + rewrite !rr_set_other by exact Other;exact (Ready w Inside).
Qed.
Lemma rr_block_run_invariant : forall actions state final,rr_block_invariant state->rr_block_run actions state=Some final->rr_block_invariant final.
Proof.
  intros actions;induction actions as [|action rest IH];intros state final Holds Run;cbn in Run;[injection Run as <-;exact Holds|].
  destruct (rr_block_step action state) as [next|] eqn:Step;[|discriminate].
  exact (IH _ _ (rr_block_step_invariant _ _ _ Holds Step) Run).
Qed.

(** Every maximal run finishes every phase on every warp with the same results. *)
Theorem rr_block_complete : forall actions final,rr_block_run actions rr_block_start=Some final->
  (forall action,rr_block_step action final=None)->
  forall warp,warp<warps->rrb_at final warp=(phases,RrFolding) /\ rrb_totals final warp=rr_block_expected phases.
Proof.
  intros actions final Run Stuck.
  assert (Holds:rr_block_invariant final).
  { apply (rr_block_run_invariant actions rr_block_start);[|exact Run].
    exists 0;split;[lia|split;[intros;lia|intros;left;split;reflexivity]]. }
  destruct Holds as [current [Bound [Slots Ready]]].
  assert (Publish:forall w,w<warps->rrb_at final w=(current,RrFolding)->current=phases).
  { intros w Inside At;destruct (Nat.eq_dec current phases) as [|More];[assumption|exfalso].
    pose proof (Stuck (RrPublish w)) as Halt;cbn [rr_block_step] in Halt;rewrite At in Halt.
    destruct (Nat.ltb_spec w warps);[|lia];destruct (Nat.ltb_spec current phases);[discriminate Halt|lia]. }
  assert (Collect:forall w earlier,w<warps->current=S earlier->rrb_at final w=(earlier,RrReading)->False).
  { intros w earlier Inside E At;pose proof (Stuck (RrCollect w)) as Halt;cbn [rr_block_step] in Halt;rewrite At in Halt;cbn [fst] in Halt.
    unfold rr_block_slots in Halt.
    rewrite (rr_all_map _ _ _ (root earlier (rr_block_expected earlier))) in Halt by (intros v Member;apply in_seq in Member;apply Slots;lia).
    destruct (Nat.ltb_spec w warps);[discriminate|lia]. }
  intros warp Inside;destruct (Ready warp Inside) as [[At Totals]|[[At [More _]]|[e [E [At _]]]]].
  - pose proof (Publish _ Inside At) as Done;rewrite Done in At,Totals;split;assumption.
  - exfalso;pose proof (Stuck RrBarrier) as Halt;cbn [rr_block_step] in Halt.
    assert (All:forallb (rr_waitingb final) (seq 0 warps)=true).
    { apply forallb_forall;intros w Member;apply in_seq in Member;unfold rr_waitingb.
      destruct (Ready w ltac:(lia)) as [[A _]|[[A _]|[e [E [A _]]]]].
      - pose proof (Publish w ltac:(lia) A);lia.
      - rewrite A;reflexivity.
      - exfalso;exact (Collect w e ltac:(lia) E A). }
    rewrite All in Halt;discriminate.
  - exfalso;exact (Collect warp e Inside E At).
Qed.
End Block.

(** ** The emitted folds *)

(** Five oriented XOR exchanges, at offsets 16, 8, 4, 2 and 1, leave the warp
    root in every lane. *)
Fixpoint rr_exchanged operation (leaves:nat->Z) level lane := match level with
  | O=>leaves lane
  | S earlier=>warp_row_combine operation 5 earlier lane (rr_exchanged operation leaves earlier lane)
      (rr_exchanged operation leaves earlier (warp_row_peer 5 earlier lane)) end.
Theorem rr_exchanged_root : forall operation leaves lane,lane<32->rr_exchanged operation leaves 5 lane=warp_row_root 5 operation leaves.
Proof.
  intros operation leaves lane Lane.
  assert (Levels:forall level,level<=5->forall lane,lane<32->
    rr_exchanged operation leaves level lane=warp_row_lane_value 5 operation leaves level lane).
  { intros level;induction level as [|level IH];intros Bound l Inside.
    - symmetry;apply warp_row_lane_value_initial;exact Inside.
    - cbn [rr_exchanged];rewrite !IH by first [lia|apply (warp_row_peer_in_segment 5);[lia|lia|exact Inside]].
      apply warp_row_combine_level;[lia|lia|exact Inside]. }
  rewrite Levels by (try lia;exact Lane);apply warp_row_all_lanes_root.
Qed.

(** The fold phases of one row. The terms of a phase may use earlier results. *)
Record rr_fold_phase := {rrh_op:rr_fold_op;rrh_seed:Z;rrh_terms:list Z->Z->list Z}.
Definition rr_default_phase := {|rrh_op:=RrFma;rrh_seed:=0%Z;rrh_terms:=fun _ _=>[]|}.
Section Folds.
Variables columns warps vector:nat.
Variable folds:list rr_fold_phase.
Let fold_at phase := nth phase folds rr_default_phase.
(** A warp root as the emitted lanes compute it. *)
Definition rr_emitted_root phase totals warp :=
  rr_exchanged (rr_merge (rrh_op (fold_at phase)))
    (fun lane=>rr_thread_partial columns (32*warps) vector (rrh_op (fold_at phase)) (rrh_seed (fold_at phase))
      (rrh_terms (fold_at phase) totals) (32*warp+lane)) 5 0.
Definition rr_emitted_merge phase := rr_merge (rrh_op (fold_at phase)).
Fixpoint rr_tree_totals count : list Z := match count with
  | O=>[]
  | S earlier=>let totals:=rr_tree_totals earlier in
    (totals++[rr_tree_fold columns warps vector (rrh_op (fold_at earlier)) (rrh_seed (fold_at earlier))
      (rrh_terms (fold_at earlier) totals)])%list end.

Theorem rr_block_tree_folds : forall actions final,0<warps->
  rr_block_run warps (List.length folds) rr_emitted_root rr_emitted_merge actions rr_block_start=Some final->
  (forall action,rr_block_step warps (List.length folds) rr_emitted_root rr_emitted_merge action final=None)->
  forall warp,warp<warps->rrb_at final warp=(List.length folds,RrFolding) /\ rrb_totals final warp=rr_tree_totals (List.length folds).
Proof.
  intros actions final Warps Run Stuck warp Inside.
  destruct (rr_block_complete _ _ Warps _ _ _ _ Run Stuck warp Inside) as [At Totals];split;[exact At|rewrite Totals].
  generalize (List.length folds);intros count;induction count as [|count IH];[reflexivity|].
  cbn [rr_block_expected rr_tree_totals];rewrite IH;f_equal;f_equal.
  set (totals:=rr_tree_totals count).
  assert (Roots:forall w,rr_emitted_root count totals w=rr_warp_root columns (32*warps) vector (rrh_op (fold_at count))
    (rrh_seed (fold_at count)) (rrh_terms (fold_at count) totals) w) by (intros;apply rr_exchanged_root;lia).
  assert (Split:seq 0 warps=0::seq 1 (warps-1)) by (destruct warps as [|more];[lia|cbn;rewrite Nat.sub_0_r;reflexivity]).
  rewrite Split;cbn [map rr_block_total];unfold rr_tree_fold;rewrite Roots.
  generalize (rr_warp_root columns (32*warps) vector (rrh_op (fold_at count)) (rrh_seed (fold_at count)) (rrh_terms (fold_at count) totals) 0).
  generalize (seq 1 (warps-1));intros values;induction values as [|w rest Next];intros acc;[reflexivity|].
  cbn [map fold_left];rewrite Roots;apply Next.
Qed.
End Folds.
