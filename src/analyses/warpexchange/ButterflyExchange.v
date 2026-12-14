(** * The butterfly exchange of the warp-shuffle kernels (#1701)

    One exchange step: every live lane receives the current word of lane
    [lane xor delta] and combines it with its own. An oriented step puts the
    word of the lane whose [delta] bit is clear first; an unoriented step
    puts the lane's own word first.

    [bx_exec_exact] states the value each live lane ends with, as a tree over
    the starting words. It holds for every binary operation, so it fixes the
    order of FP32 additions: nothing is reassociated or commuted. The live
    lanes may be any set closed under the steps' partners, so it covers a
    partial warp and a warp split into several segments.

    What one shuffle returns is the parameter [receive] with the hypothesis
    [receive_peer]. This file makes no claim about the hardware; a premise
    about [shfl.sync] has to supply both. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import I32Subgroup OrderedSubgroup OrderedWarpRow.
From Kcert.Analyses.warprow Require Import WarpRowTree.
Import ListNotations.
Open Scope nat_scope.

Record bx_step := { bx_delta:nat; bx_oriented:bool }.
Definition bx_high delta lane := negb (Nat.eqb (Nat.land lane delta) 0).
Definition bx_combine {A} (operation:A->A->A) step lane (own received:A) : A :=
  if bx_oriented step && bx_high (bx_delta step) lane then operation received own else operation own received.
(** The last step is the head of the list. *)
Fixpoint bx_tree {A} (operation:A->A->A) (reversed:list bx_step) (words:nat->A) lane : A :=
  match reversed with
  | [] => words lane
  | step::earlier => bx_combine operation step lane (bx_tree operation earlier words lane)
      (bx_tree operation earlier words (Nat.lxor lane (bx_delta step)))
  end.
Definition bx_steps oriented deltas := map (fun delta=>{|bx_delta:=delta;bx_oriented:=oriented|}) deltas.

Section Execution.
Context {A:Type}.
Variable operation:A->A->A.
Variable live:nat->bool.
Variable receive:nat->(nat->A)->nat->option A.
Hypothesis receive_peer:forall delta words lane,
  live lane=true -> live (Nat.lxor lane delta)=true -> receive delta words lane=Some (words (Nat.lxor lane delta)).

Inductive bx_exec : list bx_step -> (nat->A) -> (nat->A) -> Prop :=
  | BxDone : forall words, bx_exec [] words words
  | BxStep : forall step rest words next final,
      (forall lane, live lane=true -> exists received,
        receive (bx_delta step) words lane=Some received /\
        next lane=bx_combine operation step lane (words lane) received) ->
      bx_exec rest next final -> bx_exec (step::rest) words final.

Definition bx_closed steps := forall step lane, In step steps -> live lane=true ->
  live (Nat.lxor lane (bx_delta step))=true.

Lemma bx_exec_from : forall steps current final, bx_exec steps current final -> bx_closed steps ->
  forall reversed words, bx_closed reversed ->
  (forall lane, live lane=true -> current lane=bx_tree operation reversed words lane) ->
  forall lane, live lane=true -> final lane=bx_tree operation (rev steps++reversed) words lane.
Proof.
  intros steps current final Exec; induction Exec as [current|step rest current next final Step Exec IH];
    intros Closed reversed words Before Same lane Live; [apply Same; exact Live|].
  cbn [rev]; rewrite <- app_assoc; cbn [app].
  apply IH; [intros s l Member; apply Closed; right; exact Member| | |exact Live].
  - intros s l [<-|Member]; [apply Closed; left; reflexivity|apply Before; exact Member].
  - intros l L; destruct (Step l L) as [received [Received ->]].
    assert (Peer:live (Nat.lxor l (bx_delta step))=true) by (apply Closed; [left; reflexivity|exact L]).
    rewrite receive_peer in Received by assumption; injection Received as <-.
    cbn [bx_tree]; rewrite !Same by assumption; reflexivity.
Qed.

(** Every execution leaves each live lane with the same tree. *)
Theorem bx_exec_exact : forall steps words final, bx_closed steps -> bx_exec steps words final ->
  forall lane, live lane=true -> final lane=bx_tree operation (rev steps) words lane.
Proof.
  intros steps words final Closed Exec lane Live.
  rewrite <- (app_nil_r (rev steps)); eapply bx_exec_from; eauto; intros step l [].
Qed.

(** The exchange never blocks on a closed set of lanes. *)
Theorem bx_exec_exists : forall steps words, bx_closed steps -> exists final, bx_exec steps words final.
Proof.
  induction steps as [|step rest IH]; intros words Closed; [exists words; constructor|].
  destruct (IH (fun lane=>bx_combine operation step lane (words lane) (words (Nat.lxor lane (bx_delta step)))))
    as [final Exec]; [intros s l Member; apply Closed; right; exact Member|].
  exists final; econstructor; [|exact Exec]; intros lane Live; eexists; split; [|reflexivity].
  apply receive_peer; [exact Live|apply Closed; [left; reflexivity|exact Live]].
Qed.
End Execution.

(** ** Live sets *)
(** The lanes of any set of [2^levels]-lane segments: a partial warp, or a
    warp whose segments are only partly in use. *)
Definition bx_segments levels (used:nat->bool) lane := Nat.ltb lane 32 && used (lane/2^levels).
Definition bx_segment_factsb := forallb (fun levels=>forallb (fun bit=>forallb (fun lane=>
  Nat.ltb (Nat.lxor lane (2^bit)) 32 && Nat.eqb (Nat.lxor lane (2^bit)/2^levels) (lane/2^levels))
  (seq 0 32)) (seq 0 levels)) (seq 0 6).
Lemma bx_segment_facts : bx_segment_factsb=true.
Proof. vm_compute; reflexivity. Qed.
Theorem bx_segments_closed : forall levels used steps, levels<=5 ->
  (forall step, In step steps -> exists bit, bit<levels /\ bx_delta step=2^bit) ->
  bx_closed (bx_segments levels used) steps.
Proof.
  intros levels used steps Levels Bits step lane Member Live; destruct (Bits step Member) as [bit [Bit ->]].
  unfold bx_segments in *; apply andb_true_iff in Live as [Lane Used]; apply Nat.ltb_lt in Lane.
  pose proof bx_segment_facts as Facts; unfold bx_segment_factsb in Facts.
  rewrite forallb_forall in Facts; specialize (Facts levels ltac:(apply in_seq; lia)).
  rewrite forallb_forall in Facts; specialize (Facts bit ltac:(apply in_seq; lia)).
  rewrite forallb_forall in Facts; specialize (Facts lane ltac:(apply in_seq; lia)).
  apply andb_true_iff in Facts as [Range Same]; apply Nat.eqb_eq in Same; rewrite Range, Same; exact Used.
Qed.

(** ** The trees of the existing machines *)
(** [OrderedWarpFold] and the ordered join: unoriented, offsets 16, 8, 4, 2, 1. *)
Theorem bx_tree_ordered_values : forall operation partials lane,
  bx_tree operation (rev (bx_steps false subgroup_offsets)) partials lane=ordered_values operation partials 5 lane.
Proof. reflexivity. Qed.
(** [I32Subgroup]: the same steps on words reduced modulo [2^32]. *)
Theorem bx_tree_subgroup_values : forall partials lane,
  bx_tree subgroup_i32_add (rev (bx_steps false subgroup_offsets))
    (fun l=>(partials l mod subgroup_i32_modulus)%Z) lane=subgroup_values partials 5 lane.
Proof. reflexivity. Qed.

(** [OrderedWarpRow]: oriented, offsets [2^(levels-1)], ..., 1. *)
Definition bx_row_deltas levels := map (warp_row_offset levels) (seq 0 levels).
Definition bx_row_factsb := forallb (fun levels=>forallb (fun level=>forallb (fun lane=>
  Bool.eqb (bx_high (warp_row_offset levels level) lane) (warp_row_high levels level (lane mod 2^levels)) &&
  Nat.eqb (Nat.lxor lane (warp_row_offset levels level))
    (2^levels*(lane/2^levels)+warp_row_peer levels level (lane mod 2^levels)))
  (seq 0 32)) (seq 0 levels)) (seq 0 6).
Lemma bx_row_facts : bx_row_factsb=true.
Proof. vm_compute; reflexivity. Qed.
Lemma bx_row_fact : forall levels level lane, levels<=5 -> level<levels -> lane<32 ->
  bx_high (warp_row_offset levels level) lane=warp_row_high levels level (lane mod 2^levels) /\
  Nat.lxor lane (warp_row_offset levels level)=2^levels*(lane/2^levels)+warp_row_peer levels level (lane mod 2^levels).
Proof.
  intros levels level lane Levels Level Lane; pose proof bx_row_facts as Facts; unfold bx_row_factsb in Facts.
  rewrite forallb_forall in Facts; specialize (Facts levels ltac:(apply in_seq; lia)).
  rewrite forallb_forall in Facts; specialize (Facts level ltac:(apply in_seq; lia)).
  rewrite forallb_forall in Facts; specialize (Facts lane ltac:(apply in_seq; lia)).
  apply andb_true_iff in Facts as [High Peer]; apply eqb_prop in High; apply Nat.eqb_eq in Peer; split; assumption.
Qed.
Lemma bx_segment_lane : forall levels segment lane, lane<2^levels ->
  (2^levels*segment+lane)/2^levels=segment /\ (2^levels*segment+lane) mod 2^levels=lane.
Proof.
  intros levels segment lane Lane; assert (2^levels<>0) by (apply Nat.pow_nonzero; lia).
  rewrite (Nat.mul_comm (2^levels)), Nat.div_add_l, Nat.div_small, Nat.add_0_r, Nat.add_comm, Nat.Div0.mod_add,
    Nat.mod_small by assumption; split; reflexivity.
Qed.
Lemma bx_tree_row_level : forall levels operation words segment level lane, levels<=5 -> level<=levels ->
  lane<2^levels -> 2^levels*segment+lane<32 ->
  bx_tree operation (rev (bx_steps true (map (warp_row_offset levels) (seq 0 level)))) words (2^levels*segment+lane)=
  warp_row_lane_value levels operation (fun j=>words (2^levels*segment+j)) level lane.
Proof.
  intros levels operation words segment level; induction level as [|level IH]; intros lane Levels Level Lane Warp.
  - cbn; unfold warp_row_lane_value; rewrite Nat.sub_0_r, Nat.mod_small by exact Lane; reflexivity.
  - rewrite seq_S; unfold bx_steps in *; rewrite !map_app, rev_app_distr; cbn [map rev app bx_tree Nat.add].
    destruct (bx_row_fact levels level (2^levels*segment+lane) Levels Level Warp) as [High Peer].
    destruct (bx_segment_lane levels segment lane Lane) as [Div Mod]; rewrite Div, Mod in Peer; rewrite Mod in High.
    pose proof (warp_row_peer_in_segment levels level lane Levels Level Lane) as Inside; unfold warp_row_width in Inside.
    assert (Bound:2^levels*segment+warp_row_peer levels level lane<32).
    { rewrite <- Peer; pose proof bx_segment_facts as Facts; unfold bx_segment_factsb in Facts.
      rewrite forallb_forall in Facts; specialize (Facts levels ltac:(apply in_seq; lia)).
      rewrite forallb_forall in Facts; specialize (Facts (levels-S level) ltac:(apply in_seq; lia)).
      rewrite forallb_forall in Facts; specialize (Facts (2^levels*segment+lane) ltac:(apply in_seq; lia)).
      apply andb_true_iff in Facts as [Range _]; apply Nat.ltb_lt; exact Range. }
    unfold bx_combine; cbn [bx_delta bx_oriented andb]; rewrite High, Peer, !IH by (assumption || lia).
    exact (warp_row_combine_level levels operation _ level lane Levels Level Lane).
Qed.
(** Every lane of every segment ends with the machine's root of its own row. *)
Theorem bx_tree_row_root : forall levels operation words segment lane, levels<=5 ->
  lane<2^levels -> 2^levels*segment+lane<32 ->
  bx_tree operation (rev (bx_steps true (bx_row_deltas levels))) words (2^levels*segment+lane)=
  warp_row_root levels operation (fun j=>words (2^levels*segment+j)).
Proof.
  intros; unfold bx_row_deltas; rewrite bx_tree_row_level by (assumption || lia); apply warp_row_all_lanes_root.
Qed.

(** ** Orders with no machine *)
(** Distance 1 then 2, unoriented (BF16 tree, RNA GroupNorm, TF32 partials).
    Only lane 0 of a quad has the order [(0+1)+(2+3)]. *)
Theorem bx_tree_quad : forall A (operation:A->A->A) words lane,
  bx_tree operation (rev (bx_steps false [1;2])) words lane=
  operation (operation (words lane) (words (Nat.lxor lane 1)))
    (operation (words (Nat.lxor lane 2)) (words (Nat.lxor (Nat.lxor lane 2) 1))).
Proof. reflexivity. Qed.
(** Distance 8, 4, 2, 1, unoriented (vector GroupNorm): lane 0 of a segment. *)
Theorem bx_tree_sixteen_leader : forall A (operation:A->A->A) words,
  let pair a b:=operation (words a) (words b) in let four a b c d:=operation (pair a b) (pair c d) in
  bx_tree operation (rev (bx_steps false [8;4;2;1])) words 0=
  operation (operation (four 0 8 4 12) (four 2 10 6 14)) (operation (four 1 9 5 13) (four 3 11 7 15)).
Proof. reflexivity. Qed.
