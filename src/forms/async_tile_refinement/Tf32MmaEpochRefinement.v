(** * Ampere TF32 MMA Epoch-to-Tile Refinement (KCert #1649, Phase 3b)

    Axiom-free refinement [EpochMachine ⊑ Tf32MmaGemm] for the 2-role SPMD
    [CpAsyncRing] ([STAGES >= 3]), on the CONCURRENT dataflow semantics of
    [EpochDataflow.v]:
    1. [tm_data_pcs] annotates the per-role ring programs of
       [AsyncCpAsyncRing.v] with values ([DCpIssue] of chunk [t] carries the
       window image [val t]); [tm_erase_data_pcs]: it erases exactly to
       [cp_async_conc_pcs], the projection of the typed ring program
       ([cp_async_program_projection]).
    2. [tm_reach_dinv]: every data state reached by ANY interleaving satisfies
       the data invariant [tm_dinv]; [tm_reads_observe]: whenever a role is
       about to execute its [ldmatrix] read of chunk [kt] (A slot
       [kt mod STAGES] or B slot [STAGES + kt mod STAGES]) the slot holds
       [val kt], for every [%wfull] decision sequence for which chunk [kt] was
       issued; [tm_reach_read]: those read points are reachable;
       [tm_every_interleaving_has_data_run]: every [conc_reach_n] run of
       [cp_async_conc_pcs] is covered ([data_reach_complete]).
    3. [tm_cp_async_ring_hazard_free]: no interleaving errors (concurrent,
       lockstep whole program, and every data run).
    4. [tm_observed_a_slot] / [tm_observed_b_slot] are the images read from
       reached data states; [tm_cp_async_window_value_exact],
       [tm_epoch_refines_tile_machine] and [tm_epoch_step_refines_tm_step]
       conclude the unchanged [Tf32MmaGemm.v] statements ([tm_tile_values] /
       [tm_step]) consumed by [Tf32MmaGemmNumerics.v]. *)

From Stdlib Require Import ZArith.ZArith NArith.NArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import
  NvvmOps AsyncProtocolChecker AsyncCpAsyncRing EpochDataflow.
Import ListNotations.
Local Open Scope nat_scope.

(** ** 1. Window Image Type Matching [spec/machine/Tf32MmaGemm.v] *)

Record tm_window_image : Type := mk_tm_window_image {
  tmw_a : nat -> nat -> Z;
  tmw_b : nat -> nat -> Z
}.

Definition tm_tile_window (s : gt_shape) (t : gt_tile) (A B : nat -> Z)
    (kact tile kt : nat) : tm_window_image :=
  mk_tm_window_image
    (fun rho dk => sg_a_raw s t A kact tile rho (8 * kt + dk))
    (fun gam dk => sg_b_raw s t B kact tile gam (8 * kt + dk)).

Definition tm_img_a_register (img : tm_window_image) (m0 l i : nat) : Z :=
  let g := l / 4 in let tt := l mod 4 in
  tf32_rna_word (tmw_a img (m0 + g + 8 * (i mod 2)) (tt + 4 * (i / 2))).

Definition tm_img_b_register (img : tm_window_image) (n0 l i : nat) : Z :=
  let g := l / 4 in let tt := l mod 4 in
  tf32_rna_word (tmw_b img (n0 + g) (tt + 4 * i)).

Definition tm_img_step_input (img_a img_b : tm_window_image) (m0 n0 : nat)
    (seed : Z) (row col : nat) : mma_tf32_dot :=
  ptx_mma_input (tm_img_a_register img_a m0) (tm_img_b_register img_b n0) seed row col.

Lemma tm_img_step_input_exact : forall s t A B kact tile kt m0 n0 seed row col,
  let w := tm_tile_window s t A B kact tile kt in
  tm_img_step_input w w m0 n0 seed row col =
  tm_step_input s t A B kact tile m0 n0 kt seed row col.
Proof.
  intros s t A B kact tile kt m0 n0 seed row col w.
  unfold tm_img_step_input, tm_step_input, ptx_mma_input.
  f_equal; apply map_ext; intros x;
    unfold tm_img_a_register, tm_img_b_register, tm_a_register, tm_b_register, w, tm_tile_window;
    simpl; f_equal; f_equal; lia.
Qed.

(** ** 2. The Annotated Concurrent Data Program

    [tm_data_pcs] is the per-role ring program [cp_async_conc_pcs] of
    [AsyncCpAsyncRing.v] with values attached: the [cp.async] issue of chunk
    [t] carries the window image [val t] ([DCpIssue]), the zero-fill store of
    stage [STAGES - 1] carries [vz] ([DWrite]); everything else is [DAct].
    [tm_erase_data_pcs]: it erases exactly to [cp_async_conc_pcs]. *)

Definition tmd_bar {V : Type} : data_action V := DAct cp_bar.

Definition tmd_rd {V : Type} (stages r k : nat) : list (data_action V) :=
  [DAct (ActGenericRead r (cp_own stages 0 k)); DAct (ActGenericRead r (cp_own stages 1 k))].

Definition tmd_mid {V : Type} (stages : nat) (dec : nat -> bool) (val : nat -> V) (r k : nat)
    : list (data_action V) :=
  (if dec k then [DCpIssue r (cp_own stages r (k + (stages - 1))) (val (k + (stages - 1)))]
   else []) ++ [DAct (ActCpAsyncCommit r)].

Definition tmd_fill {V : Type} (stages : nat) (val : nat -> V) (r : nat) : list (data_action V) :=
  flat_map (fun j => [DCpIssue r (cp_own stages r j) (val j); DAct (ActCpAsyncCommit r)])
    (seq 0 (stages - 1)).

Definition tmd_open {V : Type} (stages : nat) (dec : nat -> bool) (val : nat -> V) (r k : nat)
    : list (data_action V) :=
  match k with
  | 0 => tmd_rd stages r 0
  | S k' => tmd_rd stages r (k' + 1) ++ tmd_mid stages dec val r k'
  end.

Definition tmd_seg {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    (r g : nat) : list (data_action V) :=
  match g with
  | 0 => [DWrite r (cp_own stages r (stages - 1)) (fun _ => vz)] ++ tmd_fill stages val r ++
         [DAct (ActCpAsyncWait r (stages - 2))]
  | S k => tmd_open stages dec val r k ++ [DAct (ActCpAsyncWait r (cp_wk stages n k))]
  end.

Definition tmd_segs_from {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    (r g : nat) : list (data_action V) :=
  concat (map (fun g' => tmd_seg stages n dec val vz r g' ++ [tmd_bar]) (seq g (S (S n) - g))).

Definition tmd_rest {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    (r g p : nat) : list (data_action V) :=
  skipn p (tmd_seg stages n dec val vz r g) ++ tmd_bar :: tmd_segs_from stages n dec val vz r (S g).

Definition tm_data_pcs {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    : data_pcs V :=
  [(RoleT0, tmd_rest stages n dec val vz RoleT0 0 0);
   (RoleT1, tmd_rest stages n dec val vz RoleT1 0 0)].

Section TmErase.
  Context {V : Type}.

  Lemma tm_skipn_map : forall (A B : Type) (f : A -> B) p (l : list A),
    map f (skipn p l) = skipn p (map f l).
  Proof. intros A B f p. induction p as [|p IH]; intros [|a l]; simpl; auto. Qed.

  Lemma tmd_fill_erase : forall stages (val : nat -> V) r,
    map erase_da (tmd_fill stages val r) = cp_fill stages r.
  Proof.
    intros. unfold tmd_fill, cp_fill. induction (seq 0 (stages - 1)) as [|j l IH];
      [reflexivity | cbn [flat_map map app]; rewrite <- IH; reflexivity].
  Qed.

  Lemma tmd_seg_erase : forall stages n dec (val : nat -> V) vz r g,
    map erase_da (tmd_seg stages n dec val vz r g) = cp_seg stages n dec r g.
  Proof.
    intros. destruct g as [|[|k]]; unfold tmd_seg, cp_seg, tmd_open, cp_open, tmd_rd, cp_rd,
      tmd_mid, cp_mid; rewrite ?map_app, ?tmd_fill_erase; [reflexivity | reflexivity|].
    destruct (dec k); reflexivity.
  Qed.

  Lemma tmd_segs_from_erase : forall stages n dec (val : nat -> V) vz r g,
    map erase_da (tmd_segs_from stages n dec val vz r g) = cp_segs_from stages n dec r g.
  Proof.
    intros. unfold tmd_segs_from, cp_segs_from. rewrite concat_map, map_map. f_equal.
    apply map_ext. intros g'. rewrite map_app, tmd_seg_erase. reflexivity.
  Qed.

  Lemma tmd_rest_erase : forall stages n dec (val : nat -> V) vz r g p,
    map erase_da (tmd_rest stages n dec val vz r g p) = cp_rest stages n dec r g p.
  Proof.
    intros. unfold tmd_rest, cp_rest. rewrite map_app, tm_skipn_map, tmd_seg_erase. cbn [map].
    rewrite tmd_segs_from_erase. reflexivity.
  Qed.

  Lemma tm_erase2 : forall (A B : list (data_action V)),
    erase_pcs [(RoleT0, A); (RoleT1, B)] = [(RoleT0, map erase_da A); (RoleT1, map erase_da B)].
  Proof. reflexivity. Qed.

  Theorem tm_erase_data_pcs : forall stages n dec (val : nat -> V) vz,
    erase_pcs (tm_data_pcs stages n dec val vz) = cp_async_conc_pcs stages n dec.
  Proof.
    intros. unfold tm_data_pcs, cp_async_conc_pcs. rewrite tm_erase2, !tmd_rest_erase,
      !cp_role_prog_rest. reflexivity.
  Qed.

  Lemma length_tmd_seg : forall stages n dec (val : nat -> V) vz r g,
    length (tmd_seg stages n dec val vz r g) = length (cp_seg stages n dec r g).
  Proof. intros. rewrite <- (tmd_seg_erase stages n dec val vz), length_map. reflexivity. Qed.

  Lemma tmd_nth_erase : forall stages n dec (val : nat -> V) vz r g p,
    erase_da (nth p (tmd_seg stages n dec val vz r g) tmd_bar) = nth p (cp_seg stages n dec r g) cp_bar.
  Proof.
    intros. rewrite <- (tmd_seg_erase stages n dec val vz). change cp_bar with (erase_da (@tmd_bar V)).
    rewrite map_nth. reflexivity.
  Qed.

  Lemma tm_forallb_concat : forall (A : Type) (f : A -> bool) (l : list (list A)),
    forallb f (concat l) = forallb (forallb f) l.
  Proof. intros A f l. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite forallb_app, IH. reflexivity. Qed.

  Lemma tmd_seg_wf : forall stages n dec (val : nat -> V) vz r g,
    forallb da_wf (tmd_seg stages n dec val vz r g) = true.
  Proof.
    intros. assert (Hf : forallb da_wf (tmd_fill stages val r) = true).
    { unfold tmd_fill. induction (seq 0 (stages - 1)) as [|j l IH]; [reflexivity|].
      cbn [flat_map]. rewrite forallb_app, IH. reflexivity. }
    destruct g as [|[|k]]; unfold tmd_seg, tmd_open, tmd_rd, tmd_mid; rewrite ?forallb_app, ?Hf;
      [reflexivity | reflexivity |]. destruct (dec k); reflexivity.
  Qed.

  Lemma tmd_rest_wf : forall stages n dec (val : nat -> V) vz r g p,
    forallb da_wf (tmd_rest stages n dec val vz r g p) = true.
  Proof.
    intros. unfold tmd_rest, tmd_segs_from. rewrite forallb_app. cbn [forallb].
    rewrite tm_forallb_concat. apply andb_true_intro. split.
    - pose proof (tmd_seg_wf stages n dec val vz r g) as H. rewrite <- (firstn_skipn p (tmd_seg stages n dec val vz r g)) in H.
      rewrite forallb_app in H. apply andb_true_iff in H. exact (proj2 H).
    - change (da_wf (@tmd_bar V)) with true. cbn [andb].
      apply forallb_forall. intros l Hl. apply in_map_iff in Hl as [g' [<- _]].
      rewrite forallb_app, tmd_seg_wf. reflexivity.
  Qed.

  Theorem tm_data_pcs_wf : forall stages n dec (val : nat -> V) vz,
    dpcs_wf (tm_data_pcs stages n dec val vz) = true.
  Proof. intros. unfold dpcs_wf, tm_data_pcs. cbn [forallb snd]. rewrite !tmd_rest_wf. reflexivity. Qed.

  Lemma tmd_rest_head : forall stages n dec (val : nat -> V) vz r g p,
    p < length (cp_seg stages n dec r g) ->
    tmd_rest stages n dec val vz r g p =
    nth p (tmd_seg stages n dec val vz r g) tmd_bar :: tmd_rest stages n dec val vz r g (S p).
  Proof.
    intros. unfold tmd_rest. rewrite (skipn_S_nth _ _ p tmd_bar) by (rewrite length_tmd_seg; assumption).
    reflexivity.
  Qed.

  Lemma tmd_rest_end : forall stages n dec (val : nat -> V) vz r g,
    tmd_rest stages n dec val vz r g (length (cp_seg stages n dec r g)) =
    tmd_bar :: tmd_segs_from stages n dec val vz r (S g).
  Proof. intros. unfold tmd_rest. rewrite <- (length_tmd_seg _ _ _ val vz), skipn_all. reflexivity. Qed.

  Lemma tmd_segs_from_rest : forall stages n dec (val : nat -> V) vz r g, g <= S n ->
    tmd_segs_from stages n dec val vz r g = tmd_rest stages n dec val vz r g 0.
  Proof.
    intros. unfold tmd_segs_from, tmd_rest.
    replace (S (S n) - g) with (S (S (S n) - S g)) by lia.
    cbn [seq map concat]. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma tmd_segs_from_end : forall stages n dec (val : nat -> V) vz r,
    tmd_segs_from stages n dec val vz r (S (S n)) = [].
  Proof. intros. unfold tmd_segs_from. rewrite Nat.sub_diag. reflexivity. Qed.

  (** Content of the segments: which writes and issues occur where. *)
  Lemma tmd_seg_issue : forall stages n dec (val : nat -> V) vz r g r1 X v,
    stages >= 3 ->
    In (DCpIssue r1 X v) (tmd_seg stages n dec val vz r g) ->
    r1 = r /\ exists t, g <= t /\ t < g + (stages - 1) /\ X = cp_own stages r t /\ v = val t.
  Proof.
    intros stages n dec val vz r g r1 X v Hs Hin.
    destruct g as [|[|k]]; unfold tmd_seg, tmd_open, tmd_rd, tmd_mid in Hin.
    - apply in_app_or in Hin as [Hin|Hin]; [destruct Hin as [E|[]]; discriminate|].
      apply in_app_or in Hin as [Hin|Hin]; [|destruct Hin as [E|[]]; discriminate].
      unfold tmd_fill in Hin. apply in_flat_map in Hin as [j [Hj Hin]]. apply in_seq in Hj.
      destruct Hin as [E|[E|[]]]; [|discriminate]. injection E as <- <- <-.
      split; [reflexivity|]. exists j. repeat split; lia.
    - destruct Hin as [E|[E|[E|[]]]]; discriminate.
    - repeat (apply in_app_or in Hin as [Hin|Hin]).
      + destruct Hin as [E|[E|[]]]; discriminate.
      + destruct (dec k); [|destruct Hin]. destruct Hin as [E|[]]. injection E as <- <- <-.
        split; [reflexivity|]. exists (k + (stages - 1)). repeat split; lia.
      + destruct Hin as [E|[]]; discriminate.
      + destruct Hin as [E|[]]; discriminate.
  Qed.

  Lemma tmd_seg_write : forall stages n dec (val : nat -> V) vz r g r1 X f,
    In (DWrite r1 X f) (tmd_seg stages n dec val vz r g) ->
    g = 0 /\ r1 = r /\ X = cp_own stages r (stages - 1).
  Proof.
    intros stages n dec val vz r g r1 X f Hin.
    destruct g as [|[|k]]; unfold tmd_seg, tmd_open, tmd_rd, tmd_mid in Hin.
    - apply in_app_or in Hin as [Hin|Hin]; [destruct Hin as [E|[]]; injection E as <- <- _; auto|].
      apply in_app_or in Hin as [Hin|Hin]; [|destruct Hin as [E|[]]; discriminate].
      unfold tmd_fill in Hin. apply in_flat_map in Hin as [j [_ Hin]].
      destruct Hin as [E|[E|[]]]; discriminate.
    - destruct Hin as [E|[E|[E|[]]]]; discriminate.
    - repeat (apply in_app_or in Hin as [Hin|Hin]).
      + destruct Hin as [E|[E|[]]]; discriminate.
      + destruct (dec k); [|destruct Hin]. destruct Hin as [E|[]]. discriminate.
      + destruct Hin as [E|[]]; discriminate.
      + destruct Hin as [E|[]]; discriminate.
  Qed.

End TmErase.

(** ** 3. Ring Facts Used by the Data Invariant *)

Definition tm_issued (stages : nat) (dec : nat -> bool) (t : nat) : Prop :=
  t < stages - 1 \/ dec (t - (stages - 1)) = true.

Definition tm_absq (qp : list (list slot_id) * list slot_id) : list slot_id :=
  snd qp ++ concat (fst qp).

Lemma tm_grp_issued : forall stages dec r t, tm_issued stages dec t ->
  cp_grp stages dec r t = [cp_own stages r t].
Proof.
  intros stages dec r t Hi. unfold cp_grp.
  destruct (t <? stages - 1) eqn:E; [reflexivity|]. apply Nat.ltb_ge in E.
  destruct Hi as [Hi|Hi]; [lia | rewrite Hi; reflexivity].
Qed.

Lemma tm_window_inj : forall stages r a t t0, stages >= 3 -> r < 2 ->
  a <= t -> t < a + stages -> a <= t0 -> t0 < a + stages ->
  cp_own stages r t = cp_own stages r t0 -> t = t0.
Proof.
  intros stages r a t t0 Hs Hr H1 H2 H3 H4 E.
  destruct (lt_eq_lt_dec t t0) as [[H|H]|H]; [|exact H|].
  - exfalso. apply (cp_own_ne_window stages r r t t0); (lia || congruence).
  - exfalso. apply (cp_own_ne_window stages r r t0 t); (lia || congruence).
Qed.

Lemma tm_queued_qp : forall stages n dec g pos V st r,
  cp_seg_inv stages n dec g pos V st -> r < 2 ->
  cp_queued st r = tm_absq (cp_qp stages n dec r g (pos r)).
Proof.
  intros stages n dec g pos V st r Hi Hr. unfold cp_queued, tm_absq.
  rewrite <- (ci_queue _ _ _ _ _ _ _ Hi r Hr). reflexivity.
Qed.

Lemma tm_abs_in : forall qp a X, In X (tm_absq (cp_abs qp a)) ->
  In X (tm_absq qp) \/ exists r0, a = ActCpAsyncIssue r0 X.
Proof.
  intros [q pd] a X H. unfold tm_absq in *.
  destruct a; cbn [cp_abs fst snd] in H; try (left; exact H).
  all: cbn [app fst snd] in H |- *; first
    [ destruct H as [<-|H]; [right; eexists; reflexivity | left; exact H]
    | left; rewrite concat_app in H; cbn [concat] in H; rewrite app_nil_r in H;
      apply in_app_or in H as [H|H]; apply in_or_app; [right|left]; assumption
    | left; apply in_app_or in H as [H|H]; apply in_or_app; [left; exact H|];
      right; eapply in_skipn_concat; exact H ].
Qed.

Lemma tm_tma_none : forall st st' x, (forall m, es_mbars st m = None) -> tma_lands st st' x = None.
Proof.
  intros st st' x H. unfold tma_lands, tma_slot_completes.
  destruct (sl_owner (es_slots st x)); try reflexivity. rewrite H. reflexivity.
Qed.

Lemma tm_mem_frame : forall V (d : data_state V) da st' X,
  (forall m, es_mbars (ds_epoch d) m = None) ->
  sl_owner (es_slots (ds_epoch d) X) = OwnerNone ->
  (forall r f, da <> DWrite r X f) ->
  ds_mem (data_effect d da st') X = ds_mem d X.
Proof.
  intros V d da st' X Hm Ho Hw. apply data_effect_mem_frame; [apply tm_tma_none; exact Hm|].
  destruct da as [r s f| | |a]; cbn [da_writes_mem]; try reflexivity.
  - destruct (Nat.eqb_spec X s) as [->|]; [exfalso; exact (Hw r f eq_refl) | reflexivity].
  - destruct a; try reflexivity. destruct (cp_slot_retires _ _ _ X) eqn:E; [|reflexivity].
    apply cp_slot_retires_owner in E. congruence.
Qed.

Lemma tm_owner_none : forall stages n dec g pos V st X,
  cp_seg_inv stages n dec g pos V st -> X < 2 * stages ->
  ~ In X (cp_queued st (cp_slot_role stages X)) -> sl_owner (es_slots st X) = OwnerNone.
Proof. intros stages n dec g pos V st X Hi HX Hn. exact (proj2 (ci_Q _ _ _ _ _ _ _ Hi X HX) Hn). Qed.

(** Every non-final segment ends with the [wait_group] that retires exactly
    the front group [cp_grp g] of the queue. *)
Lemma cp_seg_prewait : forall stages n dec r g, stages >= 3 -> g <= n ->
  exists pre,
    cp_seg stages n dec r g =
      pre ++ [ActCpAsyncWait r (if g =? 0 then stages - 2 else stages - 3)] /\
    fold_left cp_abs pre (cp_qstart stages dec r g, []) =
      (map (cp_grp stages dec r) (seq g (if g =? 0 then stages - 1 else stages - 2)), []).
Proof.
  intros stages n dec r g Hs Hg. destruct g as [|[|k]].
  - eexists. split.
    + unfold cp_seg. rewrite app_assoc. reflexivity.
    + rewrite fold_left_app. cbn [fold_left cp_abs cp_qstart]. unfold cp_fill.
      rewrite cp_fill_fold. cbn [app]. rewrite (map_grp_prologue stages dec r 0 (stages - 1)) by lia.
      reflexivity.
  - eexists. split.
    + unfold cp_seg, cp_wk. replace (Nat.eqb 0 n) with false by (symmetry; apply Nat.eqb_neq; lia).
      reflexivity.
    + unfold cp_open, cp_rd. reflexivity.
  - eexists. split.
    + unfold cp_seg, cp_wk. replace (Nat.eqb (S k) n) with false by (symmetry; apply Nat.eqb_neq; lia).
      reflexivity.
    + unfold cp_open. rewrite fold_left_app.
      change (fold_left cp_abs (cp_rd stages r (k + 1)) (cp_qstart stages dec r (S (S k)), @nil slot_id))
        with (cp_qstart stages dec r (S (S k)), @nil slot_id).
      unfold cp_mid. rewrite fold_left_app.
      replace (fold_left cp_abs (if dec k then [ActCpAsyncIssue r (cp_own stages r (k + (stages - 1)))] else [])
                 (cp_qstart stages dec r (S (S k)), @nil slot_id))
        with (cp_qstart stages dec r (S (S k)),
              if dec k then [cp_own stages r (k + (stages - 1))] else @nil slot_id)
        by (destruct (dec k); reflexivity).
      cbn [fold_left cp_abs fst snd cp_qstart Nat.eqb].
      replace (if dec k then [cp_own stages r (k + (stages - 1))] else []) with
        (cp_grp stages dec r (k + (stages - 1))) by (rewrite cp_grp_iter; reflexivity).
      replace (stages - 2) with (S (stages - 3)) by lia. rewrite seq_S, map_app.
      replace (S (S k) + (stages - 3)) with (k + (stages - 1)) by lia.
      replace (k + 2) with (S (S k)) by lia. reflexivity.
Qed.

Lemma tm_retire_front : forall stages dec st r g L keep,
  stages >= 3 -> r < 2 -> 1 <= L -> L <= stages - 1 -> L - keep = 1 -> tm_issued stages dec g ->
  rs_cp_queue (es_roles st r) = map (cp_grp stages dec r) (seq g L) ->
  rs_cp_pending (es_roles st r) = [] ->
  sl_owner (es_slots st (cp_own stages r g)) = OwnerCpAsync r ->
  cp_slot_retires st r keep (cp_own stages r g) = true.
Proof.
  intros stages dec st r g L keep Hs Hr HL1 HL2 Hk Hiss Hq Hp Ho.
  unfold cp_slot_retires. cbv zeta. rewrite Hq, Hp, length_map, length_seq, Hk, Ho.
  destruct L as [|L]; [lia|]. cbn [seq map firstn skipn concat app].
  rewrite (tm_grp_issued stages dec r g Hiss). cbn [app nat_in_list existsb]. rewrite Nat.eqb_refl.
  cbn [orb andb]. rewrite ?app_nil_r.
  replace (nat_in_list (cp_own stages r g) (concat (map (cp_grp stages dec r) (seq (S g) L)))) with false.
  - cbn [negb andb]. apply Nat.eqb_refl.
  - symmetry. apply nat_in_list_false_iff. intros Hin.
    apply cp_qstart_window in Hin as [t [Ht E]].
    apply (cp_own_ne_window stages r r g t); [lia|lia|lia|lia|lia|]; symmetry; exact E.
Qed.

(** ** 4. The Concurrent Data Invariant

    Indexed like [cp_conc_inv] by the segment [g] and role positions [pos]:
    - (Q) every chunk [t] of the current window [g .. g + STAGES - 2] queued
      by role [r] has its in-flight [cp.async] value [ds_cp r] = [val t];
    - (M1) inside segment [S k] (where chunk [k] is read) both slots of
      chunk [k] hold [val k] in memory (if chunk [k] was issued);
    - (M2) once role [r] passed the [wait_group] of segment [g], its slot of
      chunk [g] holds [val g]. *)

Definition tm_dfacts {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V)
    (g : nat) (pos : nat -> nat) (d : data_state V) : Prop :=
  (forall r t, r < 2 -> g <= t -> t < g + (stages - 1) ->
     In (cp_own stages r t) (cp_queued (ds_epoch d) r) ->
     ds_cp d r (cp_own stages r t) = Some (val t)) /\
  (forall k r', g = S k -> r' < 2 -> tm_issued stages dec k ->
     ds_mem d (cp_own stages r' k) = Some (val k)) /\
  (forall r, r < 2 -> pos r = length (cp_seg stages n dec r g) -> g <= n -> tm_issued stages dec g ->
     ds_mem d (cp_own stages r g) = Some (val g)).

Definition tm_at {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    (g : nat) (pos : nat -> nat) (d : data_state V) (p : data_pcs V) : Prop :=
  g <= S n /\
  pos RoleT0 <= length (cp_seg stages n dec RoleT0 g) /\
  pos RoleT1 <= length (cp_seg stages n dec RoleT1 g) /\
  p = [(RoleT0, tmd_rest stages n dec val vz RoleT0 g (pos RoleT0));
       (RoleT1, tmd_rest stages n dec val vz RoleT1 g (pos RoleT1))] /\
  (exists Vc, cp_seg_inv stages n dec g pos Vc (ds_epoch d)) /\
  tm_dfacts stages n dec val g pos d.

Definition tm_dinv {V : Type} (stages n : nat) (dec : nat -> bool) (val : nat -> V) (vz : V)
    (d : data_state V) (p : data_pcs V) : Prop :=
  (exists g pos, tm_at stages n dec val vz g pos d p) \/
  (p = [(RoleT0, []); (RoleT1, [])] /\ forall m, es_mbars (ds_epoch d) m = None).

Lemma tm_lookup2 : forall V r (A B X : list (data_action V)),
  lookup_dpc r [(RoleT0, A); (RoleT1, B)] = Some X ->
  (r = RoleT0 /\ X = A) \/ (r = RoleT1 /\ X = B).
Proof.
  intros V [|[|r]] A B X H; cbn in H; inversion H; subst; [left | right]; split; reflexivity.
Qed.

Lemma tm_issue_val : forall V stages n dec (val : nat -> V) vz r g r1 X v t,
  stages >= 3 -> r < 2 -> g <= t -> t < g + (stages - 1) -> X = cp_own stages r t ->
  In (DCpIssue r1 X v) (tmd_seg stages n dec val vz r g) -> r1 = r /\ v = val t.
Proof.
  intros V stages n dec val vz r g r1 X v t Hs Hr H1 H2 -> Hin.
  apply tmd_seg_issue in Hin as [-> [t0 [A [B [C ->]]]]]; [|exact Hs].
  split; [reflexivity|]. f_equal. symmetry. apply (tm_window_inj stages r g t t0); [exact Hs | exact Hr | lia | lia | lia | lia | exact C].
Qed.

(** ** 5. Preservation of the Data Invariant *)

Lemma tm_at_local : forall V stages n dec (val : nat -> V) vz g pos d p r da rest st',
  stages >= 3 -> tm_at stages n dec val vz g pos d p ->
  lookup_dpc r p = Some (da :: rest) -> is_local_action (erase_da da) = true ->
  epoch_step_outcome (ds_epoch d) (erase_da da) = StepOk st' ->
  tm_at stages n dec val vz g (cp_upd pos r) (data_effect d da st') (update_dpc r rest p).
Proof.
  intros V stages n dec val vz g pos d p r da rest st' Hs Hat Hlk Hla Hok.
  destruct Hat as [Hg [H0 [H1 [-> [[Vc Hi] [FQ [FM1 FM2]]]]]]].
  assert (Hr : r < 2 /\ tmd_rest stages n dec val vz r g (pos r) = da :: rest).
  { apply tm_lookup2 in Hlk as [[-> E]|[-> E]]; (split; [cbv; lia | symmetry; exact E]). }
  destruct Hr as [Hr Heq].
  assert (Hle : pos r <= length (cp_seg stages n dec r g))
    by (destruct r as [|[|]]; [exact H0 | exact H1 | lia]).
  destruct (Nat.lt_ge_cases (pos r) (length (cp_seg stages n dec r g))) as [Hlt|Hge].
  2:{ exfalso. assert (E : pos r = length (cp_seg stages n dec r g)) by lia.
      rewrite E, tmd_rest_end in Heq. injection Heq as Hda _. subst da. cbv in Hla. discriminate. }
  rewrite tmd_rest_head in Heq by exact Hlt. injection Heq as Hda Hrest. subst rest.
  remember (nth (pos r) (tmd_seg stages n dec val vz r g) tmd_bar) as DA eqn:EDA. subst da.
  assert (HDA_in : In DA (tmd_seg stages n dec val vz r g))
    by (rewrite EDA; apply nth_In; rewrite length_tmd_seg; exact Hlt).
  assert (HDA_wf : da_wf DA = true)
    by (exact (proj1 (forallb_forall _ _) (tmd_seg_wf stages n dec val vz r g) DA HDA_in)).
  assert (HDA_er : erase_da DA = nth (pos r) (cp_seg stages n dec r g) cp_bar)
    by (rewrite EDA; apply tmd_nth_erase).
  rewrite HDA_er in Hok.
  destruct (cp_local_step stages n dec g pos Vc (ds_epoch d) r Hs Hr Hlt Hi) as [st2 [Hst2 Hi2]].
  apply epoch_step_outcome_ok_iff in Hok. rewrite Hok in Hst2. injection Hst2 as <-.
  set (st := ds_epoch d) in *.
  assert (Hmb : forall m, es_mbars st m = None) by (exact (ci_mbars _ _ _ _ _ _ _ Hi)).
  assert (Hqp : cp_qp stages n dec r g (S (pos r)) = cp_abs (cp_qp stages n dec r g (pos r)) (erase_da DA))
    by (rewrite HDA_er; apply cp_qp_S; exact Hlt).
  assert (Hq_act : forall X, In X (cp_queued st' r) ->
            In X (cp_queued st r) \/ exists v, DA = DCpIssue r X v).
  { intros X HX. rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hi2 Hr), cp_upd_same, Hqp in HX.
    apply tm_abs_in in HX as [HX|[r0 E]]; [left; rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hi Hr); exact HX|].
    right. destruct DA as [r1 s f| r1 s v| r1 m svs| a]; cbn [erase_da] in E; try discriminate.
    - injection E as -> ->. apply tmd_seg_issue in HDA_in as [-> _]; [|exact Hs].
      exists v. reflexivity.
    - subst a. discriminate HDA_wf. }
  assert (Hq_oth : forall r1, r1 < 2 -> r1 <> r -> cp_queued st' r1 = cp_queued st r1).
  { intros r1 Hr1 Hne. rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hi2 Hr1), (tm_queued_qp _ _ _ _ _ _ _ _ Hi Hr1).
    rewrite cp_upd_other by exact Hne. reflexivity. }
  assert (Hissue_r : forall r0 X v, DA = DCpIssue r0 X v -> r0 = r).
  { intros r0 X v E. rewrite E in HDA_in. apply tmd_seg_issue in HDA_in as [-> _]; [reflexivity | exact Hs]. }
  unfold RoleT0, RoleT1 in H0, H1 |- *. split; [exact Hg|]. split; [destruct r as [|[|]]; [rewrite cp_upd_same; unfold RoleT0, RoleT1 in *; lia | rewrite cp_upd_other by (cbv; lia); exact H0 | lia]|].
  split; [destruct r as [|[|]]; [rewrite cp_upd_other by (cbv; lia); exact H1 | rewrite cp_upd_same; unfold RoleT0, RoleT1 in *; lia | lia]|].
  split; [destruct r as [|[|]]; [reflexivity | reflexivity | lia]|].
  split; [exists Vc; exact Hi2|].
  split; [|split].
  - intros r1 t Hr1 Hg1 Ht1 Hin. rewrite data_effect_epoch in Hin. rewrite data_effect_cp.
    destruct (Nat.eq_dec r1 r) as [->|Hne].
    + destruct (Hq_act _ Hin) as [Hin'|[v Ev]].
      * destruct DA as [r0 s f| r0 s v| r0 m svs| a]; try (apply FQ; assumption).
        destruct (Nat.eqb_spec r r0) as [<-|]; destruct (Nat.eqb_spec (cp_own stages r t) s) as [Es|];
          cbn [andb]; try (apply FQ; assumption).
        destruct (tm_issue_val V stages n dec val vz r g r s v t Hs Hr Hg1 Ht1 (eq_sym Es) HDA_in) as [_ ->].
        reflexivity.
      * rewrite Ev in HDA_in |- *. rewrite !Nat.eqb_refl. cbn [andb].
        destruct (tm_issue_val V stages n dec val vz r g r _ v t Hs Hr Hg1 Ht1 eq_refl HDA_in) as [_ ->].
        reflexivity.
    + rewrite (Hq_oth r1 Hr1 Hne) in Hin.
      destruct DA as [r0 s f| r0 s v| r0 m svs| a]; try (apply FQ; assumption).
      rewrite (Hissue_r r0 s v eq_refl). destruct (Nat.eqb_spec r1 r); [contradiction|].
      cbn [andb]. apply FQ; assumption.
  - intros k r' Hk Hr' Hiss. subst g.
    rewrite tm_mem_frame; [apply FM1; auto | exact Hmb | |].
    + apply (tm_owner_none _ _ _ _ _ _ _ _ Hi); [apply cp_own_lt; lia|].
      rewrite cp_slot_role_own by lia. exact (proj1 (ci_Rd _ _ _ _ _ _ _ Hi k r' eq_refl Hr')).
    + intros r0 f0 E. rewrite E in HDA_in. apply tmd_seg_write in HDA_in as [Hg0 _]. discriminate.
  - intros r1 Hr1 Hp1 Hgn Hiss.
    destruct (Nat.eq_dec r1 r) as [->|Hne].
    + rewrite cp_upd_same in Hp1.
      destruct (cp_seg_prewait stages n dec r g Hs Hgn) as [pre [Eseg Efold]].
      set (keep := if g =? 0 then stages - 2 else stages - 3) in *.
      set (L := if g =? 0 then stages - 1 else stages - 2) in *.
      assert (Hpr : pos r = length pre) by (rewrite Eseg, length_app in Hp1; cbn [length] in Hp1; lia).
      assert (Ew : erase_da DA = ActCpAsyncWait r keep).
      { rewrite HDA_er, Eseg, Hpr, app_nth2, Nat.sub_diag by lia. reflexivity. }
      assert (EDAw : DA = DAct (ActCpAsyncWait r keep)).
      { destruct DA; cbn [erase_da] in Ew; try discriminate. rewrite Ew. reflexivity. }
      assert (Hq : (rs_cp_queue (es_roles st r), rs_cp_pending (es_roles st r)) =
                   (map (cp_grp stages dec r) (seq g L), [])).
      { rewrite (ci_queue _ _ _ _ _ _ _ Hi r Hr). unfold cp_qp. rewrite Eseg, Hpr, firstn_app,
          firstn_all, Nat.sub_diag, firstn_O, app_nil_r. exact Efold. }
      injection Hq as Hq Hp.
      assert (Hin : In (cp_own stages r g) (cp_queued st r)).
      { unfold cp_queued. rewrite Hq, Hp. cbn [app].
        assert (HL : L = S (L - 1)) by (unfold L; destruct (g =? 0); lia).
        rewrite HL. cbn [seq map concat]. rewrite tm_grp_issued by exact Hiss. left. reflexivity. }
      assert (Ho : sl_owner (es_slots st (cp_own stages r g)) = OwnerCpAsync r).
      { pose proof (proj1 (ci_Q _ _ _ _ _ _ _ Hi (cp_own stages r g) ltac:(apply cp_own_lt; lia))) as HQ.
        rewrite cp_slot_role_own in HQ by lia. exact (HQ Hin). }
      rewrite EDAw, data_effect_cp_wait_commits.
      * apply FQ; [exact Hr | lia | lia | exact Hin].
      * apply (tm_retire_front stages dec st r g L keep Hs Hr); try assumption;
          unfold L, keep; destruct (g =? 0); lia.
    + rewrite cp_upd_other in Hp1 by exact Hne.
      rewrite tm_mem_frame; [apply FM2; auto | exact Hmb | |].
      * apply (tm_owner_none _ _ _ _ _ _ _ _ Hi); [apply cp_own_lt; lia|].
        rewrite cp_slot_role_own by lia. rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hi Hr1).
        unfold cp_qp. rewrite Hp1, firstn_all, cp_seg_end by lia. unfold tm_absq. cbn [fst snd app].
        apply cp_qstart_read_free; lia.
      * intros r0 f0 E. rewrite E in HDA_in. apply tmd_seg_write in HDA_in as [_ [_ Ex]].
        apply cp_own_inj in Ex as [Er _]; [lia | lia | lia | exact Hr].
Qed.

Lemma tm_advance2 : forall V (A B : list (data_action V)),
  advance_barrier_dpcs [RoleT0; RoleT1] [(RoleT0, tmd_bar :: A); (RoleT1, tmd_bar :: B)] =
  [(RoleT0, A); (RoleT1, B)].
Proof. reflexivity. Qed.

Lemma length_cp_seg_S : forall stages n dec r k, 3 <= length (cp_seg stages n dec r (S k)).
Proof.
  intros. unfold cp_seg, cp_open, cp_rd. destruct k; rewrite ?length_app; cbn [length]; lia.
Qed.

Lemma length_cp_seg_pos : forall stages n dec r g, 0 < length (cp_seg stages n dec r g).
Proof. intros. destruct g; unfold cp_seg; rewrite !length_app; cbn [length]; lia. Qed.

Lemma tm_at_bar : forall V stages n dec (val : nat -> V) vz g pos d p b ps th st',
  stages >= 3 -> tm_at stages n dec val vz g pos d p -> ps <> [] ->
  all_at_barrier b ps th (erase_pcs p) ->
  epoch_step_outcome (ds_epoch d) (ActBarSync b ps th) = StepOk st' ->
  (g <= n /\ tm_at stages n dec val vz (S g) (fun _ => 0)
                (data_effect d (DAct (ActBarSync b ps th)) st') (advance_barrier_dpcs ps p)) \/
  (g = S n /\ advance_barrier_dpcs ps p = [(RoleT0, []); (RoleT1, [])] /\
   forall m, es_mbars st' m = None).
Proof.
  intros V stages n dec val vz g pos d p b ps th st' Hs Hat Hne Hall Hok.
  destruct Hat as [Hg [H0 [H1 [-> [[Vc Hi] [FQ [FM1 FM2]]]]]]].
  rewrite tm_erase2, !tmd_rest_erase in Hall.
  destruct (cp_bar_shape stages n dec g pos b ps th H0 H1 Hne Hall) as [Hb [E0 E1]].
  destruct (cp_inv_bar stages n dec g pos Vc (ds_epoch d) Hs Hg E0 E1 Hi) as [st2 [Hst2 [Hmb2 Hnext]]].
  rewrite Hb in Hok. apply epoch_step_outcome_ok_iff in Hok. rewrite Hok in Hst2. injection Hst2 as <-.
  unfold cp_bar in Hb. injection Hb as -> -> ->.
  rewrite E0, E1, !tmd_rest_end, tm_advance2.
  assert (Hmb : forall m, es_mbars (ds_epoch d) m = None) by exact (ci_mbars _ _ _ _ _ _ _ Hi).
  assert (Hmem : forall X, ds_mem (data_effect d (DAct (ActBarSync 0 [RoleT0; RoleT1] 128)) st') X =
                           ds_mem d X).
  { intros X. apply data_effect_mem_frame; [apply tm_tma_none; exact Hmb | reflexivity]. }
  destruct (Nat.le_gt_cases g n) as [Hgn|Hgn].
  - left. split; [exact Hgn|]. specialize (Hnext Hgn).
    assert (Hqs : forall r, r < 2 -> cp_queued st' r = concat (cp_qstart stages dec r (S g)) /\
                                     cp_queued (ds_epoch d) r = concat (cp_qstart stages dec r (S g))).
    { intros r Hr. split.
      - rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hnext Hr). reflexivity.
      - rewrite (tm_queued_qp _ _ _ _ _ _ _ _ Hi Hr). unfold cp_qp.
        assert (Hpr : pos r = length (cp_seg stages n dec r g))
          by (destruct r as [|[|]]; [exact E0 | exact E1 | lia]).
        rewrite Hpr, firstn_all, cp_seg_end by lia. reflexivity. }
    split; [lia|]. split; [cbn; lia|]. split; [cbn; lia|].
    split; [rewrite !tmd_segs_from_rest by lia; reflexivity|].
    split; [exists (cp_vc st' RoleT0); exact Hnext|].
    split; [|split].
    + intros r t Hr Hg1 Ht1 Hin. rewrite data_effect_epoch in Hin. rewrite data_effect_cp.
      cbv beta iota. destruct (Hqs r Hr) as [Hq' Hq].
      rewrite Hq' in Hin.
      assert (Ht' : exists t', g + 1 <= t' /\ t' < g + (stages - 1) /\ cp_own stages r t = cp_own stages r t').
      { destruct g as [|g']; cbn [cp_qstart] in Hin; apply cp_qstart_window in Hin as [t' [A B]];
          exists t'; repeat split; (lia || exact B). }
      destruct Ht' as [t' [A [B C]]].
      assert (t = t') as <- by (apply (tm_window_inj stages r (S g) t t'); (lia || exact Hs || exact Hr || exact C)).
      apply FQ; [exact Hr | lia | lia | rewrite Hq; exact Hin].
    + intros k r' Hk Hr' Hiss. injection Hk as <-. rewrite Hmem.
      apply FM2; [exact Hr' | destruct r' as [|[|]]; [exact E0 | exact E1 | lia] | exact Hgn | exact Hiss].
    + intros r Hr Hp. exfalso. cbv beta in Hp. pose proof (length_cp_seg_pos stages n dec r (S g)). lia.
  - right. assert (g = S n) as -> by lia. rewrite !tmd_segs_from_end. split; [reflexivity|].
    split; [reflexivity | exact Hmb2].
Qed.

Lemma tm_dinv_step : forall V stages n dec (val : nat -> V) vz d p d' p',
  stages >= 3 -> tm_dinv stages n dec val vz d p -> data_conc_step d p d' p' ->
  tm_dinv stages n dec val vz d' p'.
Proof.
  intros V stages n dec val vz d p d' p' Hs Hinv Hstep.
  destruct Hstep as [dst dpcs r da rest st' Hlk Hwf Hla Hok
                    | dst dpcs b ps th st' Hne Hall Hok
                    | dst dpcs m mb st' Hmb Hlt Hok].
  - destruct Hinv as [[g [pos Hat]] | [-> _]].
    + left. exists g, (cp_upd pos r). eapply tm_at_local; eassumption.
    + exfalso. apply tm_lookup2 in Hlk as [[_ E]|[_ E]]; discriminate.
  - destruct Hinv as [[g [pos Hat]] | [-> _]].
    + destruct (tm_at_bar V stages n dec val vz g pos dst dpcs b ps th st' Hs Hat Hne Hall Hok)
        as [[_ H]|[_ [-> Hm]]].
      * left. exists (S g), (fun _ => 0). exact H.
      * right. split; [reflexivity | exact Hm].
    + exfalso. destruct ps as [|q ps']; [contradiction|].
      destruct (Hall q (or_introl eq_refl)) as [rest Hl]. exact (cp_done_lookup _ _ _ Hl).
  - exfalso. destruct Hinv as [[g [pos [_ [_ [_ [_ [[Vc Hi] _]]]]]]] | [_ Hm]].
    + rewrite (ci_mbars _ _ _ _ _ _ _ Hi m) in Hmb. discriminate.
    + rewrite Hm in Hmb. discriminate.
Qed.

Definition tm_init_dstate {V : Type} (stages : nat) : data_state V :=
  init_data_state (cp_async_init_state stages).

Lemma tm_at_init : forall V stages n dec (val : nat -> V) vz, stages >= 3 ->
  tm_at stages n dec val vz 0 (fun _ => 0) (tm_init_dstate stages) (tm_data_pcs stages n dec val vz).
Proof.
  intros V stages n dec val vz Hs.
  split; [lia|]. split; [cbn; lia|]. split; [cbn; lia|]. split; [reflexivity|]. split.
  - exists (fun _ => 0). constructor.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + intros m. reflexivity.
    + intros r x _. lia.
    + intros r _. reflexivity.
    + intros X. split; cbn; [intros w e H; discriminate | intros w e []].
    + intros X _. split; [intros [] | intros _; reflexivity].
    + intros X _ _ [H|H]; [lia | exfalso; exact (cp_touched0_zero _ _ _ H)].
    + intros _ X _ _. reflexivity.
    + intros k r' H. discriminate.
    + intros k r H. discriminate.
    + split; [left; reflexivity | intros r; repeat split].
  - split; [|split].
    + intros r t _ _ _ Hin. destruct Hin.
    + intros k r' H. discriminate.
    + intros r _ Hp. exfalso. rewrite length_cp_seg0 in Hp by lia. cbn in Hp. lia.
Qed.

Lemma tm_dinv_init : forall V stages n dec (val : nat -> V) vz, stages >= 3 ->
  tm_dinv stages n dec val vz (tm_init_dstate stages) (tm_data_pcs stages n dec val vz).
Proof. intros. left. exists 0, (fun _ => 0). apply tm_at_init. assumption. Qed.

(** Every data state reached by ANY concurrent interleaving satisfies the
    data invariant. *)
Theorem tm_reach_dinv : forall V stages n dec (val : nat -> V) vz k d p,
  stages >= 3 ->
  data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p ->
  tm_dinv stages n dec val vz d p.
Proof.
  intros V stages n dec val vz k d p Hs Hr.
  exact (data_reach_inv V (tm_dinv stages n dec val vz) _ _ (tm_dinv_init V stages n dec val vz Hs)
           (fun d1 p1 d2 p2 Hi Hst => tm_dinv_step V stages n dec val vz d1 p1 d2 p2 Hs Hi Hst) k d p Hr).
Qed.

(** ** 6. Every Interleaving's Reads Observe the Issued Window Value *)

Lemma tm_segs_len_mono : forall stages n dec r d h, h + d <= S (S n) ->
  length (cp_segs_from stages n dec r (h + d)) <= length (cp_segs_from stages n dec r h).
Proof.
  intros stages n dec r d. induction d as [|d IH]; intros h Hh; [rewrite Nat.add_0_r; lia|].
  replace (h + S d) with (S h + d) by lia. etransitivity; [apply IH; lia|].
  rewrite (cp_segs_from_cons stages n dec r h) by lia. rewrite length_app. cbn [length]. lia.
Qed.

Lemma tm_rest_len : forall stages n dec r g p,
  length (cp_rest stages n dec r g p) =
  length (cp_seg stages n dec r g) - p + S (length (cp_segs_from stages n dec r (S g))).
Proof. intros. unfold cp_rest. rewrite length_app, length_skipn. cbn [length]. reflexivity. Qed.

Lemma tm_rest_inj : forall V stages n dec (val : nat -> V) vz r g p g' p',
  g <= S n -> g' <= S n ->
  p <= length (cp_seg stages n dec r g) -> p' <= length (cp_seg stages n dec r g') ->
  tmd_rest stages n dec val vz r g p = tmd_rest stages n dec val vz r g' p' -> g = g' /\ p = p'.
Proof.
  intros V stages n dec val vz r g p g' p' Hg Hg' Hp Hp' E.
  apply (f_equal (map erase_da)) in E. rewrite !tmd_rest_erase in E.
  apply (f_equal (@length _)) in E. rewrite !tm_rest_len in E.
  assert (Hlt : forall a b q q', a < b -> b <= S n -> q <= length (cp_seg stages n dec r a) ->
            q' <= length (cp_seg stages n dec r b) ->
            length (cp_seg stages n dec r b) - q' + S (length (cp_segs_from stages n dec r (S b))) <
            length (cp_seg stages n dec r a) - q + S (length (cp_segs_from stages n dec r (S a)))).
  { intros a b q q' Hab Hb Hq Hq'.
    pose proof (tm_segs_len_mono stages n dec r (b - S a) (S a) ltac:(lia)) as M.
    replace (S a + (b - S a)) with b in M by lia.
    rewrite (cp_segs_from_cons stages n dec r b) in M by lia. rewrite length_app in M. cbn [length] in M.
    lia. }
  destruct (lt_eq_lt_dec g g') as [[H|H]|H].
  - exfalso. specialize (Hlt g g' p p' H Hg' Hp Hp'). lia.
  - subst g'. split; [reflexivity | lia].
  - exfalso. specialize (Hlt g' g p' p H Hg Hp' Hp). lia.
Qed.

(** For EVERY data state [d] reached by ANY interleaving of [tm_data_pcs] in
    which role [r] is about to execute the read of slot [cp_own r' kt] in
    segment [S kt] (its program counter is [tmd_rest r (S kt) r']), that slot
    holds [val kt]; the read then records it in [ds_loc r]
    ([data_effect_read_records]). *)
Theorem tm_reads_observe : forall V stages n dec (val : nat -> V) vz k d p r r' kt,
  stages >= 3 -> r < 2 -> r' < 2 -> kt <= n -> tm_issued stages dec kt ->
  data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p ->
  lookup_dpc r p = Some (tmd_rest stages n dec val vz r (S kt) r') ->
  ds_mem d (cp_own stages r' kt) = Some (val kt).
Proof.
  intros V stages n dec val vz k d p r r' kt Hs Hr Hr' Hkt Hiss Hreach Hlk.
  destruct (tm_reach_dinv V stages n dec val vz k d p Hs Hreach) as [[g [pos Hat]] | [-> _]].
  - destruct Hat as [Hg [H0 [H1 [-> [_ [_ [FM1 _]]]]]]].
    assert (Hlen := length_cp_seg_S stages n dec r kt).
    apply tm_lookup2 in Hlk as [[-> E]|[-> E]];
      apply tm_rest_inj in E as [Eg Ep]; try lia; subst g; apply FM1; auto.
  - exfalso. apply tm_lookup2 in Hlk as [[_ E]|[_ E]];
      apply (f_equal (@length _)) in E; unfold tmd_rest in E; rewrite length_app in E;
      cbn [length] in E; lia.
Qed.

(** *** Reachability of every read point (non-vacuity) *)

Lemma tm_reach_trans : forall V a b (d d1 d2 : data_state V) p p1 p2,
  data_conc_reach_n a d p d1 p1 -> data_conc_reach_n b d1 p1 d2 p2 ->
  data_conc_reach_n (a + b) d p d2 p2.
Proof.
  intros V a b d d1 d2 p p1 p2 H1 H2. induction H1; [exact H2|].
  cbn. econstructor; [eassumption | apply IHdata_conc_reach_n; exact H2].
Qed.

Lemma tm_at_step_local : forall V stages n dec (val : nat -> V) vz g pos d p r,
  stages >= 3 -> tm_at stages n dec val vz g pos d p -> r < 2 ->
  pos r < length (cp_seg stages n dec r g) ->
  exists d' p', data_conc_step d p d' p' /\ tm_at stages n dec val vz g (cp_upd pos r) d' p'.
Proof.
  intros V stages n dec val vz g pos d p r Hs Hat Hr Hlt.
  pose proof Hat as Hat0. destruct Hat as [_ [_ [_ [-> [[Vc Hi] _]]]]].
  destruct (cp_local_step stages n dec g pos Vc (ds_epoch d) r Hs Hr Hlt Hi) as [st2 [Hst2 _]].
  assert (Hlk : lookup_dpc r [(RoleT0, tmd_rest stages n dec val vz RoleT0 g (pos RoleT0));
                              (RoleT1, tmd_rest stages n dec val vz RoleT1 g (pos RoleT1))] =
                Some (nth (pos r) (tmd_seg stages n dec val vz r g) tmd_bar ::
                      tmd_rest stages n dec val vz r g (S (pos r)))).
  { rewrite <- tmd_rest_head by exact Hlt. destruct r as [|[|]]; [reflexivity | reflexivity | lia]. }
  assert (Hloc : is_local_action (erase_da (nth (pos r) (tmd_seg stages n dec val vz r g) tmd_bar)) = true).
  { rewrite tmd_nth_erase. apply (cp_seg_local stages n dec r g). apply nth_In. exact Hlt. }
  assert (Hwf : da_wf (nth (pos r) (tmd_seg stages n dec val vz r g) tmd_bar) = true).
  { apply (proj1 (forallb_forall _ _) (tmd_seg_wf stages n dec val vz r g)). apply nth_In.
    rewrite length_tmd_seg. exact Hlt. }
  assert (Hok : epoch_step_outcome (ds_epoch d) (erase_da (nth (pos r) (tmd_seg stages n dec val vz r g) tmd_bar))
                = StepOk st2) by (rewrite tmd_nth_erase; apply epoch_step_outcome_ok_iff; exact Hst2).
  eexists _, _. split; [eapply DConcLocal; eassumption|].
  exact (tm_at_local V stages n dec val vz g pos d _ r _ _ st2 Hs Hat0 Hlk Hloc Hok).
Qed.

Lemma tm_run_role : forall V stages n dec (val : nat -> V) vz m r g pos d p,
  stages >= 3 -> tm_at stages n dec val vz g pos d p -> r < 2 ->
  pos r + m <= length (cp_seg stages n dec r g) ->
  exists pos' d' p', data_conc_reach_n m d p d' p' /\ tm_at stages n dec val vz g pos' d' p' /\
    pos' r = pos r + m /\ (forall r'', r'' <> r -> pos' r'' = pos r'').
Proof.
  intros V stages n dec val vz m. induction m as [|m IH]; intros r g pos d p Hs Hat Hr Hle.
  - exists pos, d, p. split; [constructor|]. split; [exact Hat|]. split; [lia | reflexivity].
  - destruct (tm_at_step_local V stages n dec val vz g pos d p r Hs Hat Hr ltac:(lia)) as [d1 [p1 [Hst Hat1]]].
    destruct (IH r g (cp_upd pos r) d1 p1 Hs Hat1 Hr ltac:(rewrite cp_upd_same; lia))
      as [pos' [d' [p' [Hrc [Hat' [Hp1 Hp2]]]]]].
    exists pos', d', p'. split; [econstructor; eassumption|]. split; [exact Hat'|].
    split; [rewrite Hp1, cp_upd_same; lia|].
    intros r'' Hne. rewrite (Hp2 r'' Hne), cp_upd_other by exact Hne. reflexivity.
Qed.

Lemma tm_at_step_bar : forall V stages n dec (val : nat -> V) vz g pos d p,
  stages >= 3 -> tm_at stages n dec val vz g pos d p -> g <= n ->
  pos RoleT0 = length (cp_seg stages n dec RoleT0 g) ->
  pos RoleT1 = length (cp_seg stages n dec RoleT1 g) ->
  exists d' p', data_conc_step d p d' p' /\ tm_at stages n dec val vz (S g) (fun _ => 0) d' p'.
Proof.
  intros V stages n dec val vz g pos d p Hs Hat Hgn E0 E1.
  pose proof Hat as Hat0. destruct Hat as [Hg [_ [_ [-> [[Vc Hi] _]]]]].
  destruct (cp_inv_bar stages n dec g pos Vc (ds_epoch d) Hs Hg E0 E1 Hi) as [st2 [Hst2 _]].
  assert (Hall : all_at_barrier 0 [RoleT0; RoleT1] 128
                   (erase_pcs [(RoleT0, tmd_rest stages n dec val vz RoleT0 g (pos RoleT0));
                               (RoleT1, tmd_rest stages n dec val vz RoleT1 g (pos RoleT1))])).
  { rewrite tm_erase2, !tmd_rest_erase. intros r Hr. rewrite E0, E1, !cp_rest_end.
    destruct Hr as [<-|[<-|[]]]; eexists; reflexivity. }
  assert (Hok : epoch_step_outcome (ds_epoch d) (ActBarSync 0 [RoleT0; RoleT1] 128) = StepOk st2)
    by (apply epoch_step_outcome_ok_iff; exact Hst2).
  assert (Hne : [RoleT0; RoleT1] <> []) by discriminate.
  eexists _, _. split; [eapply DConcBarrier; eassumption|].
  destruct (tm_at_bar V stages n dec val vz g pos d _ 0 _ 128 st2 Hs Hat0 Hne Hall Hok)
    as [[_ H]|[Hgn' _]]; [exact H | lia].
Qed.

Lemma tm_reach_seg : forall V stages n dec (val : nat -> V) vz g,
  stages >= 3 -> g <= S n ->
  exists k d p pos, data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p /\
    tm_at stages n dec val vz g pos d p /\ pos RoleT0 = 0 /\ pos RoleT1 = 0.
Proof.
  intros V stages n dec val vz g Hs. induction g as [|g IH]; intros Hg.
  - exists 0, (tm_init_dstate stages), (tm_data_pcs stages n dec val vz), (fun _ => 0).
    split; [constructor|]. split; [apply tm_at_init; exact Hs | split; reflexivity].
  - destruct (IH ltac:(lia)) as [k [d [p [pos [Hr [Hat [P0 P1]]]]]]].
    destruct (tm_run_role V stages n dec val vz (length (cp_seg stages n dec RoleT0 g)) RoleT0 g pos d p
                Hs Hat ltac:(cbv; lia) ltac:(rewrite P0; lia)) as [pos1 [d1 [p1 [Hr1 [Hat1 [Q0 Q1]]]]]].
    destruct (tm_run_role V stages n dec val vz (length (cp_seg stages n dec RoleT1 g)) RoleT1 g pos1 d1 p1
                Hs Hat1 ltac:(cbv; lia) ltac:(rewrite (Q1 RoleT1 ltac:(discriminate)), P1; lia))
      as [pos2 [d2 [p2 [Hr2 [Hat2 [R1 R0]]]]]].
    destruct (tm_at_step_bar V stages n dec val vz g pos2 d2 p2 Hs Hat2 ltac:(lia)
                ltac:(rewrite (R0 RoleT0 ltac:(discriminate)), Q0, P0; lia)
                ltac:(rewrite R1, (Q1 RoleT1 ltac:(discriminate)), P1; lia)) as [d3 [p3 [Hst3 Hat3]]].
    exists (k + length (cp_seg stages n dec RoleT0 g) + length (cp_seg stages n dec RoleT1 g) + 1), d3, p3,
      (fun _ => 0).
    split; [|split; [exact Hat3 | split; reflexivity]].
    eapply tm_reach_trans; [eapply tm_reach_trans; [eapply tm_reach_trans; [exact Hr | exact Hr1] | exact Hr2]
                           | econstructor; [exact Hst3 | constructor]].
Qed.

(** Role [RoleT0] reaches the read point of slot [cp_own r' kt] for every
    [kt <= n] in some interleaving. *)
Lemma tm_reach_read : forall V stages n dec (val : nat -> V) vz kt r',
  stages >= 3 -> kt <= n -> r' < 2 ->
  exists k d p, data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p /\
    lookup_dpc RoleT0 p = Some (tmd_rest stages n dec val vz RoleT0 (S kt) r').
Proof.
  intros V stages n dec val vz kt r' Hs Hkt Hr'.
  destruct (tm_reach_seg V stages n dec val vz (S kt) Hs ltac:(lia)) as [k [d [p [pos [Hr [Hat [P0 P1]]]]]]].
  destruct r' as [|[|]]; [| |lia].
  - exists k, d, p. split; [exact Hr|]. destruct Hat as [_ [_ [_ [-> _]]]].
    change (Some (tmd_rest stages n dec val vz RoleT0 (S kt) (pos RoleT0)) =
            Some (tmd_rest stages n dec val vz RoleT0 (S kt) 0)). rewrite P0. reflexivity.
  - assert (Hlen := length_cp_seg_S stages n dec RoleT0 kt).
    destruct (tm_run_role V stages n dec val vz 1 RoleT0 (S kt) pos d p Hs Hat ltac:(cbv; lia)
                ltac:(rewrite P0; lia)) as [pos' [d' [p' [Hrr [Hat' [Q0 _]]]]]].
    exists (k + 1), d', p'. split; [eapply tm_reach_trans; eassumption|].
    destruct Hat' as [_ [_ [_ [-> _]]]].
    change (Some (tmd_rest stages n dec val vz RoleT0 (S kt) (pos' RoleT0)) =
            Some (tmd_rest stages n dec val vz RoleT0 (S kt) 1)). rewrite Q0, P0. reflexivity.
Qed.

(** Every interleaving of the ring program [cp_async_conc_pcs] is the
    erasure of a data run of [tm_data_pcs] (so the observation theorem above
    covers all of them). *)
Theorem tm_every_interleaving_has_data_run : forall V stages n dec (val : nat -> V) vz k st pcs,
  conc_reach_n k (cp_async_init_state stages) (cp_async_conc_pcs stages n dec) st pcs ->
  exists d p, data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p /\
    ds_epoch d = st /\ erase_pcs p = pcs.
Proof.
  intros V stages n dec val vz k st pcs Hr.
  destruct (data_reach_complete V k _ _ st pcs Hr (tm_init_dstate stages) (tm_data_pcs stages n dec val vz)
              eq_refl (tm_erase_data_pcs stages n dec val vz) (tm_data_pcs_wf stages n dec val vz))
    as [d [p [Hd [He [Hp _]]]]].
  exists d, p. auto.
Qed.

(** ** 7. Hazard Freedom (every interleaving, every [%wfull] sequence) *)

Theorem tm_cp_async_ring_hazard_free : forall stages,
  stages >= 3 ->
  (forall n dec o,
     exec_concurrent (cp_async_init_state stages) (cp_async_conc_pcs stages n dec) o -> o <> ExecErr) /\
  (forall o,
     exec_stmt (cp_async_ring_cfg stages) [RoleT0; RoleT1] false 0
       (cp_async_ring_program stages) (cp_async_init_state stages) o -> o <> ExecErr) /\
  (forall V n dec (val : nat -> V) vz k d p,
     data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n dec val vz) d p ->
     ~ conc_step (ds_epoch d) (erase_pcs p) ConcErr).
Proof.
  intros stages Hs. split; [|split].
  - intros n dec o. apply cp_async_ring_concurrent_no_err. exact Hs.
  - intros o. apply cp_async_ring_program_lockstep_no_err. exact Hs.
  - intros V n dec val vz k d p Hr.
    refine (proj2 (data_reach_epoch_inv V (cp_conc_inv stages n dec) _ _ _ _ k d p Hr)).
    + change (ds_epoch (@tm_init_dstate V stages)) with (cp_async_init_state stages).
      rewrite tm_erase_data_pcs. apply cp_conc_init. exact Hs.
    + intros st pcs Hi. split.
      * intros st' pcs' Hst. exact (proj1 (cp_conc_step stages n dec st pcs st' pcs' Hs Hi Hst)).
      * exact (cp_conc_no_err_step stages n dec st pcs Hs Hi).
Qed.

(** ** 8. Exact Window Observation for the Ring's [%wfull] Decisions *)

(** The decision of iteration [k]: chunk [k + STAGES - 1] exists. *)
Definition tm_dec (stages n : nat) : nat -> bool := fun k => k + (stages - 1) <? n.

Lemma tm_issued_lt : forall stages n kt, kt < n -> tm_issued stages (tm_dec stages n) kt.
Proof.
  intros stages n kt H. unfold tm_issued, tm_dec.
  destruct (Nat.lt_ge_cases kt (stages - 1)); [left; lia | right; apply Nat.ltb_lt; lia].
Qed.

Lemma tm_own_slots : forall stages kt,
  cp_own stages 0 kt = kt mod stages /\ cp_own stages 1 kt = stages + kt mod stages.
Proof. intros. unfold cp_own. split; lia. Qed.

Theorem tm_cp_async_window_value_exact : forall V stages n (val : nat -> V) vz kt,
  stages >= 3 -> kt < n ->
  (forall k d p r r', r < 2 -> r' < 2 ->
     data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n (tm_dec stages n) val vz) d p ->
     lookup_dpc r p = Some (tmd_rest stages n (tm_dec stages n) val vz r (S kt) r') ->
     ds_mem d (cp_own stages r' kt) = Some (val kt)) /\
  (forall r', r' < 2 ->
     exists k d p,
       data_conc_reach_n k (tm_init_dstate stages) (tm_data_pcs stages n (tm_dec stages n) val vz) d p /\
       lookup_dpc RoleT0 p = Some (tmd_rest stages n (tm_dec stages n) val vz RoleT0 (S kt) r')).
Proof.
  intros V stages n val vz kt Hs Hkt. split.
  - intros k d p r r' Hr Hr' Hreach Hl.
    exact (tm_reads_observe V stages n (tm_dec stages n) val vz k d p r r' kt Hs Hr Hr' ltac:(lia)
             (tm_issued_lt stages n kt Hkt) Hreach Hl).
  - intros r' Hr'. exact (tm_reach_read V stages n (tm_dec stages n) val vz kt r' Hs ltac:(lia) Hr').
Qed.

(** ** 9. Refinement: [EpochMachine ⊑ spec/machine/Tf32MmaGemm.v] *)

Definition tm_zero_image : tm_window_image :=
  mk_tm_window_image (fun _ _ => 0%Z) (fun _ _ => 0%Z).

Definition tm_obs_pcs (stages n : nat) (val : nat -> tm_window_image) : data_pcs tm_window_image :=
  tm_data_pcs stages n (tm_dec stages n) val tm_zero_image.

(** [img] is the content of slot [cp_own r' kt] (A: [r' = 0], slot
    [kt mod STAGES]; B: [r' = 1], slot [STAGES + kt mod STAGES]) in a data
    state reached by a concurrent run in which [RoleT0] is about to execute
    its [ldmatrix] read of that slot for chunk [kt]. *)
Definition tm_observed_slot (stages n : nat) (val : nat -> tm_window_image) (kt r' : nat)
    (img : tm_window_image) : Prop :=
  exists k d p,
    data_conc_reach_n k (tm_init_dstate stages) (tm_obs_pcs stages n val) d p /\
    lookup_dpc RoleT0 p = Some (tmd_rest stages n (tm_dec stages n) val tm_zero_image RoleT0 (S kt) r') /\
    ds_mem d (cp_own stages r' kt) = Some img.

Definition tm_observed_a_slot (stages n : nat) (val : nat -> tm_window_image) (kt : nat)
    (img : tm_window_image) : Prop := tm_observed_slot stages n val kt 0 img.

Definition tm_observed_b_slot (stages n : nat) (val : nat -> tm_window_image) (kt : nat)
    (img : tm_window_image) : Prop := tm_observed_slot stages n val kt 1 img.

Lemma tm_observed_slot_iff : forall stages n val kt r' img,
  stages >= 3 -> kt < n -> r' < 2 -> (tm_observed_slot stages n val kt r' img <-> img = val kt).
Proof.
  intros stages n val kt r' img Hs Hkt Hr'.
  destruct (tm_cp_async_window_value_exact tm_window_image stages n val tm_zero_image kt Hs Hkt)
    as [Hall Hex].
  split.
  - intros [k [d [p [Hr [Hl Hm]]]]]. rewrite (Hall k d p RoleT0 r' ltac:(cbv; lia) Hr' Hr Hl) in Hm.
    injection Hm as <-. reflexivity.
  - intros ->. destruct (Hex r' Hr') as [k [d [p [Hr Hl]]]].
    exists k, d, p. split; [exact Hr|]. split; [exact Hl|].
    exact (Hall k d p RoleT0 r' ltac:(cbv; lia) Hr' Hr Hl).
Qed.

Lemma tm_observed_slots_exact : forall stages n val kt,
  stages >= 3 -> kt < n ->
  (forall img, tm_observed_a_slot stages n val kt img <-> img = val kt) /\
  (forall img, tm_observed_b_slot stages n val kt img <-> img = val kt).
Proof.
  intros stages n val kt Hs Hkt. split; intros img;
    [apply (tm_observed_slot_iff stages n val kt 0) | apply (tm_observed_slot_iff stages n val kt 1)];
    (exact Hs || exact Hkt || lia).
Qed.

Inductive tm_epoch_native_chain (native : mma_tf32_dot -> Z -> Prop)
    (stages n : nat) (val : nat -> tm_window_image) (m0 n0 row col : nat)
    : list nat -> Z -> Z -> Prop :=
| TmEpochChainDone : forall seed,
    tm_epoch_native_chain native stages n val m0 n0 row col [] seed seed
| TmEpochChainStep : forall kt rest seed middle final img_a img_b,
    tm_observed_a_slot stages n val kt img_a ->
    tm_observed_b_slot stages n val kt img_b ->
    native (tm_img_step_input img_a img_b m0 n0 seed row col) middle ->
    tm_epoch_native_chain native stages n val m0 n0 row col rest middle final ->
    tm_epoch_native_chain native stages n val m0 n0 row col (kt :: rest) seed final.
Definition tm_epoch_tile_values (native : mma_tf32_dot -> Z -> Prop)
    (stages : nat) (s : gt_shape) (t : gt_tile) (A B : nat -> Z)
    (rows kact tile : nat) (value : nat -> nat -> Z) : Prop :=
  let n := tm_steps kact in
  let val := tm_tile_window s t A B kact tile in
  forall rho gam, rho < gt_bm t -> gam < gt_bn t -> sg_owned s t rows tile rho gam = true ->
    if tm_keepb s t tile rho gam then
      if tm_guardb s t A B kact tile then
        tm_epoch_native_chain native stages n val
          (16 * (rho / 16)) (8 * (gam / 8)) (rho mod 16) (gam mod 8)
          (seq 0 n) 0%Z (value rho gam)
      else value rho gam = gt_chain s A B kact (gt_row_base s t tile + rho) (gt_col_base s t tile + gam)
    else value rho gam = 0%Z.

Lemma tm_epoch_chain_iff_native :
  forall native stages s t A B kact tile m0 n0 row col ks seed final,
    stages >= 3 ->
    (forall kt, In kt ks -> kt < tm_steps kact) ->
    tm_epoch_native_chain native stages (tm_steps kact) (tm_tile_window s t A B kact tile)
      m0 n0 row col ks seed final <->
    tm_native_chain native s t A B kact tile m0 n0 row col ks seed final.
Proof.
  intros native stages s t A B kact tile m0 n0 row col ks seed final Hge Hks.
  revert seed. induction ks as [|kt rest IH]; intros seed; split; intros H.
  - inversion H; subst; constructor.
  - inversion H; subst; constructor.
  - inversion H as [|? ? ? middle ? img_a img_b Ha_obs Hb_obs Hnat Hrest]; subst.
    destruct (tm_observed_slots_exact stages (tm_steps kact) (tm_tile_window s t A B kact tile) kt
                Hge (Hks kt (or_introl eq_refl))) as [Ha Hb].
    apply Ha in Ha_obs. apply Hb in Hb_obs. subst img_a img_b.
    rewrite tm_img_step_input_exact in Hnat.
    econstructor; [exact Hnat | apply IH; [intros x Hx; apply Hks; right; exact Hx | exact Hrest]].
  - inversion H as [|? ? ? middle ? Hnat Hrest]; subst.
    destruct (tm_observed_slots_exact stages (tm_steps kact) (tm_tile_window s t A B kact tile) kt
                Hge (Hks kt (or_introl eq_refl))) as [Ha Hb].
    econstructor; [apply (proj2 (Ha _)); reflexivity | apply (proj2 (Hb _)); reflexivity
                  | rewrite tm_img_step_input_exact; exact Hnat |].
    apply IH; [intros x Hx; apply Hks; right; exact Hx | exact Hrest].
Qed.

Theorem tm_epoch_refines_tile_machine :
  forall native stages s t A B rows kact tile value,
    stages >= 3 ->
    tm_epoch_tile_values native stages s t A B rows kact tile value <->
    tm_tile_values native s t A B rows kact tile value.
Proof.
  intros native stages s t A B rows kact tile value Hge.
  unfold tm_epoch_tile_values, tm_tile_values.
  split; intros H rho gam Hrho Hgam Hown;
    specialize (H rho gam Hrho Hgam Hown);
    destruct (tm_keepb s t tile rho gam); try exact H;
    destruct (tm_guardb s t A B kact tile); try exact H;
    (eapply tm_epoch_chain_iff_native; [exact Hge | intros kt Hin; apply in_seq in Hin; lia | exact H]).
Qed.

Corollary tm_epoch_step_refines_tm_step :
  forall native stages s t A B rows kact grid bid state value,
    stages >= 3 ->
    bid < grid ->
    let slot := tc_block_tile grid bid (sg_progress state bid) in
    let tile := tm_order_tile s t rows slot in
    slot < sg_tiles s t rows ->
    tm_epoch_tile_values native stages s t A B rows kact tile value ->
    tm_step native s t A B rows kact grid bid state
      {| sg_progress := sg_set_progress (sg_progress state) bid (S (sg_progress state bid));
         sg_log := rev (sg_tile_outputs s t rows tile value) ++ sg_log state |}.
Proof.
  intros native stages s t A B rows kact grid bid state value Hge Hbid slot tile Hslot Hval.
  apply TmStep; [exact Hbid | exact Hslot |].
  apply (tm_epoch_refines_tile_machine native stages s t A B rows kact tile value Hge).
  exact Hval.
Qed.
