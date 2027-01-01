(** * Big-Step Operational Semantics for Atomic NKI and Mosaic Backend ASTs (Layer 2 — Kcert.Emit)

    Provides executable-style big-step operational semantics for both
    [NkiAtomicPrinter.nki_stmt] (AWS Trainium) and
    [MosaicAtomicPrinter.mosaic_stmt] (Google TPU), directly sharing
    [AtomicTileSemantics.tile_hw_ops] and [AtomicTileSemantics.tile_exec_state]:
    1. State equivalence relations ([tile_state_equiv],
       [tile_state_agree_except_list]) without functional extensionality.
    2. NKI big-step operational semantics ([eval_nix], [eval_nki_cond],
       [eval_nki_slice], [eval_nki_scalar], [eval_nki_stmt], [eval_nki_stmts],
       [eval_nki_for_iter]) parameterized by tensor descriptor metadata
       ([nki_buf_meta_env], extracted canonically by [nki_meta_of_stmts]).
    3. Mosaic big-step operational semantics ([eval_mosaic_idx],
       [eval_mosaic_float], [eval_mosaic_stmt], [eval_mosaic_stmts],
       [eval_mosaic_for_iter]) parameterized by VMEM address-space membership
       ([mosaic_vmem_vars]) and VMEM buffer shapes ([mosaic_vmem_shapes] /
       [mosaic_bcast_read]).
    4. Composition and rewrite soundness theorems:
       - [eval_nki_stmts_app]
       - [eval_mosaic_stmts_app]
       - [fold_nki_alloc_zero_sound]
       - [eval_tile_stmts_agree_except_list] & [eval_tile_stmts_equiv].

    Zero custom axioms. Zero [Admitted]. Zero [Reals]. Strict Layer 2 compliance. *)

From Stdlib Require Import ZArith.ZArith Strings.String Lists.List
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TrnScratchpad.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileKernelIR AtomicTileSemantics.
From Kcert.Emit Require Import
  NkiAtomicPrinter MosaicAtomicPrinter.
Import ListNotations.
Open Scope list_scope.

(** ** 1. Pointwise Execution-State Equivalence Relations (Axiom-Free) *)

Definition tile_state_equiv (s1 s2 : tile_exec_state) : Prop :=
  (forall v, tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

Definition tile_state_agree_except_list (skip : list string) (s1 s2 : tile_exec_state) : Prop :=
  (forall v, ~ In v skip -> tes_env s1 v = tes_env s2 v) /\
  (forall ax, tes_pid s1 ax = tes_pid s2 ax) /\
  (forall nm r c, tes_hbm s1 nm r c = tes_hbm s2 nm r c) /\
  (forall nm r c, tes_sbuf s1 nm r c = tes_sbuf s2 nm r c) /\
  (forall nm r c, tes_psum s1 nm r c = tes_psum s2 nm r c) /\
  (forall nm, tes_sbuf_dt s1 nm = tes_sbuf_dt s2 nm) /\
  (forall nm, tes_hbm_row_stride s1 nm = tes_hbm_row_stride s2 nm).

Lemma tile_state_equiv_refl : forall s, tile_state_equiv s s.
Proof. intro s. repeat split; reflexivity. Qed.

Lemma tile_state_equiv_sym : forall s1 s2,
  tile_state_equiv s1 s2 -> tile_state_equiv s2 s1.
Proof. intros s1 s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]. repeat split; intros; symmetry; auto. Qed.

Lemma tile_state_equiv_trans : forall s1 s2 s3,
  tile_state_equiv s1 s2 -> tile_state_equiv s2 s3 -> tile_state_equiv s1 s3.
Proof.
  intros s1 s2 s3 [A1 [A2 [A3 [A4 [A5 [A6 A7]]]]]] [B1 [B2 [B3 [B4 [B5 [B6 B7]]]]]].
  repeat split; intros;
    [rewrite A1, B1 | rewrite A2, B2 | rewrite A3, B3 | rewrite A4, B4
    | rewrite A5, B5 | rewrite A6, B6 | rewrite A7, B7]; reflexivity.
Qed.

Lemma tile_state_agree_except_list_refl : forall skip s,
  tile_state_agree_except_list skip s s.
Proof. intros skip s. repeat split; reflexivity. Qed.

Lemma tile_state_agree_except_list_sym : forall skip s1 s2,
  tile_state_agree_except_list skip s1 s2 ->
  tile_state_agree_except_list skip s2 s1.
Proof.
  intros skip s1 s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; intros; symmetry; auto.
Qed.

Lemma tile_state_agree_except_list_trans : forall skip s1 s2 s3,
  tile_state_agree_except_list skip s1 s2 ->
  tile_state_agree_except_list skip s2 s3 ->
  tile_state_agree_except_list skip s1 s3.
Proof.
  intros skip s1 s2 s3 [A1 [A2 [A3 [A4 [A5 [A6 A7]]]]]] [B1 [B2 [B3 [B4 [B5 [B6 B7]]]]]].
  repeat split; intros;
    [rewrite A1, B1 by assumption | rewrite A2, B2 | rewrite A3, B3 | rewrite A4, B4
    | rewrite A5, B5 | rewrite A6, B6 | rewrite A7, B7];
    reflexivity.
Qed.

Lemma tile_state_agree_except_list_mono : forall skip1 skip2 s1 s2,
  (forall v, In v skip1 -> In v skip2) ->
  tile_state_agree_except_list skip1 s1 s2 ->
  tile_state_agree_except_list skip2 s1 s2.
Proof.
  intros skip1 skip2 s1 s2 Hsub [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; auto.
Qed.

Lemma tile_state_equiv_to_agree_except_list : forall skip s1 s2,
  tile_state_equiv s1 s2 ->
  tile_state_agree_except_list skip s1 s2.
Proof.
  intros skip s1 s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]. repeat split; auto.
Qed.

Lemma tile_state_agree_except_nil_equiv : forall s1 s2,
  tile_state_agree_except_list [] s1 s2 <-> tile_state_equiv s1 s2.
Proof.
  intros s1 s2. split; intros [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]; repeat split; auto.
Qed.

(** ** 2. Transport of [AtomicTileSemantics] Evaluation Across [tile_state_agree_except_list] *)

Local Lemma eval_tix_pid_eq : forall env pid1 pid2 e,
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tix env pid1 e = eval_tix env pid2 e.
Proof.
  intros env pid1 pid2 e Hpid.
  induction e; cbn; try reflexivity; try (rewrite IHe1, IHe2; reflexivity).
  rewrite Hpid. reflexivity.
Qed.

Lemma eval_tix_agree_except_list : forall skip env1 env2 pid1 pid2 e,
  (forall v, In v skip -> tix_has_var v e = false) ->
  (forall v, ~ In v skip -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tix env1 pid1 e = eval_tix env2 pid2 e.
Proof.
  intros skip env1 env2 pid1 pid2 e Hno Henv Hpid.
  rewrite (eval_tix_pid_eq env1 pid1 pid2 e Hpid).
  apply eval_tix_env_agree. intros v Hv.
  apply Henv. intro Hin. specialize (Hno v Hin). congruence.
Qed.

Local Lemma eval_tcond_agree_except_list : forall skip env1 env2 pid1 pid2 c,
  (forall v, In v skip -> tile_cond_mentions_var v c = false) ->
  (forall v, ~ In v skip -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_tcond env1 pid1 c = eval_tcond env2 pid2 c.
Proof.
  intros skip env1 env2 pid1 pid2 c.
  induction c; cbn; intros Hno Henv Hpid.
  - assert (H1 : forall v, In v skip -> tix_has_var v lhs = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    assert (H2 : forall v, In v skip -> tix_has_var v rhs = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    rewrite (eval_tix_agree_except_list skip env1 env2 pid1 pid2 lhs H1 Henv Hpid),
            (eval_tix_agree_except_list skip env1 env2 pid1 pid2 rhs H2 Henv Hpid).
    reflexivity.
  - assert (H1 : forall v, In v skip -> tile_cond_mentions_var v c1 = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    assert (H2 : forall v, In v skip -> tile_cond_mentions_var v c2 = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    rewrite (IHc1 H1 Henv Hpid), (IHc2 H2 Henv Hpid). reflexivity.
  - assert (H1 : forall v, In v skip -> tile_cond_mentions_var v c1 = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    assert (H2 : forall v, In v skip -> tile_cond_mentions_var v c2 = false)
      by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
    rewrite (IHc1 H1 Henv Hpid), (IHc2 H2 Henv Hpid). reflexivity.
Qed.

Local Lemma eval_slices_all_agree_except_list : forall skip env1 env2 pid1 pid2 ss,
  (forall v, In v skip -> existsb (tile_slice_mentions_var v) ss = false) ->
  (forall v, ~ In v skip -> env1 v = env2 v) ->
  (forall ax, pid1 ax = pid2 ax) ->
  eval_slices_all env1 pid1 ss = eval_slices_all env2 pid2 ss.
Proof.
  intros skip env1 env2 pid1 pid2 ss.
  induction ss as [|s rest IH]; cbn; intros Hno Henv Hpid; [reflexivity|].
  assert (Hs : forall v, In v skip -> tile_slice_mentions_var v s = false)
    by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
  assert (Hr : forall v, In v skip -> existsb (tile_slice_mentions_var v) rest = false)
    by (intros v Hv; specialize (Hno v Hv); apply Bool.orb_false_iff in Hno; tauto).
  rewrite (IH Hr Henv Hpid).
  destruct s as [e | lo hi]; cbn in *.
  - rewrite (eval_tix_agree_except_list skip env1 env2 pid1 pid2 e Hs Henv Hpid). reflexivity.
  - assert (Hlo : forall v, In v skip -> tix_has_var v lo = false)
      by (intros v Hv; specialize (Hs v Hv); apply Bool.orb_false_iff in Hs; tauto).
    assert (Hhi : forall v, In v skip -> tix_has_var v hi = false)
      by (intros v Hv; specialize (Hs v Hv); apply Bool.orb_false_iff in Hs; tauto).
    rewrite (eval_tix_agree_except_list skip env1 env2 pid1 pid2 lo Hlo Henv Hpid),
            (eval_tix_agree_except_list skip env1 env2 pid1 pid2 hi Hhi Henv Hpid).
    reflexivity.
Qed.

Lemma eval_ref_read_agree_except_list : forall skip s1 s2 r g1,
  (forall v, In v skip -> tile_ref_mentions_var v r = false) ->
  tile_state_agree_except_list skip s1 s2 ->
  eval_ref_read s1 r = Some g1 ->
  exists g2, eval_ref_read s2 r = Some g2 /\ forall i j, g1 i j = g2 i j.
Proof.
  intros skip s1 s2 r g1 Hno [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]] Hr1.
  unfold eval_ref_read in *.
  rewrite <- (eval_slices_all_agree_except_list skip (tes_env s1) (tes_env s2)
                (tes_pid s1) (tes_pid s2) (tr_slices r) Hno Henv Hpid).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstride : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]).
  rewrite Hstride in Hr1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  injection Hr1 as <-.
  eexists. split; [reflexivity|].
  intros i j. cbv beta zeta.
  match goal with
  | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; [|reflexivity]
  end.
  destruct (tr_id r); cbn; auto.
Qed.

Lemma eval_ref_write_agree_except_list : forall skip s1 s2 r dims g1 g2 s1',
  (forall v, In v skip -> tile_ref_mentions_var v r = false) ->
  tile_state_agree_except_list skip s1 s2 ->
  (forall i j, g1 i j = g2 i j) ->
  eval_ref_write s1 r dims g1 = Some s1' ->
  exists s2', eval_ref_write s2 r dims g2 = Some s2' /\
              tile_state_agree_except_list skip s1' s2'.
Proof.
  intros skip s1 s2 r dims g1 g2 s1' Hno [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]] Hg Hw1.
  unfold eval_ref_write in *.
  rewrite <- (eval_slices_all_agree_except_list skip (tes_env s1) (tes_env s2)
                (tes_pid s1) (tes_pid s2) (tr_slices r) Hno Henv Hpid).
  destruct (eval_slices_all (tes_env s1) (tes_pid s1) (tr_slices r)) as [axs|]; [|discriminate].
  assert (Hstride : ref_row_stride s1 (tr_id r) = ref_row_stride s2 (tr_id r))
    by (destruct (tr_id r); cbn; [apply Hstr | reflexivity | reflexivity | reflexivity]).
  rewrite Hstride in Hw1.
  destruct (slices_2d_window_strided (ref_row_stride s2 (tr_id r)) 0%nat axs) as [[[r0 c0] rl_opt] cl_opt].
  destruct (tr_id r) as [bid nm | tid nm | bank nm | pid nm]; [| | |discriminate];
    injection Hw1 as <-; eexists;
    (split; [reflexivity|];
     repeat split; cbn; auto; intros nm' i j; unfold grid_map_set;
     destruct (String.eqb nm' nm); auto; cbv beta zeta;
     match goal with
     | |- (if ?b then _ else _) = (if ?b then _ else _) => destruct b; auto
     end).
Qed.

Lemma eval_tile_scalar_agree_except_list : forall hw skip s1 s2 sc,
  (forall v, In v skip -> tile_scalar_mentions_var v sc = false) ->
  tile_state_agree_except_list skip s1 s2 ->
  eval_tile_scalar hw s1 sc = eval_tile_scalar hw s2 sc.
Proof.
  intros hw skip s1 s2 sc Hno Hag.
  destruct sc; cbn in *; try reflexivity.
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1.
  - destruct (eval_ref_read_agree_except_list skip s1 s2 ref g1 Hno Hag Hr1) as [g2 [Hr2 Hg]].
    rewrite Hr2, Hg. reflexivity.
  - destruct (eval_ref_read s2 ref) as [g2|] eqn:Hr2; [|reflexivity].
    destruct (eval_ref_read_agree_except_list skip s2 s1 ref g2 Hno
                (tile_state_agree_except_list_sym _ _ _ Hag) Hr2) as [g1 [Hr1' _]].
    congruence.
Qed.

Lemma eval_tile_scalar_row_agree_except_list : forall hw skip s1 s2 sc f1,
  (forall v, In v skip -> tile_scalar_mentions_var v sc = false) ->
  tile_state_agree_except_list skip s1 s2 ->
  eval_tile_scalar_row hw s1 sc = Some f1 ->
  exists f2, eval_tile_scalar_row hw s2 sc = Some f2 /\ forall row, f1 row = f2 row.
Proof.
  intros hw skip s1 s2 sc f1 Hno Hag H1.
  destruct sc; cbn in Hno, H1 |- *;
    try (destruct (thw_eval_int hw z) eqn:E || destruct (thw_eval_sci hw mantissa exp10) eqn:E ||
         destruct (thw_eval_ratio hw num den) eqn:E; [|discriminate];
         injection H1 as <-; eexists; split; [reflexivity | intro; reflexivity]).
  destruct (eval_ref_read s1 ref) as [g1|] eqn:Hr1; [|destruct (tr_id ref); discriminate].
  destruct (eval_ref_read_agree_except_list skip s1 s2 ref g1 Hno Hag Hr1) as [g2 [Hr2 Hg]].
  rewrite Hr2.
  destruct (tr_id ref); injection H1 as <-; eexists; (split; [reflexivity | intro; apply Hg]).
Qed.

Lemma state_env_set_agree_except_list : forall skip s1 s2 iv z,
  ~ In iv skip ->
  tile_state_agree_except_list skip s1 s2 ->
  tile_state_agree_except_list skip (state_env_set s1 iv z) (state_env_set s2 iv z).
Proof.
  intros skip s1 s2 iv z Hni [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
  repeat split; cbn; auto.
  intros v Hv. unfold env_set. destruct (String.eqb v iv); [reflexivity | apply Henv; exact Hv].
Qed.

Local Lemma tile_stmts_mentions_any_eq : forall v l,
  (fix any (xs : list tile_stmt) : bool :=
     match xs with [] => false | s :: r => tile_stmt_mentions_var v s || any r end) l =
  tile_stmts_mentions_var v l.
Proof.
  intros v l. unfold tile_stmts_mentions_var.
  induction l as [|a r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Theorem eval_tile_mut_agree_except_list : forall hw skip,
  tile_hw_extensional hw ->
  (forall s1 st s1', eval_tile_stmt hw s1 st s1' ->
     (forall v, In v skip -> tile_stmt_mentions_var v st = false) ->
     forall s2, tile_state_agree_except_list skip s1 s2 ->
     exists s2', eval_tile_stmt hw s2 st s2' /\
                 tile_state_agree_except_list skip s1' s2') /\
  (forall s1 ss s1', eval_tile_stmts hw s1 ss s1' ->
     (forall v, In v skip -> tile_stmts_mentions_var v ss = false) ->
     forall s2, tile_state_agree_except_list skip s1 s2 ->
     exists s2', eval_tile_stmts hw s2 ss s2' /\
                 tile_state_agree_except_list skip s1' s2') /\
  (forall iv l s k rem body s1 s1', eval_tile_for_iter hw iv l s k rem body s1 s1' ->
     ~ In iv skip ->
     (forall v, In v skip -> tile_stmts_mentions_var v body = false) ->
     forall s2, tile_state_agree_except_list skip s1 s2 ->
     exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                 tile_state_agree_except_list skip s1' s2').
Proof.
  intros hw skip [Hext_mm [Hext_tr [Hext_bc [Hext_cm Hext_as]]]].
  apply (eval_tile_mut_ind hw
    (fun s1 st s1' _ =>
       (forall v, In v skip -> tile_stmt_mentions_var v st = false) ->
       forall s2, tile_state_agree_except_list skip s1 s2 ->
       exists s2', eval_tile_stmt hw s2 st s2' /\
                   tile_state_agree_except_list skip s1' s2')
    (fun s1 ss s1' _ =>
       (forall v, In v skip -> tile_stmts_mentions_var v ss = false) ->
       forall s2, tile_state_agree_except_list skip s1 s2 ->
       exists s2', eval_tile_stmts hw s2 ss s2' /\
                   tile_state_agree_except_list skip s1' s2')
    (fun iv l s k rem body s1 s1' _ =>
       ~ In iv skip ->
       (forall v, In v skip -> tile_stmts_mentions_var v body = false) ->
       forall s2, tile_state_agree_except_list skip s1 s2 ->
       exists s2', eval_tile_for_iter hw iv l s k rem body s2 s2' /\
                   tile_state_agree_except_list skip s1' s2')).
  - intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt false). split; [constructor|].
    repeat split; cbn; auto. intro nm'. unfold sbuf_dt_set.
    destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - intros st tid nm p f dt _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_alloc_state s2 nm dt true). split; [constructor|].
    repeat split; cbn; auto.
    + intros nm' r c. unfold grid_map_set. destruct (String.eqb nm' nm); auto.
    + intro nm'. unfold sbuf_dt_set. destruct (String.eqb nm' nm); [reflexivity | apply H6].
  - intros st tid nm _ s2 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
    exists (sbuf_set s2 nm tile_grid_zero). split; [constructor|].
    repeat split; cbn; auto. intros nm' r c. unfold grid_map_set.
    destruct (String.eqb nm' nm); auto.
  - intros st tid _ s2 Hag. exists s2. split; [constructor | exact Hag].
  - intros st bank nm p f _ s2 Hag. exists s2. split; [constructor | exact Hag].
  - intros st iv expr z He Hno s2 Hag.
    assert (Hiv : ~ In iv skip).
    { intro Hin. specialize (Hno iv Hin). cbn in Hno. rewrite String.eqb_refl in Hno. discriminate. }
    assert (He_no : forall v, In v skip -> tix_has_var v expr = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (He2 : eval_tix (tes_env s2) (tes_pid s2) expr = Some z)
      by (rewrite <- (eval_tix_agree_except_list skip _ _ _ _ expr He_no Henv Hpid); exact He).
    exists (state_env_set s2 iv z). split; [constructor; exact He2|].
    apply state_env_set_agree_except_list; [exact Hiv | repeat split; assumption].
  - intros st iv lo hi step kind body l h s st' Hlo Hhi Hstep Hs Hiter IH Hno s2 Hag.
    assert (Hiv : ~ In iv skip).
    { intro Hin. specialize (Hno iv Hin). cbn in Hno. rewrite String.eqb_refl in Hno. discriminate. }
    assert (Hlo_no : forall v, In v skip -> tix_has_var v lo = false).
    { intros v Hv. specialize (Hno v Hv). cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno. tauto. }
    assert (Hhi_no : forall v, In v skip -> tix_has_var v hi = false).
    { intros v Hv. specialize (Hno v Hv). cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno. tauto. }
    assert (Hstep_no : forall v, In v skip -> tix_has_var v step = false).
    { intros v Hv. specialize (Hno v Hv). cbn in Hno. repeat rewrite Bool.orb_false_iff in Hno. tauto. }
    assert (Hbody_no : forall v, In v skip -> tile_stmts_mentions_var v body = false).
    { intros v Hv. specialize (Hno v Hv). cbn in Hno. rewrite tile_stmts_mentions_any_eq in Hno.
      repeat rewrite Bool.orb_false_iff in Hno. tauto. }
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hlo2 : eval_tix (tes_env s2) (tes_pid s2) lo = Some l)
      by (rewrite <- (eval_tix_agree_except_list skip _ _ _ _ lo Hlo_no Henv Hpid); exact Hlo).
    assert (Hhi2 : eval_tix (tes_env s2) (tes_pid s2) hi = Some h)
      by (rewrite <- (eval_tix_agree_except_list skip _ _ _ _ hi Hhi_no Henv Hpid); exact Hhi).
    assert (Hstep2 : eval_tix (tes_env s2) (tes_pid s2) step = Some s)
      by (rewrite <- (eval_tix_agree_except_list skip _ _ _ _ step Hstep_no Henv Hpid); exact Hstep).
    destruct (IH Hiv Hbody_no s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Hiter2 Hag']].
    exists s2'. split; [econstructor; eassumption | exact Hag'].
  - intros st cond tb eb st' Hc Htb IH Hno s2 Hag.
    assert (Hc_no : forall v, In v skip -> tile_cond_mentions_var v cond = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Htb_no : forall v, In v skip -> tile_stmts_mentions_var v tb = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite !tile_stmts_mentions_any_eq in Hno;
          repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some true)
      by (rewrite <- (eval_tcond_agree_except_list skip _ _ _ _ cond Hc_no Henv Hpid); exact Hc).
    destruct (IH Htb_no s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Htb2 Hag']].
    exists s2'. split; [apply EvalIfTrue; assumption | exact Hag'].
  - intros st cond tb eb st' Hc Heb IH Hno s2 Hag.
    assert (Hc_no : forall v, In v skip -> tile_cond_mentions_var v cond = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Heb_no : forall v, In v skip -> tile_stmts_mentions_var v eb = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite !tile_stmts_mentions_any_eq in Hno;
          repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct Hag as [Henv [Hpid [Hhbm [Hsbuf [Hpsum [Hdt Hstr]]]]]].
    assert (Hc2 : eval_tcond (tes_env s2) (tes_pid s2) cond = Some false)
      by (rewrite <- (eval_tcond_agree_except_list skip _ _ _ _ cond Hc_no Henv Hpid); exact Hc).
    destruct (IH Heb_no s2 (conj Henv (conj Hpid (conj Hhbm (conj Hsbuf (conj Hpsum (conj Hdt Hstr)))))))
      as [s2' [Heb2 Hag']].
    exists s2'. split; [apply EvalIfFalse; assumption | exact Hag'].
  - intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, Nat.max 1%nat f)) g_src g2 st' Hdst Hag Hg Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmLoadNoPad; eassumption | exact Hag'].
  - intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpad : forall i j,
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g_src i j else 0%Z) =
      (if (i <? p)%nat && (j <? Nat.max 1%nat f)%nat then g2 i j else 0%Z))
      by (intros i j; destruct ((i <? p)%nat && (j <? Nat.max 1%nat f)%nat); auto).
    destruct (eval_ref_write_agree_except_list skip st s2 dst None _ _ st' Hdst Hag Hpad Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmLoadZeroPad; eassumption | exact Hag'].
  - intros st dst src p f g_src st' Hr Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, Nat.max 1%nat f)) g_src g2 st' Hdst Hag Hg Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalHbmStore; eassumption | exact Hag'].
  - intros st bank acc_ref lhs rhs m k n in_dt am dr is_acc g_lhs g_rhs g_acc g_out st'
           Ham Hl Hr Ha Hmm Hw Hno s2 Hag.
    assert (Hacc : forall v, In v skip -> tile_ref_mentions_var v acc_ref = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hlhs : forall v, In v skip -> tile_ref_mentions_var v lhs = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hrhs : forall v, In v skip -> tile_ref_mentions_var v rhs = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Ham2 : eval_acc_mode (tes_env s2) am = Some is_acc).
    { destruct am; cbn in *; try exact Ham.
      assert (Hni : ~ In iv skip).
      { intro Hin. specialize (Hno iv Hin). cbn in Hno.
        rewrite String.eqb_refl, Bool.orb_true_r in Hno. discriminate. }
      destruct Hag as [Henv _]. rewrite <- (Henv iv Hni). exact Ham. }
    destruct (eval_ref_read_agree_except_list skip st s2 lhs g_lhs Hlhs Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_except_list skip st s2 rhs g_rhs Hrhs Hag Hr) as [gr2 [Hr2 Hgr]].
    destruct (eval_ref_read_agree_except_list skip st s2 acc_ref g_acc Hacc Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (Hext_mm in_dt dr m k n g_lhs gl2 g_rhs gr2 g_acc ga2 is_acc g_out Hgl Hgr Hga Hmm)
      as [go2 [Hmm2 Hgo]].
    destruct (eval_ref_write_agree_except_list skip st s2 acc_ref (Some (m, n)) g_out go2 st' Hacc Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalContraction; eassumption | exact Hag'].
  - intros st dst bank acc_name m n use_se g_out st' Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite Bool.orb_false_r in Hno; exact Hno).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst))
                            (tes_psum s2 acc_name r c)) g_out).
    { intros r c Hr Hc. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- (Hps acc_name r c), <- (Hdt (tile_ref_name dst)). exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (m, n)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAccumDrainNoScale; eassumption | exact Hag'].
  - intros st dst bank acc_name m n sc use_se s_val g_out st' Hsc Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsc_no : forall v, In v skip -> tile_scalar_mentions_var v sc = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsc2 : eval_tile_scalar hw s2 sc = Some s_val)
      by (rewrite <- (eval_tile_scalar_agree_except_list hw skip st s2 sc Hsc_no Hag); exact Hsc).
    assert (Hpw2 : grid_pointwise_ok (Some (m, n))
              (fun r c =>
                 match thw_bin_op hw TileBinMul (tes_psum s2 acc_name r c) s_val with
                 | Some prod => drain_cast_val hw (tes_sbuf_dt s2 (tile_ref_name dst)) prod
                 | None => None
                 end) g_out).
    { intros r c Hr Hc. destruct Hag as [_ [_ [_ [_ [Hps [Hdt _]]]]]].
      rewrite <- (Hps acc_name r c), <- (Hdt (tile_ref_name dst)). exact (Hpw r c Hr Hc). }
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (m, n)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAccumDrainScaled; eassumption | exact Hag'].
  - intros st tb tn dst src rows cols dt be g_src g_out st' Hr Htr Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (Hext_tr be dt rows cols g_src g2 g_out Hg Htr) as [go2 [Htr2 Hgo]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (cols, rows)) g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalTranspose; eassumption | exact Hag'].
  - intros st dst src rop p f g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok (Some (p, 1%nat))
              (fun r _ => eval_reduce_list (thw_red_step hw rop) (map (fun j => g2 r j) (seq 0 f))) g_out).
    { intros r c Hpr Hfc.
      replace (map (fun j => g2 r j) (seq 0 f)) with (map (fun j => g_src r j) (seq 0 f))
        by (apply map_ext; intro j; apply Hg).
      exact (Hpw r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, 1%nat)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalRowReduceAxis1; eassumption | exact Hag'].
  - intros st dst src rop p f g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok (Some (1%nat, f))
              (fun _ c => eval_reduce_list (thw_red_step hw rop) (map (fun i => g2 i c) (seq 0 p))) g_out).
    { intros r c Hpr Hfc.
      replace (map (fun i => g2 i c) (seq 0 p)) with (map (fun i => g_src i c) (seq 0 p))
        by (apply map_ext; intro i; apply Hg).
      exact (Hpw r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (1%nat, f)) g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalRowReduceAxis0; eassumption | exact Hag'].
  - intros st dst src p f dt g_src st' Hr Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, f)) _ _ st' Hdst Hag
                (fun i j => Hext_bc p f g_src g2 i j Hg) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalBroadcastRow; eassumption | exact Hag'].
  - intros st dst lhs rhs bop dims g_l g_r g_out st' Hl Hr Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hlhs : forall v, In v skip -> tile_ref_mentions_var v lhs = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hrhs : forall v, In v skip -> tile_ref_mentions_var v rhs = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 lhs g_l Hlhs Hag Hl) as [gl2 [Hl2 Hgl]].
    destruct (eval_ref_read_agree_except_list skip st s2 rhs g_r Hrhs Hag Hr) as [gr2 [Hr2 Hgr]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw bop (gl2 r c) (gr2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hgl, <- Hgr; apply Hpw. }
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemBinary; eassumption | exact Hag'].
  - intros st dst src op0 c0 use_se dims g_src s0 g_out st' Hr Hs0 Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite Bool.orb_false_r in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite Bool.orb_false_r in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hc0 : forall v, In v skip -> tile_scalar_mentions_var v c0 = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; rewrite Bool.orb_false_r in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_tile_scalar_row_agree_except_list hw skip st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_bin_op hw op0 (g2 r c) (s0' r)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg, <- Hfs0; apply Hpw. }
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemScalar1; eassumption | exact Hag'].
  - intros st dst src op0 c0 op1 c1 use_se dims g_src s0 s1 g_out st' Hr Hs0 Hs1 Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hc0 : forall v, In v skip -> tile_scalar_mentions_var v c0 = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hc1 : forall v, In v skip -> tile_scalar_mentions_var v c1 = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    destruct (eval_tile_scalar_row_agree_except_list hw skip st s2 c0 s0 Hc0 Hag Hs0) as [s0' [Hs0' Hfs0]].
    destruct (eval_tile_scalar_row_agree_except_list hw skip st s2 c1 s1 Hc1 Hag Hs1) as [s1' [Hs1' Hfs1]].
    assert (Hpw2 : grid_pointwise_ok dims
              (fun r c => match thw_bin_op hw op0 (g2 r c) (s0' r) with
                          | Some mid => thw_bin_op hw op1 mid (s1' r) | None => None end) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg, <- Hfs0, <- Hfs1; apply Hpw. }
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemScalar2; eassumption | exact Hag'].
  - intros st dst c0 dims v st' Hc Hw Hno s2 Hag.
    assert (Hdst : forall v0, In v0 skip -> tile_ref_mentions_var v0 dst = false)
      by (intros v0 Hv; specialize (Hno v0 Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hc0 : forall v0, In v0 skip -> tile_scalar_mentions_var v0 c0 = false)
      by (intros v0 Hv; specialize (Hno v0 Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hc2 : eval_tile_scalar hw s2 c0 = Some v)
      by (rewrite <- (eval_tile_scalar_agree_except_list hw skip st s2 c0 Hc0 Hag); exact Hc).
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims _ _ st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalFillScalar; eassumption | exact Hag'].
  - intros st dst src lop sc_opt dom_opt ve dims g_src sc_fn g_out st' Hr Hsc Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsc_no : forall v, In v skip -> tile_scalar_opt_mentions_var v sc_opt = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hsc2 : exists sc_fn2, eval_tile_scalar_row_opt hw s2 sc_opt = Some sc_fn2 /\
                                  forall r, sc_fn r = sc_fn2 r).
    { destruct sc_opt as [sc|]; cbn in *.
      - destruct (eval_tile_scalar_row hw st sc) as [f1|] eqn:Ef1; [|discriminate].
        injection Hsc as <-.
        destruct (eval_tile_scalar_row_agree_except_list hw skip st s2 sc f1 Hsc_no Hag Ef1)
          as [f2 [Ef2 Hfeq]].
        rewrite Ef2. eexists; split; [reflexivity | intro r; rewrite Hfeq; reflexivity].
      - injection Hsc as <-. eexists; split; [reflexivity | intro; reflexivity]. }
    destruct Hsc2 as [sc_fn2 [Hsc2 Hfeq]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_lut_op hw lop (sc_fn2 r) (g2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg, <- Hfeq; apply Hpw. }
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemLut; eassumption | exact Hag'].
  - intros st dst src uop use_se dims g_src g_out st' Hr Hpw Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hpw2 : grid_pointwise_ok dims (fun r c => thw_uop hw uop (g2 r c)) g_out).
    { destruct dims as [[p f]|]; cbn in Hpw |- *; intros r c; rewrite <- Hg; apply Hpw. }
    destruct (eval_ref_write_agree_except_list skip st s2 dst dims g_out g_out st' Hdst Hag (fun _ _ => eq_refl) Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalElemUnaryExact; eassumption | exact Hag'].
  - intros st dst src act bias_opt rop red_dst p f g_src g_bias_opt g_act g_red st1 st'
           Hr Hbias Hpw1 Hw1 Hpw2 Hw2 Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hred : forall v, In v skip -> tile_ref_mentions_var v red_dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hb2 : exists gb2_opt,
      (match bias_opt, gb2_opt with
       | None, None => True
       | Some b, Some gb => eval_ref_read s2 b = Some gb
       | _, _ => False
       end) /\
      forall r c, option_map (fun b => b r c) g_bias_opt = option_map (fun b => b r c) gb2_opt).
    { destruct bias_opt as [b|], g_bias_opt as [gb|]; try contradiction.
      - assert (Hb_no : forall v, In v skip -> tile_ref_mentions_var v b = false)
          by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
        destruct (eval_ref_read_agree_except_list skip st s2 b gb Hb_no Hag Hbias) as [gb2 [Hrb Hgb]].
        exists (Some gb2). split; [exact Hrb | intros r c; cbn; f_equal; apply Hgb].
      - exists None. split; [exact I | intros; reflexivity]. }
    destruct Hb2 as [gb2_opt [Hbias2 Hgb_eq]].
    assert (Hpw1' : grid_pointwise_ok (Some (p, f))
      (fun r c => thw_act_op hw act None (option_map (fun b => b r c) gb2_opt) (g2 r c)) g_act).
    { intros r c Hpr Hfc. rewrite <- Hgb_eq, <- Hg. exact (Hpw1 r c Hpr Hfc). }
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, f)) g_act g_act st1 Hdst Hag (fun _ _ => eq_refl) Hw1)
      as [s2_1 [Hw1' Hag1]].
    destruct (eval_ref_write_agree_except_list skip st1 s2_1 red_dst (Some (p, 1%nat)) g_red g_red st' Hred Hag1 (fun _ _ => eq_refl) Hw2)
      as [s2' [Hw2' Hag2]].
    exists s2'. split; [eapply EvalActReduce; eassumption | exact Hag2].
  - intros st dst src w off_e fv_sc g_src off fv g_out st' Hr Hoff Hfv Hcm Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hsrc : forall v, In v skip -> tile_ref_mentions_var v src = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hoff_no : forall v, In v skip -> tix_has_var v off_e = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hfv_no : forall v, In v skip -> tile_scalar_mentions_var v fv_sc = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 src g_src Hsrc Hag Hr) as [g2 [Hr2 Hg]].
    assert (Hoff2 : eval_tix (tes_env s2) (tes_pid s2) off_e = Some off)
      by (destruct Hag as [He [Hp _]]; rewrite <- (eval_tix_agree_except_list skip _ _ _ _ off_e Hoff_no He Hp); exact Hoff).
    assert (Hfv2 : eval_tile_scalar hw s2 fv_sc = Some fv)
      by (rewrite <- (eval_tile_scalar_agree_except_list hw skip st s2 fv_sc Hfv_no Hag); exact Hfv).
    destruct (Hext_cm w off fv g_src g2 g_out Hg Hcm) as [go2 [Hcm2 Hgo]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst None g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalCausalMask; eassumption | exact Hag'].
  - intros st dst a_ref b_ref init_ref op0 op1 p f g_a g_b g_i g_out st' Ha Hb Hi Has Hw Hno s2 Hag.
    assert (Hdst : forall v, In v skip -> tile_ref_mentions_var v dst = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Ha_no : forall v, In v skip -> tile_ref_mentions_var v a_ref = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hb_no : forall v, In v skip -> tile_ref_mentions_var v b_ref = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    assert (Hi_no : forall v, In v skip -> tile_ref_mentions_var v init_ref = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; repeat rewrite Bool.orb_false_iff in Hno; tauto).
    destruct (eval_ref_read_agree_except_list skip st s2 a_ref g_a Ha_no Hag Ha) as [ga2 [Ha2 Hga]].
    destruct (eval_ref_read_agree_except_list skip st s2 b_ref g_b Hb_no Hag Hb) as [gb2 [Hb2 Hgb]].
    destruct (eval_ref_read_agree_except_list skip st s2 init_ref g_i Hi_no Hag Hi) as [gi2 [Hi2 Hgi]].
    destruct (Hext_as op0 op1 p f g_a ga2 g_b gb2 g_i gi2 g_out Hga Hgb Hgi Has) as [go2 [Has2 Hgo]].
    destruct (eval_ref_write_agree_except_list skip st s2 dst (Some (p, f)) g_out go2 st' Hdst Hag Hgo Hw)
      as [s2' [Hw2 Hag']].
    exists s2'. split; [eapply EvalAffineScan; eassumption | exact Hag'].
  - intros st tid_opt _ s2 Hag. exists s2. split; [constructor | exact Hag].
  - intros st _ s2 Hag. exists s2. split; [constructor | exact Hag].
  - intros st s rest st1 st2 Hs IHs Hrest IHr Hno s2 Hag.
    assert (Hs_no : forall v, In v skip -> tile_stmt_mentions_var v s = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    assert (Hr_no : forall v, In v skip -> tile_stmts_mentions_var v rest = false)
      by (intros v Hv; specialize (Hno v Hv); cbn in Hno; apply Bool.orb_false_iff in Hno; tauto).
    destruct (IHs Hs_no s2 Hag) as [s2_1 [Hs2 Hag1]].
    destruct (IHr Hr_no s2_1 Hag1) as [s2_2 [Hr2 Hag2]].
    exists s2_2. split; [econstructor; eassumption | exact Hag2].
  - intros iv l s k body st _ _ s2 Hag. exists s2. split; [constructor | exact Hag].
  - intros iv l s k rem body st st1 st2 Hbody IHb Hrest IHr Hiv Hno s2 Hag.
    destruct (IHb Hno (state_env_set s2 iv (l + Z.of_nat k * s)%Z)
                (state_env_set_agree_except_list skip st s2 iv _ Hiv Hag))
      as [s2_1 [Hb2 Hag1]].
    destruct (IHr Hiv Hno s2_1 Hag1) as [s2_2 [Hr2 Hag2]].
    exists s2_2. split; [econstructor; eassumption | exact Hag2].
Qed.

Theorem eval_tile_stmts_equiv : forall hw s1 ss s1' s2,
  tile_hw_extensional hw ->
  eval_tile_stmts hw s1 ss s1' ->
  tile_state_equiv s1 s2 ->
  exists s2', eval_tile_stmts hw s2 ss s2' /\ tile_state_equiv s1' s2'.
Proof.
  intros hw s1 ss s1' s2 Hext Hev Heq.
  destruct (proj1 (proj2 (eval_tile_mut_agree_except_list hw [] Hext))
              s1 ss s1' Hev (fun v Hin => match Hin with end)
              s2 (tile_state_equiv_to_agree_except_list [] _ _ Heq))
    as [s2' [Hev2 Hag']].
  exists s2'. split; [exact Hev2 | apply tile_state_agree_except_nil_equiv; exact Hag'].
Qed.

(** ** 3. NKI Big-Step Operational Semantics Over [tile_exec_state] & [tile_hw_ops] *)

Definition tile_dtype_eqb (d1 d2 : tile_dtype) : bool :=
  match d1, d2 with
  | TileF32, TileF32 | TileBF16, TileBF16 | TileF8E4M3, TileF8E4M3 => true
  | _, _ => false
  end.

Definition nki_dtype_to_tile (dt : nki_dtype) : tile_dtype :=
  match dt with
  | NkiF32 => TileF32
  | NkiBF16 => TileBF16
  | NkiF8E4M3 => TileF8E4M3
  end.

Definition nki_alu_to_tile (op : nki_alu_op) : tile_bin_op :=
  match op with
  | NkiAdd => TileBinAdd
  | NkiSub => TileBinSub
  | NkiMul => TileBinMul
  | NkiMax => TileBinMax
  | NkiMin => TileBinMin
  end.

Definition nki_alu_to_red (op : nki_alu_op) : option tile_reduce_op :=
  match op with
  | NkiAdd => Some TileRedAdd
  | NkiMax => Some TileRedMax
  | _ => None
  end.

Definition nki_act_to_tile (op : nki_act_op) : tile_act_kind :=
  match op with
  | NkiActExp => TactExp
  | NkiActTanh => TactTanh
  | NkiActSilu => TactSilu
  | NkiActRsqrt => TactRsqrt
  | NkiActSqrt => TactSqrt
  | NkiActSquare => TactSquare
  | NkiActReciprocal => TactRecip
  | NkiActCopy => TactCopy
  end.

Definition nki_cmp_to_tile (op : nki_cmp_op) : tile_cmp_op :=
  match op with
  | NcmpLt => TcmpLt
  | NcmpLe => TcmpLe
  | NcmpEq => TcmpEq
  | NcmpNe => TcmpNe
  | NcmpGt => TcmpGt
  | NcmpGe => TcmpGe
  end.

(** Runtime tensor descriptor metadata (modeling [nl.ndarray.shape] and
    [nl.ndarray.dtype] for allocated SBUF and PSUM tensors in NKI). *)
Record nki_buf_meta : Type := mk_nki_buf_meta {
  nbm_rows : nat;
  nbm_cols : nat;
  nbm_dt : tile_dtype
}.

Definition nki_buf_meta_env : Type := string -> option nki_buf_meta.

Fixpoint nki_collect_meta_stmt (st : nki_stmt) {struct st}
    : list (string * nki_buf_meta) :=
  let fix go (xs : list nki_stmt) {struct xs} : list (string * nki_buf_meta) :=
    match xs with
    | [] => []
    | s :: r => nki_collect_meta_stmt s ++ go r
    end in
  match st with
  | NsSbufAlloc _ var r dt _ =>
      let rows := Z.to_nat (sbuf_p_len r) in
      let cols := Z.to_nat (Z.div (sbuf_f_byte_len r) (nki_dtype_bytes dt)) in
      [(var, mk_nki_buf_meta rows cols (nki_dtype_to_tile dt))]
  | NsSbufAllocNd _ var r fdims dt _ =>
      let rows := Z.to_nat (sbuf_p_len r) in
      let cols := nat_list_prod fdims in
      [(var, mk_nki_buf_meta rows cols (nki_dtype_to_tile dt))]
  | NsPsumAlloc _ var p_len f_elems =>
      [(var, mk_nki_buf_meta p_len f_elems TileF32)]
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition nki_collect_meta_stmts (stmts : list nki_stmt) : list (string * nki_buf_meta) :=
  flat_map nki_collect_meta_stmt stmts.

Fixpoint nki_meta_lookup (al : list (string * nki_buf_meta)) (v : string)
    : option nki_buf_meta :=
  match al with
  | [] => None
  | (k, m) :: rest => if String.eqb k v then Some m else nki_meta_lookup rest v
  end.

Definition nki_meta_of_stmts (stmts : list nki_stmt) : nki_buf_meta_env :=
  nki_meta_lookup (nki_collect_meta_stmts stmts).

Definition nki_meta_dims (meta : nki_buf_meta_env) (v : string) : option (nat * nat) :=
  option_map (fun bm => (nbm_rows bm, nbm_cols bm)) (meta v).

Fixpoint eval_nix (env : string -> option Z) (pid : nat -> Z) (e : nki_index_expr)
    : option Z :=
  match e with
  | NixConst z => Some z
  | NixVar v => env v
  | NixAdd a b =>
      match eval_nix env pid a, eval_nix env pid b with
      | Some x, Some y => Some (x + y)%Z
      | _, _ => None
      end
  | NixSub a b =>
      match eval_nix env pid a, eval_nix env pid b with
      | Some x, Some y => Some (x - y)%Z
      | _, _ => None
      end
  | NixMul a b =>
      match eval_nix env pid a, eval_nix env pid b with
      | Some x, Some y => Some (x * y)%Z
      | _, _ => None
      end
  | NixFloorDiv a b =>
      match eval_nix env pid a, eval_nix env pid b with
      | Some x, Some y => if Z.eqb y 0%Z then None else Some (Z.div x y)
      | _, _ => None
      end
  | NixMin a b =>
      match eval_nix env pid a, eval_nix env pid b with
      | Some x, Some y => Some (Z.min x y)
      | _, _ => None
      end
  | NixProgramId ax => Some (pid ax)
  end.

Fixpoint eval_nki_cond (env : string -> option Z) (pid : nat -> Z) (c : nki_cond)
    : option bool :=
  match c with
  | NcondCmp op l r =>
      match eval_nix env pid l, eval_nix env pid r with
      | Some x, Some y => Some (eval_tcmp (nki_cmp_to_tile op) x y)
      | _, _ => None
      end
  | NcondAnd a b =>
      match eval_nki_cond env pid a, eval_nki_cond env pid b with
      | Some x, Some y => Some (x && y)
      | _, _ => None
      end
  | NcondOr a b =>
      match eval_nki_cond env pid a, eval_nki_cond env pid b with
      | Some x, Some y => Some (x || y)
      | _, _ => None
      end
  end.

Definition eval_nki_slice (env : string -> option Z) (pid : nat -> Z)
    (s : nki_dim_slice) : option (nat * nat) :=
  match s with
  | NdsIndex e =>
      match eval_nix env pid e with
      | Some z => if (0 <=? z)%Z then Some (Z.to_nat z, 1%nat) else None
      | None => None
      end
  | NdsRange lo hi =>
      match eval_nix env pid lo, eval_nix env pid hi with
      | Some l, Some h =>
          if (0 <=? l)%Z && (l <=? h)%Z then Some (Z.to_nat l, Z.to_nat (h - l))
          else None
      | _, _ => None
      end
  end.

Fixpoint eval_nki_slices (env : string -> option Z) (pid : nat -> Z)
    (ss : list nki_dim_slice) : option (list (nat * nat)) :=
  match ss with
  | [] => Some []
  | s :: rest =>
      match eval_nki_slice env pid s, eval_nki_slices env pid rest with
      | Some ax, Some axs => Some (ax :: axs)
      | _, _ => None
      end
  end.

Inductive nki_mem_space : Type :=
| NmsHbm
| NmsSbuf
| NmsPsum.

Definition nki_read_space (st : tile_exec_state) (sp : nki_mem_space) (nm : string)
    : tile_grid :=
  match sp with
  | NmsHbm => tes_hbm st nm
  | NmsSbuf => tes_sbuf st nm
  | NmsPsum => tes_psum st nm
  end.

Definition nki_write_space (st : tile_exec_state) (sp : nki_mem_space)
    (nm : string) (g : tile_grid) : tile_exec_state :=
  match sp with
  | NmsHbm => hbm_set st nm g
  | NmsSbuf => sbuf_set st nm g
  | NmsPsum => psum_set st nm g
  end.

Definition nki_space_row_stride (st : tile_exec_state) (sp : nki_mem_space) (nm : string)
    : list nat :=
  match sp with
  | NmsHbm => tes_hbm_row_stride st nm
  | NmsSbuf | NmsPsum => []
  end.

Definition eval_nki_ref_read (sp : nki_mem_space) (st : tile_exec_state)
    (r : nki_tensor_ref) : option tile_grid :=
  match eval_nki_slices (tes_env st) (tes_pid st) (ntr_slices r) with
  | None => None
  | Some axs =>
      let g := nki_read_space st sp (ntr_var r) in
      let '(r0, c0, rl_opt, cl_opt) :=
        slices_2d_window_strided (nki_space_row_stride st sp (ntr_var r)) 0%nat axs in
      Some (fun i j =>
        let in_r := match rl_opt with Some rl => (i <? rl)%nat | None => true end in
        let in_c := match cl_opt with Some cl => (j <? cl)%nat | None => true end in
        if in_r && in_c then g (r0 + i)%nat (c0 + j)%nat else 0%Z)
  end.

Definition eval_nki_ref_write (sp : nki_mem_space) (st : tile_exec_state)
    (r : nki_tensor_ref) (dims_opt : option (nat * nat)) (src : tile_grid)
    : option tile_exec_state :=
  match eval_nki_slices (tes_env st) (tes_pid st) (ntr_slices r) with
  | None => None
  | Some axs =>
      let '(r0, c0, rl_opt, cl_opt) :=
        slices_2d_window_strided (nki_space_row_stride st sp (ntr_var r)) 0%nat axs in
      let r_lim := match rl_opt, dims_opt with
                   | Some rl, _ => Some rl
                   | None, Some (p, _) => Some p
                   | None, None => None
                   end in
      let c_lim := match cl_opt, dims_opt with
                   | Some cl, _ => Some cl
                   | None, Some (_, f) => Some f
                   | None, None => None
                   end in
      let write_grid (old : tile_grid) : tile_grid :=
        fun i j =>
          let in_r := (r0 <=? i)%nat &&
                      match r_lim with Some rl => (i <? r0 + rl)%nat | None => true end in
          let in_c := (c0 <=? j)%nat &&
                      match c_lim with Some cl => (j <? c0 + cl)%nat | None => true end in
          if in_r && in_c then src (i - r0)%nat (j - c0)%nat else old i j in
      Some (nki_write_space st sp (ntr_var r)
              (write_grid (nki_read_space st sp (ntr_var r))))
  end.

Definition eval_nki_scalar (hw : tile_hw_ops) (st : tile_exec_state)
    (sc : nki_scalar_val) : option Z :=
  match sc with
  | NsvInt z => thw_eval_int hw z
  | NsvSci m e => thw_eval_sci hw m e
  | NsvRatio n d => thw_eval_ratio hw n d
  | NsvTensor r =>
      match eval_nki_ref_read NmsSbuf st r with
      | Some g => Some (g 0%nat 0%nat)
      | None => None
      end
  end.

Definition eval_nki_scalar_opt (hw : tile_hw_ops) (st : tile_exec_state)
    (o : option nki_scalar_val) : option (option Z) :=
  match o with
  | None => Some None
  | Some sc =>
      match eval_nki_scalar hw st sc with
      | Some v => Some (Some v)
      | None => None
      end
  end.

Definition eval_nki_scalar_row (hw : tile_hw_ops) (st : tile_exec_state)
    (sc : nki_scalar_val) : option (nat -> Z) :=
  match sc with
  | NsvTensor r =>
      match eval_nki_ref_read NmsSbuf st r with
      | Some g => Some (fun row => g row 0%nat)
      | None => None
      end
  | _ =>
      match eval_nki_scalar hw st sc with
      | Some v => Some (fun _ => v)
      | None => None
      end
  end.

Definition eval_nki_scalar_row_opt (hw : tile_hw_ops) (st : tile_exec_state)
    (o : option nki_scalar_val) : option (nat -> option Z) :=
  match o with
  | None => Some (fun _ => None)
  | Some sc =>
      match eval_nki_scalar_row hw st sc with
      | Some f => Some (fun r => Some (f r))
      | None => None
      end
  end.

Inductive eval_nki_stmt (meta : nki_buf_meta_env) (hw : tile_hw_ops)
    : tile_exec_state -> nki_stmt -> tile_exec_state -> Prop :=
| EvalNkiSbufAllocFalse : forall st bid var r dt,
    eval_nki_stmt meta hw st (NsSbufAlloc bid var r dt false)
      (sbuf_alloc_state st var (nki_dtype_to_tile dt) false)
| EvalNkiSbufAllocTrue : forall st bid var r dt,
    eval_nki_stmt meta hw st (NsSbufAlloc bid var r dt true)
      (sbuf_alloc_state st var (nki_dtype_to_tile dt) true)
| EvalNkiSbufAllocNdFalse : forall st bid var r fdims dt,
    eval_nki_stmt meta hw st (NsSbufAllocNd bid var r fdims dt false)
      (sbuf_alloc_state st var (nki_dtype_to_tile dt) false)
| EvalNkiSbufAllocNdTrue : forall st bid var r fdims dt,
    eval_nki_stmt meta hw st (NsSbufAllocNd bid var r fdims dt true)
      (sbuf_alloc_state st var (nki_dtype_to_tile dt) true)
| EvalNkiSbufZero : forall st bid var,
    eval_nki_stmt meta hw st (NsSbufZero bid var)
      (sbuf_set st var tile_grid_zero)
| EvalNkiMemset : forall st dst val v st',
    eval_nki_scalar hw st val = Some v ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) (fun _ _ => v) = Some st' ->
    eval_nki_stmt meta hw st (NsMemset dst val) st'
| EvalNkiSbufFree : forall st bid,
    eval_nki_stmt meta hw st (NsSbufFree bid) st
| EvalNkiPsumAlloc : forall st b var p f,
    eval_nki_stmt meta hw st (NsPsumAlloc b var p f) st
| EvalNkiHbmAlloc : forall st var sh dt shared g_fresh,
    eval_nki_stmt meta hw st (NsHbmAlloc var sh dt shared)
      (hbm_set st var g_fresh)
| EvalNkiLetIndex : forall st var e z,
    eval_nix (tes_env st) (tes_pid st) e = Some z ->
    eval_nki_stmt meta hw st (NsLetIndex var e) (state_env_set st var z)
| EvalNkiDmaLoad : forall st dst src bm g_src st',
    meta (ntr_var dst) = Some bm ->
    eval_nki_ref_read NmsHbm st src = Some g_src ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm, nbm_cols bm)) g_src = Some st' ->
    eval_nki_stmt meta hw st (NsDmaLoad dst src) st'
| EvalNkiDmaStore : forall st dst src bm g_src st',
    meta (ntr_var src) = Some bm ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nki_ref_write NmsHbm st dst (Some (nbm_rows bm, nbm_cols bm)) g_src = Some st' ->
    eval_nki_stmt meta hw st (NsDmaStore dst src) st'
| EvalNkiMatmul : forall st bank psum_var stat_ref mov_ref acc dr
                         bm_acc bm_stat g_stat g_mov g_out st',
    meta psum_var = Some bm_acc ->
    meta (ntr_var stat_ref) = Some bm_stat ->
    eval_nki_ref_read NmsSbuf st stat_ref = Some g_stat ->
    eval_nki_ref_read NmsSbuf st mov_ref = Some g_mov ->
    thw_matmul hw (nbm_dt bm_stat) dr (nbm_rows bm_acc) (nbm_rows bm_stat) (nbm_cols bm_acc)
      g_stat g_mov (tes_psum st psum_var) acc = Some g_out ->
    eval_nki_ref_write NmsPsum st (nki_var_ref psum_var)
      (Some (nbm_rows bm_acc, nbm_cols bm_acc)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsMatmul bank psum_var stat_ref mov_ref acc dr) st'
| EvalNkiMatmulLoopStep : forall st bank ki_var psum_var stat_ref mov_ref dr
                                 z bm_acc bm_stat g_stat g_mov g_out st',
    tes_env st ki_var = Some z ->
    meta psum_var = Some bm_acc ->
    meta (ntr_var stat_ref) = Some bm_stat ->
    eval_nki_ref_read NmsSbuf st stat_ref = Some g_stat ->
    eval_nki_ref_read NmsSbuf st mov_ref = Some g_mov ->
    thw_matmul hw (nbm_dt bm_stat) dr (nbm_rows bm_acc) (nbm_rows bm_stat) (nbm_cols bm_acc)
      g_stat g_mov (tes_psum st psum_var) (negb (Z.eqb z 0%Z)) = Some g_out ->
    eval_nki_ref_write NmsPsum st (nki_var_ref psum_var)
      (Some (nbm_rows bm_acc, nbm_cols bm_acc)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsMatmulLoopStep bank ki_var psum_var stat_ref mov_ref dr) st'
| EvalNkiTranspose : forall st tb pt dst src use_te bm_pt bm_src g_src g_out st',
    meta pt = Some bm_pt ->
    meta (ntr_var src) = Some bm_src ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    thw_transpose hw (negb use_te) (nbm_dt bm_src) (nbm_cols bm_pt) (nbm_rows bm_pt) g_src = Some g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_pt, nbm_cols bm_pt)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTranspose tb pt dst src use_te) st'
| EvalNkiPsumDrain : forall st bank dst psum_src use_se bm_p bm_dst g_out st',
    meta psum_src = Some bm_p ->
    meta (ntr_var dst) = Some bm_dst ->
    grid_pointwise_ok (Some (nbm_rows bm_p, nbm_cols bm_p))
      (fun r c => drain_cast_val hw (nbm_dt bm_dst) (tes_psum st psum_src r c)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_p, nbm_cols bm_p)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsPsumDrain bank dst psum_src use_se) st'
| EvalNkiPsumDrainScaled : forall st bank dst psum_src sc bm_p bm_dst s_val g_out st',
    meta psum_src = Some bm_p ->
    meta (ntr_var dst) = Some bm_dst ->
    eval_nki_scalar hw st sc = Some s_val ->
    grid_pointwise_ok (Some (nbm_rows bm_p, nbm_cols bm_p))
      (fun r c =>
         match thw_bin_op hw TileBinMul (tes_psum st psum_src r c) s_val with
         | Some prod => drain_cast_val hw (nbm_dt bm_dst) prod
         | None => None
         end) g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_p, nbm_cols bm_p)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsPsumDrainScaled bank dst psum_src sc) st'
| EvalNkiSbufCopySameDt : forall st dst src g_src st',
    (match meta (ntr_var src), meta (ntr_var dst) with
     | Some bs, Some bd => tile_dtype_eqb (nbm_dt bs) (nbm_dt bd) = true
     | _, _ => True
     end) ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_src = Some st' ->
    eval_nki_stmt meta hw st (NsSbufCopy dst src) st'
| EvalNkiSbufCopyCast : forall st dst src bs bd g_src g_out st',
    meta (ntr_var src) = Some bs ->
    meta (ntr_var dst) = Some bd ->
    tile_dtype_eqb (nbm_dt bs) (nbm_dt bd) = false ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    grid_pointwise_ok (Some (nbm_rows bd, nbm_cols bd))
      (fun r c => thw_uop hw (TileUnaryCast (nbm_dt bd)) (g_src r c)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bd, nbm_cols bd)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsSbufCopy dst src) st'
| EvalNkiTensorBinary : forall st dst s1 s2 op g1 g2 g_out st',
    eval_nki_ref_read NmsSbuf st s1 = Some g1 ->
    eval_nki_ref_read NmsSbuf st s2 = Some g2 ->
    grid_pointwise_ok (nki_meta_dims meta (ntr_var dst))
      (fun r c => thw_bin_op hw (nki_alu_to_tile op) (g1 r c) (g2 r c)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTensorBinary dst s1 s2 op) st'
| EvalNkiTensorScalar1 : forall st dst src op0 c0 use_se g_src s0 g_out st',
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nki_scalar_row hw st c0 = Some s0 ->
    grid_pointwise_ok (nki_meta_dims meta (ntr_var dst))
      (fun r c => thw_bin_op hw (nki_alu_to_tile op0) (g_src r c) (s0 r)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTensorScalar dst src op0 c0 None use_se) st'
| EvalNkiTensorScalar2 : forall st dst src op0 c0 op1 c1 use_se g_src s0 s1 g_out st',
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nki_scalar_row hw st c0 = Some s0 ->
    eval_nki_scalar_row hw st c1 = Some s1 ->
    grid_pointwise_ok (nki_meta_dims meta (ntr_var dst))
      (fun r c =>
         match thw_bin_op hw (nki_alu_to_tile op0) (g_src r c) (s0 r) with
         | Some mid => thw_bin_op hw (nki_alu_to_tile op1) mid (s1 r)
         | None => None
         end) g_out ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTensorScalar dst src op0 c0 (Some (op1, c1)) use_se) st'
| EvalNkiTensorReduce : forall st dst src op rop bm_src g_src g_out st',
    nki_alu_to_red op = Some rop ->
    meta (ntr_var src) = Some bm_src ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    grid_pointwise_ok (Some (nbm_rows bm_src, 1%nat))
      (fun r _ => eval_reduce_list (thw_red_step hw rop)
                    (map (fun j => g_src r j) (seq 0 (nbm_cols bm_src)))) g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_src, 1%nat)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTensorReduce dst src op) st'
| EvalNkiActivation : forall st dst src op sc_opt g_src sc_fn g_out st',
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nki_scalar_row_opt hw st sc_opt = Some sc_fn ->
    grid_pointwise_ok (nki_meta_dims meta (ntr_var dst))
      (fun r c => thw_act_op hw (nki_act_to_tile op) (sc_fn r) None (g_src r c)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsActivation dst src op sc_opt) st'
| EvalNkiActivationReduce : forall st dst src op bias_opt red_op rop red_dst
                                   bm_dst g_src g_bias_opt g_act g_red st1 st',
    nki_alu_to_red red_op = Some rop ->
    meta (ntr_var dst) = Some bm_dst ->
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    (match bias_opt, g_bias_opt with
     | None, None => True
     | Some b, Some gb => eval_nki_ref_read NmsSbuf st b = Some gb
     | _, _ => False
     end) ->
    grid_pointwise_ok (Some (nbm_rows bm_dst, nbm_cols bm_dst))
      (fun r c => thw_act_op hw (nki_act_to_tile op) None
                    (option_map (fun b => b r c) g_bias_opt) (g_src r c)) g_act ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_dst, nbm_cols bm_dst)) g_act = Some st1 ->
    grid_pointwise_ok (Some (nbm_rows bm_dst, 1%nat))
      (fun r _ => eval_reduce_list (thw_red_step hw rop)
                    (map (fun j => g_act r j) (seq 0 (nbm_cols bm_dst)))) g_red ->
    eval_nki_ref_write NmsSbuf st1 red_dst (Some (nbm_rows bm_dst, 1%nat)) g_red = Some st' ->
    eval_nki_stmt meta hw st (NsActivationReduce dst src op bias_opt red_op red_dst) st'
| EvalNkiReciprocal : forall st dst src use_ve g_src g_out st',
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    grid_pointwise_ok (nki_meta_dims meta (ntr_var dst))
      (fun r c => thw_lut_op hw TileLutRecip None (g_src r c)) g_out ->
    eval_nki_ref_write NmsSbuf st dst (nki_meta_dims meta (ntr_var dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsReciprocal dst src use_ve) st'
| EvalNkiStreamShuffleBcastRow : forall st dst_var src_var fe st',
    eval_nki_ref_write NmsSbuf st (nki_var_ref dst_var) (Some (128%nat, fe))
      (thw_bcast_row hw 128%nat fe (tes_sbuf st src_var)) = Some st' ->
    eval_nki_stmt meta hw st (NsStreamShuffleBcastRow dst_var src_var fe) st'
| EvalNkiTensorScan : forall st dst d0 d1 init op0 op1 bm_dst g0 g1 gi g_out st',
    meta (ntr_var dst) = Some bm_dst ->
    eval_nki_ref_read NmsSbuf st d0 = Some g0 ->
    eval_nki_ref_read NmsSbuf st d1 = Some g1 ->
    eval_nki_ref_read NmsSbuf st init = Some gi ->
    thw_affine_scan hw (nki_alu_to_tile op0) (nki_alu_to_tile op1)
      (nbm_rows bm_dst) (nbm_cols bm_dst) g0 g1 gi = Some g_out ->
    eval_nki_ref_write NmsSbuf st dst (Some (nbm_rows bm_dst, nbm_cols bm_dst)) g_out = Some st' ->
    eval_nki_stmt meta hw st (NsTensorScan dst d0 d1 init op0 op1) st'
| EvalNkiAffineSelectCausal : forall st dst src kvw off_e fv_sc g_src off fv g_out st',
    eval_nki_ref_read NmsSbuf st src = Some g_src ->
    eval_nix (tes_env st) (tes_pid st) off_e = Some off ->
    eval_nki_scalar hw st fv_sc = Some fv ->
    thw_causal_select hw kvw off fv g_src = Some g_out ->
    eval_nki_ref_write NmsSbuf st dst None g_out = Some st' ->
    eval_nki_stmt meta hw st (NsAffineSelectCausal dst src kvw off_e fv_sc) st'
| EvalNkiCoreBarrier : forall st dv,
    eval_nki_stmt meta hw st (NsCoreBarrier dv) st
| EvalNkiFor : forall st iv trip body n st',
    eval_nix (tes_env st) (tes_pid st) trip = Some n ->
    eval_nki_for_iter meta hw iv 0%nat (Z.to_nat (Z.max 0%Z n)) body st st' ->
    eval_nki_stmt meta hw st (NsFor iv trip body) st'
| EvalNkiIfTrue : forall st c tb eb st',
    eval_nki_cond (tes_env st) (tes_pid st) c = Some true ->
    eval_nki_stmts meta hw st tb st' ->
    eval_nki_stmt meta hw st (NsIfGuard c tb eb) st'
| EvalNkiIfFalse : forall st c tb eb st',
    eval_nki_cond (tes_env st) (tes_pid st) c = Some false ->
    eval_nki_stmts meta hw st eb st' ->
    eval_nki_stmt meta hw st (NsIfGuard c tb eb) st'

with eval_nki_stmts (meta : nki_buf_meta_env) (hw : tile_hw_ops)
    : tile_exec_state -> list nki_stmt -> tile_exec_state -> Prop :=
| EvalNkiStmtsNil : forall st,
    eval_nki_stmts meta hw st [] st
| EvalNkiStmtsCons : forall st s rest st1 st2,
    eval_nki_stmt meta hw st s st1 ->
    eval_nki_stmts meta hw st1 rest st2 ->
    eval_nki_stmts meta hw st (s :: rest) st2

with eval_nki_for_iter (meta : nki_buf_meta_env) (hw : tile_hw_ops)
    : string -> nat -> nat -> list nki_stmt -> tile_exec_state -> tile_exec_state -> Prop :=
| EvalNkiForDone : forall iv k body st,
    eval_nki_for_iter meta hw iv k 0%nat body st st
| EvalNkiForStep : forall iv k rem body st st1 st2,
    eval_nki_stmts meta hw (state_env_set st iv (Z.of_nat k)) body st1 ->
    eval_nki_for_iter meta hw iv (S k) rem body st1 st2 ->
    eval_nki_for_iter meta hw iv k (S rem) body st st2.

Theorem eval_nki_stmts_app : forall meta hw st s1 s2 st'',
  eval_nki_stmts meta hw st (s1 ++ s2) st'' <->
  exists st', eval_nki_stmts meta hw st s1 st' /\ eval_nki_stmts meta hw st' s2 st''.
Proof.
  intros meta hw st s1 s2 st''. split.
  - revert st. induction s1 as [|a rest IH]; intros st Hev; cbn in Hev.
    + exists st. split; [constructor | exact Hev].
    + inversion Hev; subst.
      destruct (IH st1 H4) as [st' [Hr Hs2]].
      exists st'. split; [econstructor; eassumption | exact Hs2].
  - intros [st' [H1 H2]].
    induction H1 as [st0 | st0 a rest st1 st2 Ha Hrest IH]; cbn; [exact H2|].
    econstructor; [exact Ha | apply IH; exact H2].
Qed.

(** ** 4. Soundness of [fold_nki_alloc_zero_stmts] *)

Local Lemma fold_nki_go_eq : forall xs,
  (fix go (l : list nki_stmt) : list nki_stmt :=
     match l with
     | [] => []
     | NsSbufAlloc tid v r dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
         if Nat.eqb tid tid' && String.eqb v v' then
           NsSbufAlloc tid v r dt true :: go rest
         else
           NsSbufAlloc tid v r dt false :: go tl
     | NsSbufAllocNd tid v r fdims dt false :: ((NsSbufZero tid' v' :: rest) as tl) =>
         if Nat.eqb tid tid' && String.eqb v v' then
           NsSbufAllocNd tid v r fdims dt true :: go rest
         else
           NsSbufAllocNd tid v r fdims dt false :: go tl
     | s :: rest => fold_nki_alloc_zero_stmt s :: go rest
     end) xs =
  fold_nki_alloc_zero_stmts xs.
Proof.
  intro xs. reflexivity.
Qed.

Local Lemma eval_nki_for_iter_body_iff : forall meta hw iv body1 body2,
  (forall st st', eval_nki_stmts meta hw st body1 st' <-> eval_nki_stmts meta hw st body2 st') ->
  forall rem k st st',
    eval_nki_for_iter meta hw iv k rem body1 st st' <->
    eval_nki_for_iter meta hw iv k rem body2 st st'.
Proof.
  intros meta hw iv body1 body2 Hiff rem.
  induction rem as [|rem' IH]; intros k st st'; split; intro H; inversion H; subst.
  - constructor.
  - constructor.
  - econstructor; [apply Hiff; eassumption | apply IH; eassumption].
  - econstructor; [apply Hiff; eassumption | apply IH; eassumption].
Qed.

Local Lemma fold_nki_stmts_of_stmt : forall meta hw xs,
  (forall s, In s xs -> forall a b,
     eval_nki_stmt meta hw a (fold_nki_alloc_zero_stmt s) b <->
     eval_nki_stmt meta hw a s b) ->
  forall a b,
    eval_nki_stmts meta hw a (fold_nki_alloc_zero_stmts xs) b <->
    eval_nki_stmts meta hw a xs b.
Proof.
  intros meta hw xs.
  induction xs as [|s1 r1 IH]; intros Hall a b; cbn; [tauto|].
  assert (Hs1 : forall x y, eval_nki_stmt meta hw x (fold_nki_alloc_zero_stmt s1) y <->
                            eval_nki_stmt meta hw x s1 y)
    by (apply Hall; left; reflexivity).
  assert (Hr1 : forall x y, eval_nki_stmts meta hw x (fold_nki_alloc_zero_stmts r1) y <->
                            eval_nki_stmts meta hw x r1 y)
    by (apply IH; intros s Hin; apply Hall; right; exact Hin).
  assert (Hcons :
    eval_nki_stmts meta hw a (fold_nki_alloc_zero_stmt s1 :: fold_nki_alloc_zero_stmts r1) b <->
    eval_nki_stmts meta hw a (s1 :: r1) b).
  { split; intro H; inversion H; subst; econstructor;
      try (apply Hs1; eassumption); try (apply Hr1; eassumption). }
  destruct s1; try exact Hcons.
  - destruct zeroed; [exact Hcons|].
    destruct r1 as [|s2 r2]; [exact Hcons|].
    destruct s2; try exact Hcons.
    destruct (Nat.eqb buf_id buf_id0 && String.eqb var var0) eqn:Heq; [|exact Hcons].
    apply Bool.andb_true_iff in Heq as [_ Hv]. apply String.eqb_eq in Hv. subst var0.
    split; intro H.
    + inversion H as [|? ? ? st1 ? H1 Hrest]; subst. inversion H1; subst.
      econstructor; [constructor|].
      apply (proj1 (Hr1 (sbuf_alloc_state a var (nki_dtype_to_tile dt) false) b)).
      cbn [fold_nki_alloc_zero_stmts fold_nki_alloc_zero_stmt].
      econstructor; [constructor | exact Hrest].
    + inversion H as [|? ? ? st1 ? H1 Hrest]; subst. inversion H1; subst.
      econstructor; [constructor|].
      apply (proj2 (Hr1 _ b)) in Hrest.
      cbn [fold_nki_alloc_zero_stmts fold_nki_alloc_zero_stmt] in Hrest.
      inversion Hrest as [|? ? ? st3 ? H3 H4]; subst. inversion H3; subst. exact H4.
  - destruct zeroed; [exact Hcons|].
    destruct r1 as [|s2 r2]; [exact Hcons|].
    destruct s2; try exact Hcons.
    destruct (Nat.eqb buf_id buf_id0 && String.eqb var var0) eqn:Heq; [|exact Hcons].
    apply Bool.andb_true_iff in Heq as [_ Hv]. apply String.eqb_eq in Hv. subst var0.
    split; intro H.
    + inversion H as [|? ? ? st1 ? H1 Hrest]; subst. inversion H1; subst.
      econstructor; [constructor|].
      apply (proj1 (Hr1 (sbuf_alloc_state a var (nki_dtype_to_tile dt) false) b)).
      cbn [fold_nki_alloc_zero_stmts fold_nki_alloc_zero_stmt].
      econstructor; [constructor | exact Hrest].
    + inversion H as [|? ? ? st1 ? H1 Hrest]; subst. inversion H1; subst.
      econstructor; [constructor|].
      apply (proj2 (Hr1 _ b)) in Hrest.
      cbn [fold_nki_alloc_zero_stmts fold_nki_alloc_zero_stmt] in Hrest.
      inversion Hrest as [|? ? ? st3 ? H3 H4]; subst. inversion H3; subst. exact H4.
Qed.

Local Fixpoint fold_nki_alloc_zero_stmt_sound (meta : nki_buf_meta_env) (hw : tile_hw_ops)
    (s : nki_stmt) {struct s} :
  forall st st',
    eval_nki_stmt meta hw st (fold_nki_alloc_zero_stmt s) st' <->
    eval_nki_stmt meta hw st s st'.
Proof.
  destruct s; intros st st'; cbn [fold_nki_alloc_zero_stmt]; try tauto.
  - (* NsFor *)
    rewrite fold_nki_go_eq.
    assert (Hbody : forall a b,
      eval_nki_stmts meta hw a (fold_nki_alloc_zero_stmts body) b <->
      eval_nki_stmts meta hw a body b).
    { apply fold_nki_stmts_of_stmt.
      clear st st'. induction body as [|h t IH]; intros s Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_sound | exact (IH s Hin)]. }
    split; intro H; inversion H; subst;
      (eapply EvalNkiFor; [eassumption | apply (eval_nki_for_iter_body_iff _ _ _ _ _ Hbody); eassumption]).
  - (* NsIfGuard *)
    rewrite !fold_nki_go_eq.
    assert (Htb : forall a b,
      eval_nki_stmts meta hw a (fold_nki_alloc_zero_stmts then_b) b <->
      eval_nki_stmts meta hw a then_b b).
    { apply fold_nki_stmts_of_stmt.
      clear st st' else_b. induction then_b as [|h t IH]; intros s Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_sound | exact (IH s Hin)]. }
    assert (Heb : forall a b,
      eval_nki_stmts meta hw a (fold_nki_alloc_zero_stmts else_b) b <->
      eval_nki_stmts meta hw a else_b b).
    { apply fold_nki_stmts_of_stmt.
      clear st st' then_b Htb. induction else_b as [|h t IH]; intros s Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_sound | exact (IH s Hin)]. }
    split; intro H; inversion H; subst;
      first [ apply EvalNkiIfTrue; [assumption | apply Htb; assumption]
            | apply EvalNkiIfFalse; [assumption | apply Heb; assumption] ].
Qed.

Theorem fold_nki_alloc_zero_sound : forall meta hw st xs st',
  eval_nki_stmts meta hw st (fold_nki_alloc_zero_stmts xs) st' <->
  eval_nki_stmts meta hw st xs st'.
Proof.
  intros meta hw st xs st'.
  apply fold_nki_stmts_of_stmt.
  intros s _. apply fold_nki_alloc_zero_stmt_sound.
Qed.

Local Lemma flat_map_cons_eq : forall A B (f : A -> list B) (a : A) (l : list A),
  flat_map f (a :: l) = f a ++ flat_map f l.
Proof. reflexivity. Qed.

(** [fold_nki_alloc_zero_stmts] preserves collected buffer metadata identically. *)
Local Lemma fold_nki_stmts_meta_of_stmt : forall xs,
  (forall s, In s xs -> nki_collect_meta_stmt (fold_nki_alloc_zero_stmt s) = nki_collect_meta_stmt s) ->
  nki_collect_meta_stmts (fold_nki_alloc_zero_stmts xs) = nki_collect_meta_stmts xs.
Proof.
  unfold nki_collect_meta_stmts.
  induction xs as [|s1 r1 IH]; intros Hall; [reflexivity|].
  assert (Hs1 : nki_collect_meta_stmt (fold_nki_alloc_zero_stmt s1) = nki_collect_meta_stmt s1)
    by (apply Hall; left; reflexivity).
  assert (Hr1 : flat_map nki_collect_meta_stmt (fold_nki_alloc_zero_stmts r1) =
                flat_map nki_collect_meta_stmt r1)
    by (apply IH; intros s Hin; apply Hall; right; exact Hin).
  destruct s1;
    try (lazymatch goal with
         | |- context [fold_nki_alloc_zero_stmts (?a :: ?l)] =>
             replace (fold_nki_alloc_zero_stmts (a :: l))
               with (fold_nki_alloc_zero_stmt a :: fold_nki_alloc_zero_stmts l) by reflexivity
         end;
         rewrite !flat_map_cons_eq, Hs1, Hr1; reflexivity).
  - destruct zeroed.
    + replace (fold_nki_alloc_zero_stmts (NsSbufAlloc buf_id var rect dt true :: r1))
        with (NsSbufAlloc buf_id var rect dt true :: fold_nki_alloc_zero_stmts r1) by reflexivity.
      rewrite !flat_map_cons_eq, Hr1. reflexivity.
    + destruct r1 as [|s2 r2]; [reflexivity|].
      destruct s2;
        try (lazymatch goal with
             | |- context [fold_nki_alloc_zero_stmts (?a :: ?l)] =>
                 replace (fold_nki_alloc_zero_stmts (a :: l))
                   with (a :: fold_nki_alloc_zero_stmts l) by reflexivity
             end;
             rewrite !flat_map_cons_eq, Hr1; reflexivity).
      destruct (Nat.eqb buf_id buf_id0 && String.eqb var var0) eqn:Heq.
      * replace (fold_nki_alloc_zero_stmts
                   (NsSbufAlloc buf_id var rect dt false :: NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufAlloc buf_id var rect dt true :: fold_nki_alloc_zero_stmts r2)
          by (cbn [fold_nki_alloc_zero_stmts]; rewrite Heq; reflexivity).
        replace (fold_nki_alloc_zero_stmts (NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufZero buf_id0 var0 :: fold_nki_alloc_zero_stmts r2) in Hr1 by reflexivity.
        rewrite !flat_map_cons_eq in Hr1 |- *.
        cbn [nki_collect_meta_stmt app] in Hr1 |- *.
        rewrite Hr1. reflexivity.
      * replace (fold_nki_alloc_zero_stmts
                   (NsSbufAlloc buf_id var rect dt false :: NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufAlloc buf_id var rect dt false ::
                fold_nki_alloc_zero_stmts (NsSbufZero buf_id0 var0 :: r2))
          by (cbn [fold_nki_alloc_zero_stmts]; rewrite Heq; reflexivity).
        rewrite !flat_map_cons_eq, Hr1. reflexivity.
  - destruct zeroed.
    + replace (fold_nki_alloc_zero_stmts (NsSbufAllocNd buf_id var rect f_dims dt true :: r1))
        with (NsSbufAllocNd buf_id var rect f_dims dt true :: fold_nki_alloc_zero_stmts r1)
        by reflexivity.
      rewrite !flat_map_cons_eq, Hr1. reflexivity.
    + destruct r1 as [|s2 r2]; [reflexivity|].
      destruct s2;
        try (lazymatch goal with
             | |- context [fold_nki_alloc_zero_stmts (?a :: ?l)] =>
                 replace (fold_nki_alloc_zero_stmts (a :: l))
                   with (a :: fold_nki_alloc_zero_stmts l) by reflexivity
             end;
             rewrite !flat_map_cons_eq, Hr1; reflexivity).
      destruct (Nat.eqb buf_id buf_id0 && String.eqb var var0) eqn:Heq.
      * replace (fold_nki_alloc_zero_stmts
                   (NsSbufAllocNd buf_id var rect f_dims dt false :: NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufAllocNd buf_id var rect f_dims dt true :: fold_nki_alloc_zero_stmts r2)
          by (cbn [fold_nki_alloc_zero_stmts]; rewrite Heq; reflexivity).
        replace (fold_nki_alloc_zero_stmts (NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufZero buf_id0 var0 :: fold_nki_alloc_zero_stmts r2) in Hr1 by reflexivity.
        rewrite !flat_map_cons_eq in Hr1 |- *.
        cbn [nki_collect_meta_stmt app] in Hr1 |- *.
        rewrite Hr1. reflexivity.
      * replace (fold_nki_alloc_zero_stmts
                   (NsSbufAllocNd buf_id var rect f_dims dt false :: NsSbufZero buf_id0 var0 :: r2))
          with (NsSbufAllocNd buf_id var rect f_dims dt false ::
                fold_nki_alloc_zero_stmts (NsSbufZero buf_id0 var0 :: r2))
          by (cbn [fold_nki_alloc_zero_stmts]; rewrite Heq; reflexivity).
        rewrite !flat_map_cons_eq, Hr1. reflexivity.
Qed.

Local Lemma nki_collect_meta_go_eq : forall l,
  (fix go (xs : list nki_stmt) : list (string * nki_buf_meta) :=
     match xs with [] => [] | x :: r => nki_collect_meta_stmt x ++ go r end) l =
  nki_collect_meta_stmts l.
Proof.
  induction l as [|x r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Local Fixpoint fold_nki_alloc_zero_stmt_meta (s : nki_stmt) {struct s} :
  nki_collect_meta_stmt (fold_nki_alloc_zero_stmt s) = nki_collect_meta_stmt s.
Proof.
  destruct s; cbn [fold_nki_alloc_zero_stmt nki_collect_meta_stmt]; try reflexivity.
  - rewrite fold_nki_go_eq, !nki_collect_meta_go_eq.
    apply fold_nki_stmts_meta_of_stmt.
    induction body as [|h t IH]; intros x Hin; [inversion Hin|].
    destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_meta | exact (IH x Hin)].
  - rewrite !fold_nki_go_eq, !nki_collect_meta_go_eq. f_equal.
    + apply fold_nki_stmts_meta_of_stmt.
      clear else_b. induction then_b as [|h t IH]; intros x Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_meta | exact (IH x Hin)].
    + apply fold_nki_stmts_meta_of_stmt.
      clear then_b. induction else_b as [|h t IH]; intros x Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply fold_nki_alloc_zero_stmt_meta | exact (IH x Hin)].
Qed.

Lemma fold_nki_alloc_zero_stmts_meta : forall xs,
  nki_collect_meta_stmts (fold_nki_alloc_zero_stmts xs) = nki_collect_meta_stmts xs.
Proof.
  intro xs. apply fold_nki_stmts_meta_of_stmt.
  intros s _. apply fold_nki_alloc_zero_stmt_meta.
Qed.

(** ** 5. Mosaic Big-Step Operational Semantics Over [tile_exec_state] & [tile_hw_ops] *)

Fixpoint mosaic_collect_vmem_var_stmt (st : mosaic_stmt) {struct st} : list string :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list string :=
    match xs with [] => [] | s :: r => mosaic_collect_vmem_var_stmt s ++ go r end in
  match st with
  | MsVmemAlloc _ var _ _ _ _ => [var]
  | MsFor _ _ _ _ body => go body
  | _ => []
  end.

Definition mosaic_vmem_vars (stmts : list mosaic_stmt) : string -> bool :=
  let vs := flat_map mosaic_collect_vmem_var_stmt stmts in
  fun v => existsb (String.eqb v) vs.

Definition mosaic_vmem_shape_env : Type := string -> option (nat * nat).

Definition mosaic_shape_to_2d (sh : list nat) : option (nat * nat) :=
  match sh with
  | [p; f] => Some (p, f)
  | [n] => Some (n, 1%nat)
  | _ => None
  end.

Fixpoint mosaic_collect_vmem_shapes_stmt (st : mosaic_stmt) {struct st}
    : list (string * (nat * nat)) :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list (string * (nat * nat)) :=
    match xs with [] => [] | s :: r => mosaic_collect_vmem_shapes_stmt s ++ go r end in
  match st with
  | MsVmemAlloc _ var sh _ _ _ =>
      match mosaic_shape_to_2d sh with
      | Some d => [(var, d)]
      | None => []
      end
  | MsFor _ _ _ _ body => go body
  | _ => []
  end.

Fixpoint mosaic_lookup_shape (xs : list (string * (nat * nat))) (v : string)
    : option (nat * nat) :=
  match xs with
  | [] => None
  | (k, d) :: rest => if String.eqb k v then Some d else mosaic_lookup_shape rest v
  end.

Definition mosaic_vmem_shapes (stmts : list mosaic_stmt) : mosaic_vmem_shape_env :=
  let xs := flat_map mosaic_collect_vmem_shapes_stmt stmts in
  mosaic_lookup_shape xs.

Definition mosaic_bcast_read (sh_opt : option (nat * nat)) (g : tile_grid) (r c : nat) : Z :=
  match sh_opt with
  | Some (rp, rf) =>
      g (if Nat.eqb rp 1%nat then 0%nat else r)
        (if Nat.eqb rf 1%nat then 0%nat else c)
  | None => g r c
  end.

Definition mosaic_bin_to_tile (op : mosaic_binary_op) : tile_bin_op :=
  match op with
  | MbinAdd => TileBinAdd
  | MbinSub => TileBinSub
  | MbinMul => TileBinMul
  | MbinDiv => TileBinDiv
  | MbinMax => TileBinMax
  | MbinMin => TileBinMin
  end.

Definition mosaic_sc_to_tile (op : mosaic_scalar_op) : option tile_bin_op :=
  match op with
  | MscAdd => Some TileBinAdd
  | MscSub => Some TileBinSub
  | MscMul => Some TileBinMul
  | MscDiv => Some TileBinDiv
  | MscMax => Some TileBinMax
  | MscMin => Some TileBinMin
  | MscFill => None
  end.

Definition mosaic_red_to_tile (op : mosaic_reduce_op) : tile_reduce_op :=
  match op with
  | MredMax => TileRedMax
  | MredAdd => TileRedAdd
  end.

Definition eval_mosaic_idx (env : string -> option Z) (idx : mosaic_idx) : option Z :=
  match idx with
  | MidxConst z => Some z
  | MidxVar iv => env iv
  | MidxVarAdd iv d =>
      match env iv with Some z => Some (z + d)%Z | None => None end
  | MidxVarSub iv d =>
      match env iv with Some z => Some (z - d)%Z | None => None end
  end.

Fixpoint eval_mosaic_idx_list (env : string -> option Z) (idxs : list mosaic_idx)
    : option (list nat) :=
  match idxs with
  | [] => Some []
  | i :: rest =>
      match eval_mosaic_idx env i, eval_mosaic_idx_list env rest with
      | Some z, Some zs =>
          if (0 <=? z)%Z then Some (Z.to_nat z :: zs) else None
      | _, _ => None
      end
  end.

Definition mosaic_idx_2d_offset (xs : list nat) : nat * nat :=
  match xs with
  | [] => (0%nat, 0%nat)
  | [r0] => (r0, 0%nat)
  | r0 :: c0 :: _ => (r0, c0)
  end.

Definition eval_mosaic_float (hw : tile_hw_ops) (f : mosaic_float) : option Z :=
  match f with
  | MfltInt z => thw_eval_int hw z
  | MfltSci m e =>
      if (0 <=? e)%Z then thw_eval_sci hw m e
      else if (-12 <=? e)%Z then thw_eval_ratio hw m (Z.pow 10 (- e))
      else thw_eval_sci hw m e
  end.

Definition eval_mosaic_accum (env : string -> option Z) (am : mosaic_accum_mode)
    : option bool :=
  match am with
  | MaccFalse => Some false
  | MaccTrue => Some true
  | MaccGtZero iv =>
      match env iv with
      | Some z => Some (0 <? z)%Z
      | None => None
      end
  end.

Definition eval_mosaic_unary_op (hw : tile_hw_ops) (op : mosaic_unary_op) (x : Z)
    : option Z :=
  match op with
  | MunExp => thw_lut_op hw TileLutExp None x
  | MunTanh => thw_lut_op hw TileLutTanh None x
  | MunRsqrt => thw_lut_op hw TileLutRsqrt None x
  | MunReciprocal => thw_lut_op hw TileLutRecip None x
  | MunNeg => thw_uop hw TileUnaryNeg x
  | MunAbs => thw_uop hw TileUnaryAbs x
  | MunSqrt => thw_uop hw TileUnarySqrt x
  | MunCastBf16 => thw_uop hw (TileUnaryCast TileBF16) x
  | MunCastF32 => thw_uop hw (TileUnaryCast TileF32) x
  | MunCopy => thw_uop hw TileUnaryCopy x
  end.

Definition mosaic_write_window (old src : tile_grid) (r0 c0 : nat)
    (dims_opt : option (nat * nat)) : tile_grid :=
  fun i j =>
    let in_r := (r0 <=? i)%nat &&
                match dims_opt with Some (p, _) => (i <? r0 + p)%nat | None => true end in
    let in_c := (c0 <=? j)%nat &&
                match dims_opt with Some (_, f) => (j <? c0 + f)%nat | None => true end in
    if in_r && in_c then src (i - r0)%nat (j - c0)%nat else old i j.

Definition mos_dtype_to_tile (dt : mosaic_dtype) : tile_dtype :=
  match dt with
  | MosBf16 => TileBF16
  | MosF32 => TileF32
  | MosI32 | MosU32 => TileF32
  end.

Inductive eval_mosaic_stmt (is_vmem : string -> bool) (shapes : mosaic_vmem_shape_env)
    (hw : tile_hw_ops)
    : tile_exec_state -> mosaic_stmt -> tile_exec_state -> Prop :=
| EvalMosVmemAllocFalse : forall st bid var sh dt buf,
    eval_mosaic_stmt is_vmem shapes hw st (MsVmemAlloc bid var sh dt buf false)
      (sbuf_alloc_state st var (mos_dtype_to_tile dt) false)
| EvalMosVmemAllocTrue : forall st bid var sh dt buf,
    eval_mosaic_stmt is_vmem shapes hw st (MsVmemAlloc bid var sh dt buf true)
      (sbuf_alloc_state st var (mos_dtype_to_tile dt) true)
| EvalMosVmemZero : forall st bid var,
    eval_mosaic_stmt is_vmem shapes hw st (MsVmemZero bid var)
      (sbuf_set st var tile_grid_zero)
| EvalMosVmemUse : forall st bid req,
    eval_mosaic_stmt is_vmem shapes hw st (MsVmemUse bid req) st
| EvalMosVmemFree : forall st bid,
    eval_mosaic_stmt is_vmem shapes hw st (MsVmemFree bid) st
| EvalMosDmaLoad : forall st sem bid bytes src_var src_idx dst_var dst_idx rows cols
                          s_offs d_offs sr0 sc0 dr0 dc0,
    is_vmem src_var = false ->
    is_vmem dst_var = true ->
    eval_mosaic_idx_list (tes_env st) src_idx = Some s_offs ->
    eval_mosaic_idx_list (tes_env st) dst_idx = Some d_offs ->
    mosaic_idx_2d_offset s_offs = (sr0, sc0) ->
    mosaic_idx_2d_offset d_offs = (dr0, dc0) ->
    eval_mosaic_stmt is_vmem shapes hw st
      (MsEnqueueDma sem bid bytes src_var src_idx dst_var dst_idx rows cols)
      (sbuf_set st dst_var
         (mosaic_write_window (tes_sbuf st dst_var)
            (fun i j => tes_hbm st src_var (sr0 + i)%nat (sc0 + j)%nat)
            dr0 dc0 (Some (rows, Nat.max 1%nat cols))))
| EvalMosDmaStore : forall st sem bid bytes src_var src_idx dst_var dst_idx rows cols
                           s_offs d_offs sr0 sc0 dr0 dc0,
    is_vmem src_var = true ->
    is_vmem dst_var = false ->
    eval_mosaic_idx_list (tes_env st) src_idx = Some s_offs ->
    eval_mosaic_idx_list (tes_env st) dst_idx = Some d_offs ->
    mosaic_idx_2d_offset s_offs = (sr0, sc0) ->
    mosaic_idx_2d_offset d_offs = (dr0, dc0) ->
    eval_mosaic_stmt is_vmem shapes hw st
      (MsEnqueueDma sem bid bytes src_var src_idx dst_var dst_idx rows cols)
      (hbm_set st dst_var
         (mosaic_write_window (tes_hbm st dst_var)
            (fun i j => tes_sbuf st src_var (sr0 + i)%nat (sc0 + j)%nat)
            dr0 dc0 (Some (rows, Nat.max 1%nat cols))))
| EvalMosWaitDma : forall st sem,
    eval_mosaic_stmt is_vmem shapes hw st (MsWaitDma sem) st
| EvalMosMatmul : forall st lid rid aid lv rv av m n k am is_acc g_out,
    eval_mosaic_accum (tes_env st) am = Some is_acc ->
    thw_matmul hw TileBF16 false m k n
      (tes_sbuf st lv) (tes_sbuf st rv) (tes_sbuf st av) is_acc = Some g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsMatmul lid rid aid lv rv av m n k am)
      (sbuf_set st av
         (mosaic_write_window (tes_sbuf st av) g_out 0%nat 0%nat (Some (m, n))))
| EvalMosXluTranspose : forall st sid did sv dv rows cols g_out,
    thw_transpose hw true TileF32 rows cols (tes_sbuf st sv) = Some g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsXluTranspose sid did sv dv rows cols)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat (Some (cols, rows))))
| EvalMosVpuReduceAxis1 : forall st sid did sv dv op rows cols g_out,
    grid_pointwise_ok (Some (rows, 1%nat))
      (fun r _ => eval_reduce_list (thw_red_step hw (mosaic_red_to_tile op))
                    (map (fun j => tes_sbuf st sv r j) (seq 0 cols))) g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuReduce sid did sv dv op 1%nat rows cols)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat (Some (rows, 1%nat))))
| EvalMosVpuReduceAxis0 : forall st sid did sv dv op rows cols g_out,
    grid_pointwise_ok (Some (1%nat, cols))
      (fun _ c => eval_reduce_list (thw_red_step hw (mosaic_red_to_tile op))
                    (map (fun i => tes_sbuf st sv i c) (seq 0 rows))) g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuReduce sid did sv dv op 0%nat rows cols)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat (Some (1%nat, cols))))
| EvalMosVpuUnary : forall st sid did sv dv op dom_opt dims_opt g_out,
    grid_pointwise_ok dims_opt
      (fun r c => eval_mosaic_unary_op hw op
                    (mosaic_bcast_read (shapes sv) (tes_sbuf st sv) r c)) g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuUnary sid did sv dv op dom_opt dims_opt)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat dims_opt))
| EvalMosVpuBinary : forall st lid rid did lv rv dv op dims_opt g_out,
    grid_pointwise_ok dims_opt
      (fun r c => thw_bin_op hw (mosaic_bin_to_tile op)
                    (mosaic_bcast_read (shapes lv) (tes_sbuf st lv) r c)
                    (mosaic_bcast_read (shapes rv) (tes_sbuf st rv) r c)) g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuBinary lid rid did lv rv dv op dims_opt)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat dims_opt))
| EvalMosVpuScalarOp : forall st sid sv did dv op bop val dims_opt v g_out,
    mosaic_sc_to_tile op = Some bop ->
    eval_mosaic_float hw val = Some v ->
    grid_pointwise_ok dims_opt
      (fun r c => thw_bin_op hw bop (tes_sbuf st sv r c) v) g_out ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuScalar (Some (sid, sv)) did dv op val dims_opt)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) g_out 0%nat 0%nat dims_opt))
| EvalMosVpuScalarFill : forall st did dv val dims_opt v,
    eval_mosaic_float hw val = Some v ->
    eval_mosaic_stmt is_vmem shapes hw st (MsVpuScalar None did dv MscFill val dims_opt)
      (sbuf_set st dv
         (mosaic_write_window (tes_sbuf st dv) (fun _ _ => v) 0%nat 0%nat dims_opt))
| EvalMosFor : forall st iv start stop step body st',
    (0 < step)%Z ->
    eval_mosaic_for_iter is_vmem shapes hw iv start step 0%nat
      (tile_for_trip_count start stop step) body st st' ->
    eval_mosaic_stmt is_vmem shapes hw st (MsFor iv start stop step body) st'

with eval_mosaic_stmts (is_vmem : string -> bool) (shapes : mosaic_vmem_shape_env)
    (hw : tile_hw_ops)
    : tile_exec_state -> list mosaic_stmt -> tile_exec_state -> Prop :=
| EvalMosStmtsNil : forall st,
    eval_mosaic_stmts is_vmem shapes hw st [] st
| EvalMosStmtsCons : forall st s rest st1 st2,
    eval_mosaic_stmt is_vmem shapes hw st s st1 ->
    eval_mosaic_stmts is_vmem shapes hw st1 rest st2 ->
    eval_mosaic_stmts is_vmem shapes hw st (s :: rest) st2

with eval_mosaic_for_iter (is_vmem : string -> bool) (shapes : mosaic_vmem_shape_env)
    (hw : tile_hw_ops)
    : string -> Z -> Z -> nat -> nat -> list mosaic_stmt ->
      tile_exec_state -> tile_exec_state -> Prop :=
| EvalMosForDone : forall iv l s k body st,
    eval_mosaic_for_iter is_vmem shapes hw iv l s k 0%nat body st st
| EvalMosForStep : forall iv l s k rem body st st1 st2,
    eval_mosaic_stmts is_vmem shapes hw (state_env_set st iv (l + Z.of_nat k * s)%Z) body st1 ->
    eval_mosaic_for_iter is_vmem shapes hw iv l s (S k) rem body st1 st2 ->
    eval_mosaic_for_iter is_vmem shapes hw iv l s k (S rem) body st st2.

Theorem eval_mosaic_stmts_app : forall is_vmem shapes hw st s1 s2 st'',
  eval_mosaic_stmts is_vmem shapes hw st (s1 ++ s2) st'' <->
  exists st', eval_mosaic_stmts is_vmem shapes hw st s1 st' /\
              eval_mosaic_stmts is_vmem shapes hw st' s2 st''.
Proof.
  intros is_vmem shapes hw st s1 s2 st''. split.
  - revert st. induction s1 as [|a rest IH]; intros st Hev; cbn in Hev.
    + exists st. split; [constructor | exact Hev].
    + inversion Hev; subst.
      destruct (IH st1 H4) as [st' [Hr Hs2]].
      exists st'. split; [econstructor; eassumption | exact Hs2].
  - intros [st' [H1 H2]].
    induction H1 as [st0 | st0 a rest st1 st2 Ha Hrest IH]; cbn; [exact H2|].
    econstructor; [exact Ha | apply IH; exact H2].
Qed.

(** ** 6. Strip-Waits Equivalence for Proved Mosaic Async DMA Pipelining *)

Fixpoint mosaic_strip_waits_stmt (st : mosaic_stmt) {struct st} : list mosaic_stmt :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list mosaic_stmt :=
    match xs with
    | [] => []
    | s :: rest => mosaic_strip_waits_stmt s ++ go rest
    end in
  match st with
  | MsWaitDma _ => []
  | MsFor iv start stop step body => [MsFor iv start stop step (go body)]
  | _ => [st]
  end.

Fixpoint mosaic_strip_waits (xs : list mosaic_stmt) : list mosaic_stmt :=
  match xs with
  | [] => []
  | s :: rest => mosaic_strip_waits_stmt s ++ mosaic_strip_waits rest
  end.

Local Lemma mosaic_strip_waits_go_eq : forall xs,
  (fix go (l : list mosaic_stmt) : list mosaic_stmt :=
     match l with [] => [] | s :: r => mosaic_strip_waits_stmt s ++ go r end) xs =
  mosaic_strip_waits xs.
Proof.
  induction xs as [|s r IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma mosaic_strip_waits_app : forall xs ys,
  mosaic_strip_waits (xs ++ ys) = mosaic_strip_waits xs ++ mosaic_strip_waits ys.
Proof.
  induction xs as [|s r IH]; intro ys; cbn; [reflexivity|].
  rewrite IH, app_assoc. reflexivity.
Qed.

Local Lemma eval_mosaic_for_iter_body_iff : forall is_vmem shapes hw iv l s body1 body2,
  (forall st st',
     eval_mosaic_stmts is_vmem shapes hw st body1 st' <->
     eval_mosaic_stmts is_vmem shapes hw st body2 st') ->
  forall rem k st st',
    eval_mosaic_for_iter is_vmem shapes hw iv l s k rem body1 st st' <->
    eval_mosaic_for_iter is_vmem shapes hw iv l s k rem body2 st st'.
Proof.
  intros is_vmem shapes hw iv l s body1 body2 Hiff rem.
  induction rem as [|rem' IH]; intros k st st'; split; intro H; inversion H; subst.
  - constructor.
  - constructor.
  - econstructor; [apply Hiff; eassumption | apply IH; eassumption].
  - econstructor; [apply Hiff; eassumption | apply IH; eassumption].
Qed.

Local Lemma eval_mosaic_stmts_strip_waits_of_stmt : forall is_vmem shapes hw xs,
  (forall s, In s xs -> forall a b,
     eval_mosaic_stmts is_vmem shapes hw a (mosaic_strip_waits_stmt s) b <->
     eval_mosaic_stmt is_vmem shapes hw a s b) ->
  forall a b,
    eval_mosaic_stmts is_vmem shapes hw a (mosaic_strip_waits xs) b <->
    eval_mosaic_stmts is_vmem shapes hw a xs b.
Proof.
  intros is_vmem shapes hw xs.
  induction xs as [|s rest IH]; intros Hall a b; cbn; [tauto|].
  rewrite eval_mosaic_stmts_app.
  split.
  - intros [mid [Hs Hr]].
    econstructor.
    + apply (proj1 (Hall s (or_introl eq_refl) a mid) Hs).
    + apply (proj1 (IH (fun x Hx => Hall x (or_intror Hx)) mid b) Hr).
  - intro H. inversion H as [|? ? ? mid ? Hs Hr]; subst.
    exists mid. split.
    + apply (proj2 (Hall s (or_introl eq_refl) a mid) Hs).
    + apply (proj2 (IH (fun x Hx => Hall x (or_intror Hx)) mid b) Hr).
Qed.

Local Fixpoint eval_mosaic_stmt_strip_waits_iff
    (is_vmem : string -> bool) (shapes : mosaic_vmem_shape_env) (hw : tile_hw_ops)
    (s : mosaic_stmt) {struct s} :
  forall a b,
    eval_mosaic_stmts is_vmem shapes hw a (mosaic_strip_waits_stmt s) b <->
    eval_mosaic_stmt is_vmem shapes hw a s b.
Proof.
  destruct s; intros a b; cbn [mosaic_strip_waits_stmt];
    try (split; intro H;
         [ inversion H as [|? ? ? mid ? Hs Hr]; subst; inversion Hr; subst; exact Hs
         | econstructor; [exact H | constructor] ]).
  - (* MsWaitDma *)
    split; intro H; [inversion H; subst; constructor | inversion H; subst; constructor].
  - (* MsFor *)
    rewrite mosaic_strip_waits_go_eq.
    assert (Hbody : forall x y,
      eval_mosaic_stmts is_vmem shapes hw x (mosaic_strip_waits body) y <->
      eval_mosaic_stmts is_vmem shapes hw x body y).
    { apply eval_mosaic_stmts_strip_waits_of_stmt.
      clear a b. induction body as [|hd tl IH]; intros x Hin; [inversion Hin|].
      destruct Hin as [<- | Hin]; [apply eval_mosaic_stmt_strip_waits_iff | exact (IH x Hin)]. }
    split; intro H.
    + inversion H as [|? ? ? mid ? Hs Hr]; subst. inversion Hr; subst.
      inversion Hs; subst.
      eapply EvalMosFor; [eassumption|].
      apply (proj1 (eval_mosaic_for_iter_body_iff _ _ _ _ _ _ _ _ Hbody _ _ _ _)); eassumption.
    + inversion H; subst.
      econstructor; [|constructor].
      eapply EvalMosFor; [eassumption|].
      apply (proj2 (eval_mosaic_for_iter_body_iff _ _ _ _ _ _ _ _ Hbody _ _ _ _)); eassumption.
Qed.

Theorem eval_mosaic_stmts_strip_waits_iff :
  forall is_vmem shapes hw st xs st',
    eval_mosaic_stmts is_vmem shapes hw st (mosaic_strip_waits xs) st' <->
    eval_mosaic_stmts is_vmem shapes hw st xs st'.
Proof.
  intros is_vmem shapes hw st xs st'.
  apply eval_mosaic_stmts_strip_waits_of_stmt.
  intros s _. apply eval_mosaic_stmt_strip_waits_iff.
Qed.
