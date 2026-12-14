(** Staging geometry for the ordered FP32 tiled GEMM synchronization proof
    (#1649, Phase 1).

    For a valid row-major tile geometry ([gt_validb s t = true],
    [gt_print_tileb limit t = true], [gt_operands s = gt_row_major]), this
    module defines the thread-level A and B shared-memory staging coordinates
    matching [emit/OrderedTileGemmPrinter.v] and proves:
    - Bounds on K, row/column, and shared-memory offsets;
    - Injectivity of the shared-memory write indices (no write-write conflicts
      between threads or across iterations of the same thread);
    - Coverage of every shared-memory position read during compute;
    - Global index and staged-word correspondence with [OrderedTileGemm.v];
    - Double-buffer slot disjointness and parity flipping across K tiles. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized.
Open Scope nat_scope.

(** Arithmetic facts unpacked from [gt_validb s t = true] and
    [gt_print_tileb limit t = true]. *)
Record ots_staging_geometry s t : Prop := {
  osg_geom : gt_geometry s t;
  osg_threads_lo : 32 <= gt_threads t;
  osg_threads_hi : gt_threads t <= 1024;
  osg_akw_pos : 0 < gt_akw t;
  osg_akw_div_nt : gt_threads t = gt_a_rows_per_pass t * gt_akw t;
  osg_akw_div_bk : gt_bk t = (gt_bk t / gt_akw t) * gt_akw t;
  osg_apr_pos : 0 < gt_a_rows_per_pass t;
  osg_apr_div_bm : gt_bm t = (gt_bm t / gt_a_rows_per_pass t) * gt_a_rows_per_pass t;
  osg_agroups_pos : 0 < gt_bk t / gt_akw t;
  osg_arow_passes_pos : 0 < gt_bm t / gt_a_rows_per_pass t;
  osg_acount_eq : gt_a_count t = (gt_bm t / gt_a_rows_per_pass t) * (gt_bk t / gt_akw t);
  osg_acount_mul : gt_bm t * gt_bk t = gt_a_count t * gt_threads t;
  osg_bw_pos : 0 < gt_b_width t;
  osg_bw_div_nt : gt_threads t = gt_b_rows_per_pass t * gt_b_width t;
  osg_bw_div_bn : gt_bn t = gt_b_strips t * gt_b_width t;
  osg_bq_pos : 0 < gt_b_rows_per_pass t;
  osg_bu_pos : 0 < gt_b_strips t;
  osg_bq_div_bk : gt_bk t = (gt_bk t / gt_b_rows_per_pass t) * gt_b_rows_per_pass t;
  osg_bpasses_pos : 0 < gt_bk t / gt_b_rows_per_pass t;
  osg_bcount_eq : gt_b_count t = (gt_bk t / gt_b_rows_per_pass t) * gt_b_strips t;
  osg_bcount_mul : gt_bn t * gt_bk t = gt_b_count t * gt_threads t
}.

Lemma ots_staging_geometry_of_valid : forall s t limit,
  gt_validb s t = true -> gt_print_tileb limit t = true -> ots_staging_geometry s t.
Proof.
  intros s t limit Valid Print.
  pose proof (gt_validb_geometry s t Valid) as G.
  pose proof (gg_bm0 _ _ G) as Bm0.
  pose proof (gg_bn0 _ _ G) as Bn0.
  pose proof (gg_bk _ _ G) as Bk0.
  unfold gt_print_tileb in Print; repeat rewrite Bool.andb_true_iff in Print.
  destruct Print as [[[[[[[[[[[[NtHi NtLo] AcMod] BcMod] NtBw] BnBw] BkBq] NtAkw] BkAkw] BmApr] _] _] _].
  apply Nat.leb_le in NtHi, NtLo.
  apply Nat.eqb_eq in AcMod, BcMod, NtBw, BnBw, BkBq, NtAkw, BkAkw, BmApr.
  assert (Nt0 : 0 < gt_threads t) by lia.
  assert (Akw0 : 0 < gt_akw t).
  { unfold gt_akw; destruct (gt_bk t mod 8 =? 0); lia. }
  assert (AkwNt : gt_threads t = gt_a_rows_per_pass t * gt_akw t).
  { unfold gt_a_rows_per_pass; exact (gt_divides _ _ Akw0 NtAkw). }
  assert (AkwBk : gt_bk t = (gt_bk t / gt_akw t) * gt_akw t) by (exact (gt_divides _ _ Akw0 BkAkw)).
  assert (Apr0 : 0 < gt_a_rows_per_pass t) by (destruct (gt_a_rows_per_pass t); lia).
  assert (AprBm : gt_bm t = (gt_bm t / gt_a_rows_per_pass t) * gt_a_rows_per_pass t)
    by (exact (gt_divides _ _ Apr0 BmApr)).
  assert (Ag0 : 0 < gt_bk t / gt_akw t) by (destruct (gt_bk t / gt_akw t); lia).
  assert (Arp0 : 0 < gt_bm t / gt_a_rows_per_pass t) by (destruct (gt_bm t / gt_a_rows_per_pass t); lia).
  assert (AcMul : gt_bm t * gt_bk t = gt_a_count t * gt_threads t).
  { unfold gt_a_count; exact (gt_divides _ _ Nt0 AcMod). }
  assert (AcEq : gt_a_count t = (gt_bm t / gt_a_rows_per_pass t) * (gt_bk t / gt_akw t)).
  { apply (Nat.mul_cancel_r _ _ (gt_threads t)); [lia|].
    rewrite <- AcMul, AkwNt.
    rewrite AprBm at 1. rewrite AkwBk at 1. ring. }
  assert (Bw0 : 0 < gt_b_width t).
  { unfold gt_b_width; destruct (Nat.gcd (gt_threads t) (gt_bn t)) eqn:Hg; [|lia].
    apply Nat.gcd_eq_0_l in Hg; lia. }
  assert (BwNt : gt_threads t = gt_b_rows_per_pass t * gt_b_width t).
  { unfold gt_b_rows_per_pass; exact (gt_divides _ _ Bw0 NtBw). }
  assert (BwBn : gt_bn t = gt_b_strips t * gt_b_width t).
  { unfold gt_b_strips; exact (gt_divides _ _ Bw0 BnBw). }
  assert (Bq0 : 0 < gt_b_rows_per_pass t) by (destruct (gt_b_rows_per_pass t); lia).
  assert (Bu0 : 0 < gt_b_strips t) by (destruct (gt_b_strips t); lia).
  assert (BqBk : gt_bk t = (gt_bk t / gt_b_rows_per_pass t) * gt_b_rows_per_pass t)
    by (exact (gt_divides _ _ Bq0 BkBq)).
  assert (Bp0 : 0 < gt_bk t / gt_b_rows_per_pass t) by (destruct (gt_bk t / gt_b_rows_per_pass t); lia).
  assert (BcMul : gt_bn t * gt_bk t = gt_b_count t * gt_threads t).
  { unfold gt_b_count; exact (gt_divides _ _ Nt0 BcMod). }
  assert (BcEq : gt_b_count t = (gt_bk t / gt_b_rows_per_pass t) * gt_b_strips t).
  { apply (Nat.mul_cancel_r _ _ (gt_threads t)); [lia|].
    rewrite <- BcMul, BwNt, BwBn.
    rewrite BqBk at 1. ring. }
  constructor; assumption.
Qed.

(** Row-major thread staging coordinates matching [OrderedTileGemmPrinter.v]. *)
Definition ots_a_k (t : gt_tile) (tid q : nat) : nat :=
  (tid mod gt_akw t) + (q mod (gt_bk t / gt_akw t)) * gt_akw t.

Definition ots_a_row (t : gt_tile) (tid q : nat) : nat :=
  (tid / gt_akw t) + (q / (gt_bk t / gt_akw t)) * gt_a_rows_per_pass t.

Definition ots_a_shared (t : gt_tile) (tid q : nat) : nat :=
  ots_a_k t tid q * gt_a_pitch t + ots_a_row t tid q.

(** The thread's first [k] and column of [B], and those of its word [j]:
    column-inner row-major, K-inner transposed ([bt], #1750 S2). *)
Definition ots_bk0 (bt : bool) (t : gt_tile) (tid : nat) : nat :=
  if bt then tid mod gt_akw t else tid / gt_b_width t.
Definition ots_bc0 (bt : bool) (t : gt_tile) (tid : nat) : nat :=
  if bt then tid / gt_akw t else tid mod gt_b_width t.

Definition ots_b_k (bt : bool) (t : gt_tile) (tid j : nat) : nat :=
  ots_bk0 bt t tid + ots_b_koff bt t j.

Definition ots_b_col (bt : bool) (t : gt_tile) (tid j : nat) : nat :=
  ots_bc0 bt t tid + ots_b_coff bt t j.

Definition ots_b_shared (bt : bool) (t : gt_tile) (tid j : nat) : nat :=
  ots_b_k bt t tid j * ots_bp bt t + ots_b_col bt t tid j.

(** The tile fact a transposed [B] needs: its column passes divide [BN]. *)
Definition ots_bt_ok (bt : bool) (t : gt_tile) : Prop := bt = true -> gt_bn t mod ots_bt_cols t = 0.

(** Linear-index algebra of a staged word of [B]. *)
Lemma ots_b_lin_add : forall bt N Q k1 c1 k2 c2,
  ots_b_lin bt N Q k1 c1 + ots_b_lin bt N Q k2 c2 = ots_b_lin bt N Q (k1 + k2) (c1 + c2).
Proof. intros [|] N Q k1 c1 k2 c2; unfold ots_b_lin; ring. Qed.

Lemma ots_b_lin_kstep : forall bt t N Q m k c,
  m * ots_kstep bt t N + ots_b_lin bt N Q k c = ots_b_lin bt N Q (m * gt_bk t + k) c.
Proof. intros [|] t N Q m k c; unfold ots_b_lin, ots_kstep; ring. Qed.

Lemma ots_b_lin_kstep1 : forall bt t N Q k c,
  ots_kstep bt t N + ots_b_lin bt N Q k c = ots_b_lin bt N Q (gt_bk t + k) c.
Proof. intros [|] t N Q k c; unfold ots_b_lin, ots_kstep; ring. Qed.

Lemma ots_b_shared_split : forall bt t tid j,
  ots_bk0 bt t tid * ots_bp bt t + ots_bc0 bt t tid + (ots_b_koff bt t j * ots_bp bt t + ots_b_coff bt t j) =
  ots_b_shared bt t tid j.
Proof. intros; unfold ots_b_shared, ots_b_k, ots_b_col; ring. Qed.

Lemma ots_kstep_le : forall bt t N, 0 < N -> ots_kstep bt t N <= gt_bk t * N.
Proof. intros [|] t N Hn; unfold ots_kstep; nia. Qed.

Lemma ots_bp_range : forall bt t, gt_bn t <= ots_bp bt t <= gt_bn t + 4.
Proof. intros [|] t; unfold ots_bp; lia. Qed.

Lemma ots_b_scratch_eq : forall bt t, ots_b_scratch bt t = 2 * (gt_bk t * ots_bp bt t).
Proof. intros; unfold ots_b_scratch; ring. Qed.

(** ** Staging patterns (#1750)
    A staged operand window is fetched in one of two patterns. [W] threads
    take [W] consecutive words along the window's contiguous axis (the inner
    axis), the [R] rows of [W] threads step along the other axis (the outer
    axis), and word [q] of a thread is inner group [q mod G] of outer pass
    [q / G]. Row-major A is K-inner ([W = AKW], [G = BK / AKW], [R = APR]),
    row-major B is column-inner ([W = BW], [G = BN / BW], [R = BQ]); a
    transposed operand (#411) swaps its two axes. For every pattern whose
    sizes divide, the staged coordinates stay in the window, are injective,
    and cover it; the A and B coordinates above are two instances. *)
Definition ots_pat_inner (W G tid q : nat) : nat := tid mod W + (q mod G) * W.
Definition ots_pat_outer (W G R tid q : nat) : nat := tid / W + (q / G) * R.

Lemma ots_a_k_pattern : forall t tid q, ots_a_k t tid q = ots_pat_inner (gt_akw t) (gt_bk t / gt_akw t) tid q.
Proof. reflexivity. Qed.
Lemma ots_a_row_pattern : forall t tid q,
  ots_a_row t tid q = ots_pat_outer (gt_akw t) (gt_bk t / gt_akw t) (gt_a_rows_per_pass t) tid q.
Proof. reflexivity. Qed.
Lemma ots_b_col_pattern : forall t tid j, ots_b_col false t tid j = ots_pat_inner (gt_b_width t) (gt_b_strips t) tid j.
Proof. reflexivity. Qed.
Lemma ots_b_k_pattern : forall t tid j,
  ots_b_k false t tid j = ots_pat_outer (gt_b_width t) (gt_b_strips t) (gt_b_rows_per_pass t) tid j.
Proof. reflexivity. Qed.
Lemma ots_bt_k_pattern : forall t tid j, ots_b_k true t tid j = ots_pat_inner (gt_akw t) (ots_bt_groups t) tid j.
Proof. reflexivity. Qed.
Lemma ots_bt_col_pattern : forall t tid j,
  ots_b_col true t tid j = ots_pat_outer (gt_akw t) (ots_bt_groups t) (ots_bt_cols t) tid j.
Proof. reflexivity. Qed.

Section Pattern.
(** [R * W] threads, [C * G] words per thread; the window is [G * W] inner by [C * R] outer words. *)
Variables W G R C : nat.
Hypothesis W0 : 0 < W.
Hypothesis G0 : 0 < G.
Hypothesis R0 : 0 < R.

Lemma ots_pat_bounds : forall tid q, tid < R * W -> q < C * G ->
  ots_pat_inner W G tid q < G * W /\ ots_pat_outer W G R tid q < C * R.
Proof.
  intros tid q Tid Q; unfold ots_pat_inner, ots_pat_outer.
  assert (Tm : tid mod W < W) by (apply Nat.mod_upper_bound; lia).
  assert (Qm : q mod G < G) by (apply Nat.mod_upper_bound; lia).
  assert (Td : tid / W < R) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Qd : q / G < C) by (apply Nat.Div0.div_lt_upper_bound; lia).
  pose proof (gt_mixed _ _ _ _ Qm Tm); pose proof (gt_mixed _ _ _ _ Qd Td); lia.
Qed.

Lemma ots_pat_injective : forall tid1 tid2 q1 q2, tid1 < R * W -> tid2 < R * W ->
  ots_pat_inner W G tid1 q1 = ots_pat_inner W G tid2 q2 ->
  ots_pat_outer W G R tid1 q1 = ots_pat_outer W G R tid2 q2 ->
  tid1 = tid2 /\ q1 = q2.
Proof.
  intros tid1 tid2 q1 q2 T1 T2 Inner Outer; unfold ots_pat_inner, ots_pat_outer in *.
  assert (M1 : tid1 mod W < W) by (apply Nat.mod_upper_bound; lia).
  assert (M2 : tid2 mod W < W) by (apply Nat.mod_upper_bound; lia).
  assert (D1 : tid1 / W < R) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (D2 : tid2 / W < R) by (apply Nat.Div0.div_lt_upper_bound; lia).
  destruct (gt_rep W (q1 mod G) (tid1 mod W) (q2 mod G) (tid2 mod W) M1 M2 ltac:(lia)) as [Qm Tm].
  destruct (gt_rep R (q1 / G) (tid1 / W) (q2 / G) (tid2 / W) D1 D2 ltac:(lia)) as [Qd Td].
  pose proof (Nat.div_mod_eq tid1 W); pose proof (Nat.div_mod_eq tid2 W).
  pose proof (Nat.div_mod_eq q1 G); pose proof (Nat.div_mod_eq q2 G).
  split; lia.
Qed.

Lemma ots_pat_cover : forall i o, i < G * W -> o < C * R ->
  exists tid q, tid < R * W /\ q < C * G /\ ots_pat_inner W G tid q = i /\ ots_pat_outer W G R tid q = o.
Proof.
  intros i o I O.
  assert (Im : i mod W < W) by (apply Nat.mod_upper_bound; lia).
  assert (Id : i / W < G) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Om : o mod R < R) by (apply Nat.mod_upper_bound; lia).
  assert (Od : o / R < C) by (apply Nat.Div0.div_lt_upper_bound; lia).
  exists ((o mod R) * W + i mod W), ((o / R) * G + i / W).
  destruct (gt_radix W (o mod R) (i mod W) Im) as [Td Tm].
  destruct (gt_radix G (o / R) (i / W) Id) as [Qd Qm].
  unfold ots_pat_inner, ots_pat_outer; rewrite Td, Tm, Qd, Qm.
  pose proof (Nat.div_mod_eq i W); pose proof (Nat.div_mod_eq o R).
  split; [exact (gt_mixed _ _ _ _ Om Im) | split; [exact (gt_mixed _ _ _ _ Od Id) | split; lia]].
Qed.
End Pattern.

(** ** 1. Bounds *)

(** The A pattern: [NT = APR * AKW] threads, [ACOUNT = (BM / APR) * (BK / AKW)] words. *)
Ltac ots_a_pattern s t limit Valid Print :=
  destruct (ots_staging_geometry_of_valid s t limit Valid Print) as
    [G _ _ Akw0 AkwNt AkwBk Apr0 AprBm Ag0 Arp0 AcEq _ _ _ _ _ _ _ _ _ _].
Ltac ots_b_pattern s t limit Valid Print :=
  destruct (ots_staging_geometry_of_valid s t limit Valid Print) as
    [G _ _ _ _ _ _ _ _ _ _ _ Bw0 BwNt BwBn Bq0 Bu0 BqBk Bp0 BcEq _].

Theorem ots_a_bounds : forall s t limit tid q,
  gt_validb s t = true -> gt_print_tileb limit t = true ->
  tid < gt_threads t -> q < gt_a_count t ->
  ots_a_k t tid q < gt_bk t /\
  ots_a_row t tid q < gt_bm t /\
  ots_a_shared t tid q < gt_bk t * gt_a_pitch t.
Proof.
  intros s t limit tid q Valid Print Htid Hq; ots_a_pattern s t limit Valid Print.
  edestruct (ots_pat_bounds (gt_akw t) (gt_bk t / gt_akw t) (gt_a_rows_per_pass t) (gt_bm t / gt_a_rows_per_pass t)
    Akw0 Ag0 Apr0 tid q) as [Hk Hrow]; [lia | lia |].
  rewrite <- ots_a_k_pattern in Hk; rewrite <- ots_a_row_pattern in Hrow.
  assert (Hk' : ots_a_k t tid q < gt_bk t) by lia; clear Hk; rename Hk' into Hk.
  assert (Hrow' : ots_a_row t tid q < gt_bm t) by lia; clear Hrow; rename Hrow' into Hrow.
  assert (Hrow_pitch : ots_a_row t tid q < gt_a_pitch t) by (unfold gt_a_pitch, gt_apad; lia).
  split; [exact Hk|split; [exact Hrow|]].
  unfold ots_a_shared; exact (gt_mixed _ _ _ _ Hk Hrow_pitch).
Qed.

(** The transposed pattern: [NT = (NT / AKW) * AKW] threads, [BCOUNT = (BN / (NT / AKW)) * (BK / AKW)] words. *)
Lemma ots_bt_pattern_facts : forall s t limit,
  gt_validb s t = true -> gt_print_tileb limit t = true -> gt_bn t mod ots_bt_cols t = 0 ->
  0 < gt_akw t /\ 0 < ots_bt_groups t /\ 0 < ots_bt_cols t /\
  gt_threads t = ots_bt_cols t * gt_akw t /\ gt_bk t = ots_bt_groups t * gt_akw t /\
  gt_bn t = (gt_bn t / ots_bt_cols t) * ots_bt_cols t /\
  gt_b_count t = (gt_bn t / ots_bt_cols t) * ots_bt_groups t.
Proof.
  intros s t limit Valid Print Div.
  destruct (ots_staging_geometry_of_valid s t limit Valid Print) as
    [G _ _ Akw0 AkwNt AkwBk Apr0 _ Ag0 _ _ _ _ _ _ _ _ _ _ _ BcMul].
  pose proof (osg_threads_lo _ _ (ots_staging_geometry_of_valid s t limit Valid Print)) as Lo.
  unfold ots_bt_groups, ots_bt_cols in *; unfold gt_a_rows_per_pass in AkwNt, Apr0.
  assert (Cols : gt_bn t = (gt_bn t / (gt_threads t / gt_akw t)) * (gt_threads t / gt_akw t))
    by (exact (gt_divides _ _ Apr0 Div)).
  set (R := gt_threads t / gt_akw t) in *; set (Gk := gt_bk t / gt_akw t) in *; set (C := gt_bn t / R) in *.
  repeat split; try assumption.
  apply (Nat.mul_cancel_r _ _ (gt_threads t)); [lia|].
  rewrite <- BcMul, Cols, AkwBk, AkwNt; ring.
Qed.

Theorem ots_b_bounds : forall bt s t limit tid j,
  gt_validb s t = true -> gt_print_tileb limit t = true -> ots_bt_ok bt t ->
  tid < gt_threads t -> j < gt_b_count t ->
  ots_b_k bt t tid j < gt_bk t /\
  ots_b_col bt t tid j < gt_bn t /\
  ots_b_shared bt t tid j < gt_bk t * ots_bp bt t.
Proof.
  intros bt s t limit tid j Valid Print Bt Htid Hj.
  assert (Hk_col : ots_b_k bt t tid j < gt_bk t /\ ots_b_col bt t tid j < gt_bn t).
  { destruct bt.
    - destruct (ots_bt_pattern_facts s t limit Valid Print (Bt eq_refl)) as [W0 [G0 [R0 [Nt [Bk [Bn Bc]]]]]].
      edestruct (ots_pat_bounds (gt_akw t) (ots_bt_groups t) (ots_bt_cols t) (gt_bn t / ots_bt_cols t)
        W0 G0 R0 tid j) as [Hk Hcol]; [lia | lia |].
      rewrite <- ots_bt_k_pattern in Hk; rewrite <- ots_bt_col_pattern in Hcol; lia.
    - ots_b_pattern s t limit Valid Print.
      edestruct (ots_pat_bounds (gt_b_width t) (gt_b_strips t) (gt_b_rows_per_pass t) (gt_bk t / gt_b_rows_per_pass t)
        Bw0 Bu0 Bq0 tid j) as [Hcol Hk]; [lia | lia |].
      rewrite <- ots_b_col_pattern in Hcol; rewrite <- ots_b_k_pattern in Hk; lia. }
  destruct Hk_col as [Hk Hcol].
  assert (Hcol_p : ots_b_col bt t tid j < ots_bp bt t) by (unfold ots_bp; destruct bt; lia).
  split; [exact Hk|split; [exact Hcol|]].
  unfold ots_b_shared; exact (gt_mixed _ _ _ _ Hk Hcol_p).
Qed.

Lemma ots_b_koff_0 : forall bt t, ots_b_koff bt t 0 = 0.
Proof. intros [|] t; unfold ots_b_koff, ots_b_row; [rewrite Nat.Div0.mod_0_l | rewrite Nat.Div0.div_0_l]; lia. Qed.
Lemma ots_b_coff_0 : forall bt t, ots_b_coff bt t 0 = 0.
Proof. intros [|] t; unfold ots_b_coff, ots_b_strip; [rewrite Nat.Div0.div_0_l | rewrite Nat.Div0.mod_0_l]; lia. Qed.

(** The thread's first staged [k] and column of [B]. *)
Theorem ots_b0_bounds : forall bt s t limit tid,
  gt_validb s t = true -> gt_print_tileb limit t = true -> ots_bt_ok bt t -> tid < gt_threads t ->
  ots_bk0 bt t tid < gt_bk t /\ ots_bc0 bt t tid < gt_bn t.
Proof.
  intros bt s t limit tid Valid Print Bt Htid.
  destruct (ots_staging_geometry_of_valid s t limit Valid Print) as
    [_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Bu0 _ Bp0 BcEq _].
  assert (C : 0 < gt_b_count t) by (rewrite BcEq; apply Nat.mul_pos_pos; assumption).
  destruct (ots_b_bounds bt s t limit tid 0 Valid Print Bt Htid C) as [K [Col _]].
  unfold ots_b_k, ots_b_col in K, Col; rewrite ots_b_koff_0 in K; rewrite ots_b_coff_0 in Col; lia.
Qed.

(** ** 2. Injectivity *)

Theorem ots_a_shared_injective : forall s t limit tid1 tid2 q1 q2,
  gt_validb s t = true -> gt_print_tileb limit t = true ->
  tid1 < gt_threads t -> tid2 < gt_threads t ->
  q1 < gt_a_count t -> q2 < gt_a_count t ->
  ots_a_shared t tid1 q1 = ots_a_shared t tid2 q2 ->
  tid1 = tid2 /\ q1 = q2.
Proof.
  intros s t limit tid1 tid2 q1 q2 Valid Print Htid1 Htid2 Hq1 Hq2 Hsame.
  destruct (ots_a_bounds s t limit tid1 q1 Valid Print Htid1 Hq1) as [_ [Hrow1 _]].
  destruct (ots_a_bounds s t limit tid2 q2 Valid Print Htid2 Hq2) as [_ [Hrow2 _]].
  ots_a_pattern s t limit Valid Print.
  assert (Hp1 : ots_a_row t tid1 q1 < gt_a_pitch t) by (unfold gt_a_pitch, gt_apad; lia).
  assert (Hp2 : ots_a_row t tid2 q2 < gt_a_pitch t) by (unfold gt_a_pitch, gt_apad; lia).
  unfold ots_a_shared in Hsame.
  destruct (gt_rep (gt_a_pitch t) _ _ _ _ Hp1 Hp2 Hsame) as [Hk Hrow].
  rewrite !ots_a_k_pattern in Hk; rewrite !ots_a_row_pattern in Hrow.
  eapply (ots_pat_injective (gt_akw t) (gt_bk t / gt_akw t) (gt_a_rows_per_pass t) Akw0 Ag0 Apr0); [lia | lia | exact Hk | exact Hrow].
Qed.

Theorem ots_b_shared_injective : forall bt s t limit tid1 tid2 j1 j2,
  gt_validb s t = true -> gt_print_tileb limit t = true -> ots_bt_ok bt t ->
  tid1 < gt_threads t -> tid2 < gt_threads t ->
  j1 < gt_b_count t -> j2 < gt_b_count t ->
  ots_b_shared bt t tid1 j1 = ots_b_shared bt t tid2 j2 ->
  tid1 = tid2 /\ j1 = j2.
Proof.
  intros bt s t limit tid1 tid2 j1 j2 Valid Print Bt Htid1 Htid2 Hj1 Hj2 Hsame.
  destruct (ots_b_bounds bt s t limit tid1 j1 Valid Print Bt Htid1 Hj1) as [_ [Hcol1 _]].
  destruct (ots_b_bounds bt s t limit tid2 j2 Valid Print Bt Htid2 Hj2) as [_ [Hcol2 _]].
  assert (Hp1 : ots_b_col bt t tid1 j1 < ots_bp bt t) by (unfold ots_bp; destruct bt; lia).
  assert (Hp2 : ots_b_col bt t tid2 j2 < ots_bp bt t) by (unfold ots_bp; destruct bt; lia).
  unfold ots_b_shared in Hsame.
  destruct (gt_rep (ots_bp bt t) _ _ _ _ Hp1 Hp2 Hsame) as [Hk Hcol].
  destruct bt.
  - destruct (ots_bt_pattern_facts s t limit Valid Print (Bt eq_refl)) as [W0 [G0 [R0 [Nt _]]]].
    rewrite !ots_bt_k_pattern in Hk; rewrite !ots_bt_col_pattern in Hcol.
    eapply (ots_pat_injective (gt_akw t) (ots_bt_groups t) (ots_bt_cols t) W0 G0 R0); [lia | lia | exact Hk | exact Hcol].
  - ots_b_pattern s t limit Valid Print.
    rewrite !ots_b_k_pattern in Hk; rewrite !ots_b_col_pattern in Hcol.
    eapply (ots_pat_injective (gt_b_width t) (gt_b_strips t) (gt_b_rows_per_pass t) Bw0 Bu0 Bq0); [lia | lia | exact Hcol | exact Hk].
Qed.

(** ** 3. Coverage *)

Theorem ots_a_shared_cover : forall s t limit k rho,
  gt_validb s t = true -> gt_print_tileb limit t = true ->
  k < gt_bk t -> rho < gt_bm t ->
  exists tid q,
    tid < gt_threads t /\ q < gt_a_count t /\
    ots_a_k t tid q = k /\
    ots_a_row t tid q = rho /\
    ots_a_shared t tid q = k * gt_a_pitch t + rho.
Proof.
  intros s t limit k rho Valid Print Hk Hrho; ots_a_pattern s t limit Valid Print.
  edestruct (ots_pat_cover (gt_akw t) (gt_bk t / gt_akw t) (gt_a_rows_per_pass t) (gt_bm t / gt_a_rows_per_pass t)
    Akw0 Ag0 Apr0 k rho) as [tid [q [Htid [Hq [Hek Herow]]]]]; [lia | lia |].
  rewrite <- ots_a_k_pattern in Hek; rewrite <- ots_a_row_pattern in Herow.
  exists tid, q; repeat split; try lia.
  unfold ots_a_shared; rewrite Hek, Herow; reflexivity.
Qed.

Theorem ots_b_shared_cover : forall bt s t limit k gam,
  gt_validb s t = true -> gt_print_tileb limit t = true -> ots_bt_ok bt t ->
  k < gt_bk t -> gam < gt_bn t ->
  exists tid j,
    tid < gt_threads t /\ j < gt_b_count t /\
    ots_b_k bt t tid j = k /\
    ots_b_col bt t tid j = gam /\
    ots_b_shared bt t tid j = k * ots_bp bt t + gam.
Proof.
  intros bt s t limit k gam Valid Print Bt Hk Hgam.
  assert (E : exists tid j, tid < gt_threads t /\ j < gt_b_count t /\ ots_b_k bt t tid j = k /\ ots_b_col bt t tid j = gam).
  { destruct bt.
    - destruct (ots_bt_pattern_facts s t limit Valid Print (Bt eq_refl)) as [W0 [G0 [R0 [Nt [Bk [Bn Bc]]]]]].
      edestruct (ots_pat_cover (gt_akw t) (ots_bt_groups t) (ots_bt_cols t) (gt_bn t / ots_bt_cols t)
        W0 G0 R0 k gam) as [tid [j [Htid [Hj [Hek Hecol]]]]]; [lia | lia |].
      rewrite <- ots_bt_k_pattern in Hek; rewrite <- ots_bt_col_pattern in Hecol.
      exists tid, j; repeat split; lia.
    - ots_b_pattern s t limit Valid Print.
      edestruct (ots_pat_cover (gt_b_width t) (gt_b_strips t) (gt_b_rows_per_pass t) (gt_bk t / gt_b_rows_per_pass t)
        Bw0 Bu0 Bq0 gam k) as [tid [j [Htid [Hj [Hecol Hek]]]]]; [lia | lia |].
      rewrite <- ots_b_col_pattern in Hecol; rewrite <- ots_b_k_pattern in Hek.
      exists tid, j; repeat split; lia. }
  destruct E as [tid [j [Htid [Hj [Hek Hecol]]]]].
  exists tid, j; repeat split; try assumption.
  unfold ots_b_shared; rewrite Hek, Hecol; reflexivity.
Qed.

(** ** 4. Global index correspondence with [OrderedTileGemm.v] *)

Theorem ots_a_global_matches : forall s t A kact tile kt tid q,
  gt_operands s = gt_row_major ->
  kt * gt_bk t + ots_a_k t tid q < kact ->
  (gt_row_base s t tile + ots_a_row t tid q) * gt_pitch s + (kt * gt_bk t + ots_a_k t tid q) =
    gt_a_index s (gt_row_base s t tile + ots_a_row t tid q) (kt * gt_bk t + ots_a_k t tid q) /\
  A ((gt_row_base s t tile + ots_a_row t tid q) * gt_pitch s + (kt * gt_bk t + ots_a_k t tid q)) =
    gt_stage_a s t A kact tile kt (ots_a_k t tid q) (ots_a_row t tid q).
Proof.
  intros s t A kact tile kt tid q Hrm Hlt.
  assert (Hidx : (gt_row_base s t tile + ots_a_row t tid q) * gt_pitch s + (kt * gt_bk t + ots_a_k t tid q) =
                 gt_a_index s (gt_row_base s t tile + ots_a_row t tid q) (kt * gt_bk t + ots_a_k t tid q)).
  { unfold gt_a_index; rewrite Hrm; reflexivity. }
  split; [exact Hidx|].
  unfold gt_stage_a; rewrite <- Hidx.
  destruct (Nat.ltb_spec0 (kt * gt_bk t + ots_a_k t tid q) kact); [reflexivity|lia].
Qed.

Theorem ots_a_staged_word_matches : forall s t A kact tile kt tid q,
  gt_operands s = gt_row_major ->
  (if kt * gt_bk t + ots_a_k t tid q <? kact
   then A ((gt_row_base s t tile + ots_a_row t tid q) * gt_pitch s + (kt * gt_bk t + ots_a_k t tid q))
   else 0%Z) =
  gt_stage_a s t A kact tile kt (ots_a_k t tid q) (ots_a_row t tid q).
Proof.
  intros s t A kact tile kt tid q Hrm.
  unfold gt_stage_a, gt_a_index; rewrite Hrm; reflexivity.
Qed.

Theorem ots_b_global_matches : forall s t B kact tile kt tid j,
  gt_operands s = gt_row_major ->
  kt * gt_bk t + ots_b_k false t tid j < kact ->
  (kt * gt_bk t + ots_b_k false t tid j) * gt_columns s + (gt_col_base s t tile + ots_b_col false t tid j) =
    gt_b_index s (gt_row_base s t tile) (kt * gt_bk t + ots_b_k false t tid j) (gt_col_base s t tile + ots_b_col false t tid j) /\
  B ((kt * gt_bk t + ots_b_k false t tid j) * gt_columns s + (gt_col_base s t tile + ots_b_col false t tid j)) =
    gt_stage_b s t B kact tile kt (ots_b_k false t tid j) (ots_b_col false t tid j).
Proof.
  intros s t B kact tile kt tid j Hrm Hlt.
  assert (Hidx : (kt * gt_bk t + ots_b_k false t tid j) * gt_columns s + (gt_col_base s t tile + ots_b_col false t tid j) =
                 gt_b_index s (gt_row_base s t tile) (kt * gt_bk t + ots_b_k false t tid j) (gt_col_base s t tile + ots_b_col false t tid j)).
  { unfold gt_b_index, gt_b_inner; rewrite Hrm; reflexivity. }
  split; [exact Hidx|].
  unfold gt_stage_b; rewrite <- Hidx.
  destruct (Nat.ltb_spec0 (kt * gt_bk t + ots_b_k false t tid j) kact); [reflexivity|lia].
Qed.

Theorem ots_b_staged_word_matches : forall s t B kact tile kt tid j,
  gt_operands s = gt_row_major ->
  (if kt * gt_bk t + ots_b_k false t tid j <? kact
   then B ((kt * gt_bk t + ots_b_k false t tid j) * gt_columns s + (gt_col_base s t tile + ots_b_col false t tid j))
   else 0%Z) =
  gt_stage_b s t B kact tile kt (ots_b_k false t tid j) (ots_b_col false t tid j).
Proof.
  intros s t B kact tile kt tid j Hrm.
  unfold gt_stage_b, gt_b_index, gt_b_inner; rewrite Hrm; reflexivity.
Qed.

(** ** 5. Double-buffer slot disjointness *)

Theorem ots_slot_disjoint : forall stage p1 p2 o1 o2,
  0 < stage ->
  p1 < 2 -> p2 < 2 -> p1 <> p2 ->
  o1 < stage -> o2 < stage ->
  p1 * stage + o1 <> p2 * stage + o2 /\ p1 * stage + o1 < 2 * stage.
Proof.
  intros stage p1 p2 o1 o2 Hstage Hp1 Hp2 Hneq Ho1 Ho2.
  split; nia.
Qed.

Theorem ots_parity_flip : forall kt,
  kt mod 2 <> S kt mod 2 /\ 1 - kt mod 2 = S kt mod 2.
Proof.
  intros kt.
  pose proof (Nat.div_mod_eq kt 2) as Hdm.
  pose proof (Nat.mod_upper_bound kt 2 ltac:(lia)) as Hmod.
  assert (Hcase : kt mod 2 = 0 \/ kt mod 2 = 1) by lia.
  destruct Hcase as [H0 | H1].
  - assert (Hs : S kt mod 2 = 1).
    { symmetry; apply (Nat.mod_unique (S kt) 2 (kt / 2) 1); lia. }
    lia.
  - assert (Hs : S kt mod 2 = 0).
    { symmetry; apply (Nat.mod_unique (S kt) 2 (kt / 2 + 1) 0); lia. }
    lia.
Qed.
