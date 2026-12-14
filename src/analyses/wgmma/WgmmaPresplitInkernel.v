(** * The in-kernel pre-split form of the pre-split TF32 [wgmma] GEMM.
    emit/WgmmaPresplitGemmPrinter.v ([wpi_native_body]) prints the pre-split
    kernel without the pre-pass. Its producer warpgroup loads the caller's raw
    FP32 operand tiles by TMA, with the 128-byte swizzle, and splits each word
    [x] it finds at a position of a hi tile into [gt_split_hi x = rna(x)] at
    that position and [gt_split_lo x = rna(x - rna(x))] at the same position
    of the lo tile (an N-major operand is first copied transposed into its hi
    tile). The plan of the main loop is the pre-split kernel's
    (analyses/wgmma/WgmmaPresplitPlan.v: the same stages, tiles, descriptors
    and steps), so what has to be shown is that the images the converter
    leaves are the pre-split images: the images the TMA boxes of the
    pre-split kernel place from the workspaces the exact pre-split stages
    write. This file proves it, for every word:

    - [wpi_raw_box] is the raw box of one chunk: the element of row [row0 + r]
      and term [kk] of the chunk is the caller word [X (row0 + r) (32c + kk -
      pad)] when the row is active, the term is past the leading [pad] terms
      and before [K]; otherwise the TMA zero fill, [+0];
    - [wpi_image_a], [wpi_image_b] are the images after the split: plane [lo]
      of the word at a swizzled position is [wpi_split lo] of the raw element
      there;
    - [wpi_image_a_presplit], [wpi_image_b_presplit] (and the batched
      [wpi_bimage_b_presplit]): these are, at every address, the pre-split
      images [wpl_image_a], [wpl_image_b] over the words
      [presplit_words PresplitRows R K X'] that the exact pre-split stage
      writes from the operand [X'] whose row [r] is [X r]
      (spec/machine/PresplitStage.v): for a term below [K] both are the split
      of the caller word (NaN payloads, infinities, signed zeros and
      subnormals included: both are [gt_split_hi] and [gt_split_lo] of the
      same word); for a term in the K padding [K <= k < Kp], a leading pad
      term, or an inactive row or column, the pre-split word is [+0] and the
      split of the zero fill is [+0] ([sg_zero_split]);
    - [wpi_staged], [wpi_bstaged]: under the fast-path guard, the in-kernel
      images are staged images of the expanded instance at those words
      ([wpl_staged], [wpl_bstaged]).

    So a run of the in-kernel kernel is a run of the pre-split machine
    (spec/machine/WgmmaPresplitContraction.v) at [presplit_words] of the
    caller's operands, and the pre-split relation and its caller theorems
    apply to it. The operand of an in-kernel GEMM is read through the split
    shape's own index functions: [wpi_a_view gc K A] (row [r], term [k]:
    [A (gt_a_index gc r k)]) and [wpi_b_view gc K B] (row [b*N + c] of the
    stacked batches: [B (gt_b_index gc (b*RB) k c)]), each a row-major
    operand of pitch [K]. The second part of this file relates the split
    chain and the split budget of the GEMM over [A] and [B] to those of the
    row-major GEMM over the two views ([wpi_row_shape]), and composes the
    batched caller theorem of the pre-split GEMM
    (analyses/numerics/WgmmaPresplitCaller.v [wpc_boutputs_caller_lead] at
    [L = 0]) and its machine run theorem
    (numerics/output/WgmmaPresplitNativeRefinement.v [wps_caller_machine_at])
    into [wpi_caller_machine_at]: every word a run of the in-kernel machine
    publishes is the split chain of the caller's [A] and [B], or both are
    finite and within [wsg_output_budget] of it, the relation of the
    separate-pre-pass pipeline over the same caller.

    The TMA copies, the transposing copy, the conversion arithmetic, the
    fences and the barriers are printer details outside the proofs, as for
    the pre-split kernel; test/wgmma/check_wgmma_presplit_inkernel.py evaluates
    the printed conversion on the special words. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction WgmmaWideContraction PresplitTf32Gemm
  WgmmaPresplitContraction PresplitStage.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceIteration.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaWidePlan
  WgmmaPresplitWords WgmmaPresplitPlan.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics WgmmaSplitNumerics WgmmaPresplitNumerics WgmmaPresplitCaller.
Import ListNotations.
Open Scope nat_scope.

(** ** The raw boxes and the split images *)
Definition wpi_split (lo:bool) (w:Z) : Z := if lo then gt_split_lo w else gt_split_hi w.
Lemma wpi_split_zero : forall lo,wpi_split lo 0%Z=0%Z.
Proof. intros [|];unfold wpi_split;destruct sg_zero_split as [Zh Zl];assumption. Qed.

(** Element [(r, kk)] of the raw box of chunk [c] over rows [row0 ..]: the caller word of row [row0 + r] and
    term [32c + kk - pad], or the zero fill. *)
Definition wpi_raw_box (X:nat->nat->Z) (rows K pad row0 c r kk:nat) : Z :=
  let k:=32*c+kk in
  if Nat.ltb (row0+r) rows && Nat.leb pad k && Nat.ltb (k-pad) K then X (row0+r) (k-pad) else 0%Z.
(** The A image of step [st] after the split: the hi and lo tiles of its stage hold [wpi_split] of the raw A
    element at the same swizzled position ([wpl_image_a], with the split raw box in place of the workspace box). *)
Definition wpi_image_a (X:nat->nat->Z) K pad s grid (base:Z) tile st (address:Z) : Z :=
  let o:=((address-wpl_stage_base base (wpl_stage s grid tile st))/4)%Z in
  if (0<=?o)%Z && (o<?8192)%Z then
    let u:=Z.to_nat (wgg_swizzle_word (o mod 4096)) in
    wpi_split (Z.eqb (o/4096) 1)
      (wpi_raw_box X (wg_rows s) K pad (128*(ww_row_tile s tile/2)) (st/wpl_chunk_steps) (u/32) (u mod 32))
  else 0%Z.
Definition wpi_image_b (X:nat->nat->Z) K pad s grid (base:Z) tile st (address:Z) : Z :=
  let o:=((address-wpl_stage_base base (wpl_stage s grid tile st)-wpl_b_offset)/4)%Z in
  if (0<=?o)%Z && (o<?10240)%Z then
    let u:=Z.to_nat (wgg_swizzle_word (o mod 5120)) in
    wpi_split (Z.eqb (o/5120) 1)
      (wpi_raw_box X (wg_cols s) K pad (wg_tile_col s tile) (st/wpl_chunk_steps) (u/32) (u mod 32))
  else 0%Z.
(** A batched B: the raw box of the block tile's batch [b] reads rows [b*N + col] of the stacked operand. *)
Definition wpi_bimage_b gs (X:nat->nat->Z) K pad s grid (base:Z) tile st (address:Z) : Z :=
  if Nat.ltb (wpl_batch gs s tile) (gps_batches gs)
  then wpi_image_b (fun c k=>X (wpl_batch gs s tile*gps_columns gs+c) k) K pad s grid base tile st address else 0%Z.

(** The row-major operand of [R] rows of [K] terms whose row [r] is [X r]. *)
Definition wpi_flat (X:nat->nat->Z) (K:nat) : nat->Z := fun i=>X (i/K) (i mod K).
Lemma wpi_flat_operand : forall X R K r k,k<K -> presplit_operand PresplitRows R K (wpi_flat X K) r k=X r k.
Proof.
  intros X R K r k Kk;unfold presplit_operand,wpi_flat.
  destruct (gpc_row_index K r ltac:(lia) k Kk) as [D M];rewrite D,M;reflexivity.
Qed.

(** ** Every word of a split box is the pre-split box word *)
Lemma wpi_box_presplit : forall (X:nat->nat->Z) R K (W:nat->Z) (Kp LO:nat) rows pad row0 c lo r kk,
  Kp=presplit_pitch K -> LO=R*Kp -> rows<=R -> 0<K ->
  (forall i,i<2*(R*presplit_pitch K) -> W i=presplit_words PresplitRows R K (wpi_flat X K) i) ->
  wpi_split lo (wpi_raw_box X rows K pad row0 c r kk)=
  (let k:=32*c+kk in
   if Nat.ltb (row0+r) rows && Nat.leb pad k && Nat.ltb (k-pad) Kp
   then W ((if lo then LO else 0)+((row0+r)*Kp+(k-pad))) else 0%Z).
Proof.
  intros X R K W Kp LO rows pad row0 c lo r kk Pitch Lo Rows Kpos Written;cbv zeta.
  destruct (presplit_pitch_bound K) as [Ge _].
  unfold wpi_raw_box;cbv zeta.
  destruct (Nat.ltb (row0+r) rows) eqn:Row;cbn [andb];[|apply wpi_split_zero].
  destruct (Nat.leb pad (32*c+kk)) eqn:Pad;cbn [andb];[|apply wpi_split_zero].
  apply Nat.ltb_lt in Row.
  set (k:=32*c+kk-pad).
  destruct (Nat.ltb k K) eqn:InK.
  - apply Nat.ltb_lt in InK.
    assert (InKp:Nat.ltb k Kp=true) by (apply Nat.ltb_lt;lia);rewrite InKp.
    subst Kp LO;destruct lo;cbn [wpi_split].
    + rewrite Written by nia.
      rewrite presplit_words_lo by lia.
      rewrite wpi_flat_operand by exact InK;reflexivity.
    + rewrite Nat.add_0_l,Written by nia.
      rewrite presplit_words_hi by lia.
      rewrite wpi_flat_operand by exact InK;reflexivity.
  - apply Nat.ltb_ge in InK.
    rewrite wpi_split_zero.
    destruct (Nat.ltb k Kp) eqn:InKp;[|reflexivity].
    apply Nat.ltb_lt in InKp;subst Kp LO.
    destruct (presplit_words_pad PresplitRows R K (wpi_flat X K) (row0+r) k ltac:(lia) InK InKp) as [Hi Lo].
    destruct lo;[rewrite Written by nia;symmetry;exact Lo|rewrite Nat.add_0_l,Written by nia;symmetry;exact Hi].
Qed.

(** The A image after the split is the pre-split A image over the words the exact stage writes, at every
    address: hi plane [rna(x)], lo plane [rna(x - rna(x))], [+0] in the K padding, in the leading pad terms and
    in the inactive rows. *)
Theorem wpi_image_a_presplit : forall gs (X:nat->nat->Z) R K (W:nat->Z) pad s grid base tile st address,
  gps_pitch gs=presplit_pitch K -> gps_a_lo gs=R*presplit_pitch K -> wg_rows s<=R -> 0<K ->
  (forall i,i<2*(R*presplit_pitch K) -> W i=presplit_words PresplitRows R K (wpi_flat X K) i) ->
  wpi_image_a X K pad s grid base tile st address=wpl_image_a gs W pad s grid base tile st address.
Proof.
  intros gs X R K W pad s grid base tile st address Pitch Lo Rows Kpos Written.
  unfold wpi_image_a,wpl_image_a.
  destruct (_ && _)%Z;[|reflexivity].
  rewrite (wpi_box_presplit X R K W (gps_pitch gs) (gps_a_lo gs) _ _ _ _ _ _ _ Pitch ltac:(rewrite Lo,Pitch;reflexivity) Rows Kpos Written).
  unfold wpl_box_a,gps_a_index;cbv zeta.
  destruct (_ && _ && _);[|reflexivity].
  destruct (Z.eqb _ 1);reflexivity.
Qed.
Theorem wpi_image_b_presplit : forall gs (X:nat->nat->Z) R K (W:nat->Z) pad s grid base tile st address,
  gps_pitch gs=presplit_pitch K -> gps_b_lo gs=R*presplit_pitch K -> wg_cols s<=R -> 0<K ->
  (forall i,i<2*(R*presplit_pitch K) -> W i=presplit_words PresplitRows R K (wpi_flat X K) i) ->
  wpi_image_b X K pad s grid base tile st address=wpl_image_b gs W pad s grid base tile st address.
Proof.
  intros gs X R K W pad s grid base tile st address Pitch Lo Cols Kpos Written.
  unfold wpi_image_b,wpl_image_b.
  destruct (_ && _)%Z;[|reflexivity].
  rewrite (wpi_box_presplit X R K W (gps_pitch gs) (gps_b_lo gs) _ _ _ _ _ _ _ Pitch ltac:(rewrite Lo,Pitch;reflexivity) Cols Kpos Written).
  unfold wpl_box_b,gps_b_index;cbv zeta.
  destruct (_ && _ && _);[|reflexivity].
  destruct (Z.eqb _ 1);reflexivity.
Qed.

(** The batched B image: batch [b]'s words of the stacked workspace are the workspace of batch [b]'s rows. *)
Theorem wpi_bimage_b_presplit : forall gs (X:nat->nat->Z) K pad s grid base tile st address,
  gps_pitch gs=presplit_pitch K -> gps_b_lo gs=gps_batches gs*gps_columns gs*presplit_pitch K ->
  wpl_batch gs s tile*gps_batch_stride gs=wpl_batch gs s tile*(gps_columns gs*presplit_pitch K) ->
  wg_cols s=gps_columns gs -> 0<K ->
  wpi_bimage_b gs X K pad s grid base tile st address=
  wpl_bimage_b gs (presplit_words PresplitRows (gps_batches gs*gps_columns gs) K (wpi_flat X K)) pad s grid base tile st address.
Proof.
  intros gs X K pad s grid base tile st address Pitch Lo Stride Cols Kpos.
  unfold wpi_bimage_b,wpl_bimage_b.
  destruct (Nat.ltb (wpl_batch gs s tile) (gps_batches gs)) eqn:Bt;[|reflexivity].
  apply Nat.ltb_lt in Bt.
  set (b:=wpl_batch gs s tile) in *;set (N:=gps_columns gs) in *;set (Kp:=presplit_pitch K) in *.
  unfold wpi_image_b,wpl_image_b.
  destruct (_ && _)%Z;[|reflexivity].
  set (u:=Z.to_nat _).
  set (lo:=Z.eqb _ 1).
  destruct (presplit_pitch_bound K) as [Ge _].
  unfold wpi_raw_box,wpl_box_b,gps_b_index;cbv zeta.
  rewrite Cols.
  destruct (Nat.ltb (wg_tile_col s tile+u/32) N) eqn:Col;cbn [andb];[|apply wpi_split_zero].
  destruct (Nat.leb pad (32*(st/wpl_chunk_steps)+u mod 32)) eqn:Pad;cbn [andb];[|apply wpi_split_zero].
  apply Nat.ltb_lt in Col.
  set (k:=32*(st/wpl_chunk_steps)+u mod 32-pad).
  set (n:=wg_tile_col s tile+u/32) in *.
  assert (Row:b*N+n<gps_batches gs*N) by nia.
  rewrite Pitch;fold Kp.
  destruct (Nat.ltb k K) eqn:InK.
  - apply Nat.ltb_lt in InK.
    assert (InKp:Nat.ltb k Kp=true) by (apply Nat.ltb_lt;lia);rewrite InKp.
    rewrite Stride,Lo;fold N Kp.
    destruct lo;cbn [wpi_split].
    + replace (b*(N*Kp)+(gps_batches gs*N*Kp+(n*Kp+k))) with (gps_batches gs*N*Kp+((b*N+n)*Kp+k)) by nia.
      replace (gps_batches gs*N*Kp) with (gps_batches gs*N*presplit_pitch K) by reflexivity.
      rewrite presplit_words_lo by lia.
      rewrite wpi_flat_operand by exact InK;reflexivity.
    + replace (b*(N*Kp)+(0+(n*Kp+k))) with ((b*N+n)*Kp+k) by nia.
      rewrite presplit_words_hi by lia.
      rewrite wpi_flat_operand by exact InK;reflexivity.
  - apply Nat.ltb_ge in InK.
    rewrite wpi_split_zero.
    destruct (Nat.ltb k Kp) eqn:InKp;[|reflexivity].
    apply Nat.ltb_lt in InKp.
    destruct (presplit_words_pad PresplitRows (gps_batches gs*N) K (wpi_flat X K) (b*N+n) k Row InK InKp) as [Hi Lo'].
    rewrite Stride,Lo;fold N Kp.
    destruct lo.
    + replace (b*(N*Kp)+(gps_batches gs*N*Kp+(n*Kp+k))) with (gps_batches gs*N*presplit_pitch K+((b*N+n)*presplit_pitch K+k))
        by (unfold Kp;nia).
      symmetry;exact Lo'.
    + replace (b*(N*Kp)+(0+(n*Kp+k))) with ((b*N+n)*presplit_pitch K+k) by (unfold Kp;nia).
      symmetry;exact Hi.
Qed.

(** The words the exact stage writes from valid words are valid. *)
Lemma wpi_split_valid : forall lo w,floating_raw_valid Binary32 w -> floating_raw_valid Binary32 (wpi_split lo w).
Proof.
  intros [|] w V;unfold wpi_split,gt_split_lo,gt_split_hi;apply tf32_rna_word_valid;[apply gm_binary_word_valid|exact V].
Qed.
Lemma wpi_words_valid : forall R K (X:nat->nat->Z),(forall r k,floating_raw_valid Binary32 (X r k)) ->
  tc_words_valid (presplit_words PresplitRows R K (wpi_flat X K)).
Proof.
  intros R K X V i;unfold presplit_words;cbv zeta.
  assert (Z0:floating_raw_valid Binary32 0%Z) by (unfold floating_raw_valid;cbn;lia).
  set (w:=if Nat.ltb _ K then _ else 0%Z).
  assert (Vw:floating_raw_valid Binary32 w) by (unfold w;destruct (Nat.ltb _ K);[apply V|exact Z0]).
  destruct (Nat.leb _ i);[exact (wpi_split_valid true w Vw)|exact (wpi_split_valid false w Vw)].
Qed.

(** ** The fast path of the in-kernel form
    The kernel's block-uniform fast-path condition: the pre-split one ([wpl_fast]: every box starts on 16
    bytes), and for a split-K A ([ab], L1 #6, whose raw box reads one slice of a row by its K coordinate) also
    [kact mod 32 = 0] (no leading pad terms, so a box never reads across a slice) and every row active (the
    raw A map has the rows of a slice, so no row of a box is zero-filled). A stronger fast-path condition
    only sends more tiles to the fallback; the machine is stated for any [fast]
    (spec/machine/WgmmaPresplitContraction.v). *)
Definition wpi_fast (ab:bool) (kact rows rows_cap:nat) : bool :=
  wpl_fast kact && (if ab then Nat.eqb (kact mod 32) 0 && Nat.eqb rows rows_cap else true).
Lemma wpi_fast_pre : forall ab kact rows rows_cap,wpi_fast ab kact rows rows_cap=true -> wpl_fast kact=true.
Proof. intros ab kact rows rows_cap F;unfold wpi_fast in F;apply Bool.andb_true_iff in F as [F _];exact F. Qed.
Lemma wpi_guard_weaken : forall fast kact s xa xb tile,(fast=true -> wpl_fast kact=true) ->
  wpm_guardb fast s xa xb tile=true -> wpm_guardb (wpl_fast kact) s xa xb tile=true.
Proof.
  intros fast kact s xa xb tile Weaker G;unfold wpm_guardb in *;repeat rewrite Bool.andb_true_iff in *.
  destruct G as [[F X] T];rewrite (Weaker F);auto.
Qed.

(** ** Staging: the in-kernel images are staged images of the pre-split instance *)
Lemma wpi_staged_ext : forall s plan xa xb tile image_a image_b image_a' image_b',
  (forall st address,image_a' st address=image_a st address) ->
  (forall st address,image_b' st address=image_b st address) ->
  wg_staged s plan xa xb tile image_a image_b -> wg_staged s plan xa xb tile image_a' image_b'.
Proof.
  intros s plan xa xb tile ia ib ia' ib' Ea Eb Staged st St.
  destruct (Staged st St) as [Sa Sb];split;[intros m k M K;rewrite Ea;exact (Sa m k M K)|intros n k N K;rewrite Eb;exact (Sb n k N K)].
Qed.

(** Under the fast-path guard, the in-kernel images of an unbatched GEMM whose operands are the rows [XA r]
    ([R] rows) and [XB c] ([N] columns) of [K] terms are staged images of the expanded instance at the words
    the exact pre-split stages write from them. *)
Theorem wpi_staged : forall gs (XA XB:nat->nat->Z) R K rows kact grid base tile,
  let s:=wpl_shape gs rows kact in let pad:=wgg_pad kact in
  let WA:=presplit_words PresplitRows R K (wpi_flat XA K) in
  let WB:=presplit_words PresplitRows (gps_columns gs) K (wpi_flat XB K) in
  gps_pitch gs=presplit_pitch K -> gps_a_lo gs=R*presplit_pitch K -> gps_b_lo gs=gps_columns gs*presplit_pitch K ->
  rows<=R -> 0<K -> kact<=K ->
  (forall r k,floating_raw_valid Binary32 (XA r k)) -> (forall r k,floating_raw_valid Binary32 (XB r k)) ->
  (0<=base)%Z -> (base mod 1024=0)%Z ->
  wpm_guardb (wpl_fast kact) s (wps_xa gs WA pad) (wps_xb gs WB pad) tile=true ->
  wg_staged (wsp_shape s) (wpl_plan s grid base) (wx_a s (wps_xa gs WA pad)) (wx_b s (wps_xb gs WB pad)) tile
    (wpi_image_a XA K pad s grid base tile) (wpi_image_b XB K pad s grid base tile).
Proof.
  intros gs XA XB R K rows kact grid base tile s pad WA WB Pitch ALo BLo Rows Kpos Kact VA VB B0 B1024 Guard.
  destruct (presplit_pitch_bound K) as [Ge _].
  apply (wpi_staged_ext _ _ _ _ _ (wpl_image_a gs WA pad s grid base tile) (wpl_image_b gs WB pad s grid base tile)).
  - intros st address;apply (wpi_image_a_presplit gs XA R K WA);try assumption;intros i _;reflexivity.
  - intros st address;apply (wpi_image_b_presplit gs XB (gps_columns gs) K WB);try assumption;[reflexivity|intros i _;reflexivity].
  - apply wpl_staged;try assumption.
    + rewrite Pitch;lia.
    + exact (wpi_words_valid R K XA VA).
    + exact (wpi_words_valid (gps_columns gs) K XB VB).
Qed.
