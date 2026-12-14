(** * Split-K slices of the batched pre-split GEMM (L1 #6).

    The A100 split-K pipeline of L1 #6 (bench/problems/kernelbench_large_k_matmul/split.py, #425, with the
    split-TF32 body, #444) splits the [K] terms of C = A B (A row-major [M, K], B row-major [K, N]) into [S]
    slices of [Ks] terms. Its partial stage writes row [r = q*M + i] of P [S*M, N]: the split chain over slice
    [q] of row [i], the chain [gt_chain gc] of a split shape [gc] that reads A batched,
    [A[(r/M)*Ks + (r mod M)*K + k]], and B batched, [B[(r/M)*(N*Ks) + k*N + c]] ([wsk_operands]). The exact reduce
    then adds the slices in order.

    The h100@v0 pipeline (bench/problems/kernelbench_split_tf32/presplit_splitk.py) computes the partials with
    the batched pre-split GEMM of L1 #3 over [S] batches of [M] rows: an exact stage splits A into W_A by the
    layout [PresplitRows] over the reindexed operand [wsk_a_view] (row [q*M + i], term [k] is
    [A[i*K + q*Ks + k]]: presplit.py layout [ak]), another splits B into W_B by [PresplitBatchColumns N] (each
    slice of B, [Ks x N], is a batch: presplit.py [bnn]).

    This file shows that the pre-split relation of that GEMM is the slice relation of the A100 partial stage:
    - over those workspaces the batched pre-split chain [gps_bchain] at row [q*M + i] is the A100 partial's own
      chain [gt_chain gc A B] ([wsk_bchain_presplit]), which is the split chain over the K sub-range
      [q*Ks, q*Ks + Ks) of A's row [i] and B's column [c] ([wsk_slice_terms]);
    - the pre-split budget [wx_output_budget] at that output is the split budget [wsg_output_budget] of [gc]
      over the caller's A and B ([wsk_budget]);
    - so every word a batched pre-split run publishes is the slice's chain, or both are finite and within that
      budget ([wsk_outputs_caller]).

    The proofs reuse the batched lemmas of analyses/numerics/WgmmaPresplitCaller.v through the unbatched-A shape
    [wsk_rows_shape]: the pre-split GEMM sees the reindexed A as a row-major operand of pitch [Ks]. No premise
    on the device is involved here. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction PresplitTf32Gemm PresplitStage.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaTf32Output WgmmaGemmPlan WgmmaSplitOutput WgmmaPresplitWords WgmmaPresplitPlan.
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaPresplitNumerics WgmmaPresplitCaller.
Import ListNotations.
Open Scope nat_scope.

(** ** The split-K shape and the reindexed A *)
(** The A100 split-K partial shape (#425): [M] rows per slice, A batched with pitch [K] and [Ks] words between
    slices, B row-major and batched with [N*Ks] words between slices. *)
Record wsk_operands (gc:gt_shape) (M K Ks:nat) : Prop := {
  wsk_split:gt_arith gc=GtSplitTf32;
  wsk_a_rows:gt_a_transposed (gt_operands gc)=false;
  wsk_a_slices:gt_a_batched (gt_operands gc)=true;
  wsk_rows:gt_batch_rows (gt_operands gc)=M;
  wsk_positive:0<M;
  wsk_a_stride:gt_a_batch_stride (gt_operands gc)=Ks;
  wsk_pitch:gt_pitch gc=K;
  wsk_b_rows:gt_b_transposed (gt_operands gc)=false;
  wsk_b_stride:gt_batch_stride (gt_operands gc)=gt_columns gc*Ks;
  wsk_columns:0<gt_columns gc
}.

(** The operand the stage [ak] splits: word [r*Ks + k] is [A[(r/M)*Ks + (r mod M)*K + k]]. *)
Definition wsk_a_view (M K Ks:nat) (A:nat->Z) (j:nat) : Z := A (j/Ks/M*Ks+(j/Ks) mod M*K+j mod Ks).

(** The shape the pre-split GEMM stands for: [gc] with A read row-major at pitch [Ks] (the reindexed A). *)
Definition wsk_rows_shape (gc:gt_shape) (Ks:nat) : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap gc;gt_columns:=gt_columns gc;gt_pitch:=Ks;gt_arith:=gt_arith gc;
    gt_operands:={|gt_a_transposed:=false;gt_b_transposed:=gt_b_transposed (gt_operands gc);
      gt_b_pitch:=gt_b_pitch (gt_operands gc);gt_batch_rows:=gt_batch_rows (gt_operands gc);
      gt_batch_stride:=gt_batch_stride (gt_operands gc);gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|};
    gt_mask:=gt_mask gc|}.

Lemma wsk_index : forall Ks r k,k<Ks -> (r*Ks+k)/Ks=r /\ (r*Ks+k) mod Ks=k.
Proof.
  intros Ks r k K;split;[symmetry;apply (Nat.div_unique _ _ _ k);lia|symmetry;apply (Nat.mod_unique _ _ r);lia].
Qed.

(** ** One exact pre-pass for both operands of a square split-K GEMM.

    Since [M = N], the two workspace planes have equal lengths. One
    iteration of [presplit_ab] uses the same quotient and remainder for
    both operands, and its two stores use the same index in separate views.
    [Ks] is a multiple of the pre-split chunk, so no position is padding. *)
Definition wsk_fused_indices (M Ks S i:nat) : nat * nat :=
  let q:=i mod (S*M*Ks) in
  let r:=q/Ks in
  let inner:=r mod M in
  let k:=r/M*Ks+q mod Ks in
  (inner*(S*Ks)+k,k*M+inner).

Definition wsk_fused_words (M Ks S:nat) (A B:nat->Z) i : Z * Z :=
  let '(a,b):=wsk_fused_indices M Ks S i in
  let split:=if Nat.eqb (i/(S*M*Ks)) 0 then gt_split_hi else gt_split_lo in
  (split (A a),split (B b)).

Lemma wsk_fused_indices_in_bounds : forall M Ks S i,
  0<M -> 0<Ks -> 0<S ->
  fst (wsk_fused_indices M Ks S i)<M*(S*Ks) /\
  snd (wsk_fused_indices M Ks S i)<S*Ks*M.
Proof.
  intros M Ks S i HM HK HS;unfold wsk_fused_indices.
  set (q:=i mod (S*M*Ks)).
  assert (Q:q<S*M*Ks) by (apply Nat.mod_upper_bound;nia).
  assert (R:q/Ks<S*M) by (apply Nat.Div0.div_lt_upper_bound;nia).
  assert (Slice:q/Ks/M<S) by (apply Nat.Div0.div_lt_upper_bound;nia).
  pose proof (Nat.mod_upper_bound (q/Ks) M ltac:(lia)) as Row.
  pose proof (Nat.mod_upper_bound q Ks ltac:(lia)) as Term.
  assert (K:q/Ks/M*Ks+q mod Ks<S*Ks) by nia.
  cbn [fst snd];split;nia.
Qed.

Theorem wsk_fused_words_presplit : forall M Ks S A B i,
  0<M -> 0<Ks -> 0<S -> presplit_pitch Ks=Ks ->
  wsk_fused_words M Ks S A B i =
    (presplit_words PresplitRows (S*M) Ks (wsk_a_view M (S*Ks) Ks A) i,
     presplit_words (PresplitBatchColumns M) (S*M) Ks B i).
Proof.
  intros M Ks S A B i HM HK HS Pitch.
  unfold wsk_fused_words,wsk_fused_indices,presplit_words;rewrite Pitch.
  set (plane:=S*M*Ks).
  set (q:=i mod plane).
  set (r:=q/Ks).
  set (k:=q mod Ks).
  assert (K:k<Ks) by (unfold k;apply Nat.mod_upper_bound;lia).
  rewrite (proj2 (Nat.ltb_lt k Ks) K),(Nat.mod_small k Ks K).
  cbn [presplit_operand];unfold wsk_a_view.
  destruct (wsk_index Ks r k K) as [Div Mod];rewrite Div,Mod.
  assert (Plane:Nat.eqb (i/plane) 0=negb (Nat.leb plane i)).
  { destruct (Nat.leb plane i) eqn:Side;cbn.
    - apply Nat.eqb_neq;apply Nat.leb_le in Side.
      assert (Pos:0<plane) by (unfold plane;nia).
      pose proof (Nat.Div0.div_le_mono plane i plane Side) as H.
      rewrite Nat.div_same in H by lia;lia.
    - apply Nat.eqb_eq;apply Nat.leb_gt in Side;apply Nat.div_small;exact Side. }
  rewrite Plane.
  replace (r mod M*(S*Ks)+(r/M*Ks+k)) with (r/M*Ks+r mod M*(S*Ks)+k) by nia.
  replace ((r/M*Ks+k)*M+r mod M) with (r/M*(Ks*M)+k*M+r mod M) by nia.
  destruct (Nat.leb plane i);reflexivity.
Qed.

(** A complete fused write supplies the two workspace premises of
    [wsk_outputs_caller] and the split-K source API refinement. *)
Theorem wsk_fused_written : forall M Ks S A B WA WB,
  0<M -> 0<Ks -> 0<S -> presplit_pitch Ks=Ks ->
  (forall i,i<2*(S*M*Ks) -> (WA i,WB i)=wsk_fused_words M Ks S A B i) ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M (S*Ks) Ks A) WA /\
  presplit_written (PresplitBatchColumns M) (S*M) Ks B WB.
Proof.
  intros M Ks S A B WA WB HM HK HS Pitch Written.
  unfold presplit_written;rewrite Pitch;split;intros i I;
    specialize (Written i I);rewrite (wsk_fused_words_presplit M Ks S A B i HM HK HS Pitch) in Written;
    inversion Written;reflexivity.
Qed.

(** The two shapes read the same A word and the same B word at every term of a slice. *)
Lemma wsk_a_word : forall gc M K Ks (A:nat->Z) r k,wsk_operands gc M K Ks -> k<Ks ->
  wsk_a_view M K Ks A (gt_a_index (wsk_rows_shape gc Ks) r k)=A (gt_a_index gc r k).
Proof.
  intros gc M K Ks A r k O Kk.
  unfold gt_a_index;cbn [wsk_rows_shape gt_operands gt_a_transposed gt_a_batched gt_pitch].
  rewrite (wsk_a_rows _ _ _ _ O),(wsk_a_slices _ _ _ _ O),(wsk_rows _ _ _ _ O),(wsk_a_stride _ _ _ _ O),
    (wsk_pitch _ _ _ _ O);cbv iota.
  unfold wsk_a_view;destruct (wsk_index Ks r k Kk) as [D Mo];rewrite D,Mo;reflexivity.
Qed.
Lemma wsk_b_word : forall gc Ks r k c,gt_b_index (wsk_rows_shape gc Ks) r k c=gt_b_index gc r k c.
Proof. intros gc Ks r k c;reflexivity. Qed.

Lemma wsk_valid : forall M K Ks A,tc_words_valid A -> tc_words_valid (wsk_a_view M K Ks A).
Proof. intros M K Ks A V j;apply V. Qed.

(** ** The chain *)
(** The pre-split GEMM's chain over the reindexed A is the A100 partial's chain over A. *)
Theorem wsk_chain : forall gc M K Ks (A B:nat->Z) kact r c,wsk_operands gc M K Ks -> kact<=Ks ->
  gt_chain (wsk_rows_shape gc Ks) (wsk_a_view M K Ks A) B kact r c=gt_chain gc A B kact r c.
Proof.
  intros gc M K Ks A B kact r c O Kact;unfold gt_chain;apply wgg_fold_ext;intros acc k In;apply in_seq in In.
  rewrite (wsk_a_word gc M K Ks A r k O ltac:(lia)),wsk_b_word;unfold gt_step;reflexivity.
Qed.

(** The A100 partial's chain at row [q*M + i] is the split chain over the K sub-range [q*Ks, q*Ks + kact) of A's
    row [i] and B's column [c]. *)
Theorem wsk_slice_terms : forall gc M K Ks (A B:nat->Z) kact q i c,wsk_operands gc M K Ks -> i<M ->
  gt_chain gc A B kact (q*M+i) c=
  fold_left (fun acc j=>gt_split_step (A (i*K+(q*Ks+j))) (B ((q*Ks+j)*gt_columns gc+c)) acc) (seq 0 kact) 0%Z.
Proof.
  intros gc M K Ks A B kact q i c O I;unfold gt_chain;apply wgg_fold_ext;intros acc j _.
  assert (D:(q*M+i)/M=q) by (symmetry;apply (Nat.div_unique _ _ _ i);lia).
  assert (Mo:(q*M+i) mod M=i) by (symmetry;apply (Nat.mod_unique _ _ q);lia).
  unfold gt_step,gt_a_index,gt_b_index,gt_b_inner;rewrite (wsk_split _ _ _ _ O),(wsk_a_rows _ _ _ _ O),
    (wsk_a_slices _ _ _ _ O),(wsk_rows _ _ _ _ O),(wsk_a_stride _ _ _ _ O),(wsk_pitch _ _ _ _ O),
    (wsk_b_rows _ _ _ _ O),(wsk_b_stride _ _ _ _ O).
  destruct M as [|m];[lia|];cbv iota.
  rewrite D,Mo;f_equal;f_equal;nia.
Qed.

(** The batched shape the pre-split GEMM matches: [S] batches of [M] rows, the reindexed A row-major at pitch
    [Ks], B in [PresplitBatchColumns N]. *)
Lemma wsk_boperands : forall gc M K Ks S,wsk_operands gc M K Ks ->
  gpc_boperands (wsk_rows_shape gc Ks) PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S.
Proof.
  intros gc M K Ks S O;apply gpc_boperands_intro.
  - exact (wsk_split _ _ _ _ O).
  - exact (wsk_rows _ _ _ _ O).
  - exact (wsk_positive _ _ _ _ O).
  - exact (wsk_b_stride _ _ _ _ O).
  - exact (wsk_columns _ _ _ _ O).
  - cbn;rewrite Nat.eqb_refl;reflexivity.
  - cbn;rewrite (wsk_b_rows _ _ _ _ O),Nat.eqb_refl;reflexivity.
Qed.

(** Over the workspaces the two exact stages write, the batched pre-split chain is the slice's chain. *)
Theorem wsk_bchain_presplit : forall gc gs M K Ks S (A B WA WB:nat->Z) kact r c,
  wsk_operands gc M K Ks -> gpc_bmatches (wsk_rows_shape gc Ks) gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M K Ks A) WA ->
  presplit_written (PresplitBatchColumns (gt_columns gc)) (S*gps_columns gs) Ks B WB ->
  kact<=Ks -> r<S*M -> c<gps_columns gs ->
  gps_bchain gs WA WB kact r c=gt_chain gc A B kact r c.
Proof.
  intros gc gs M K Ks S A B WA WB kact r c O Match Av Bv Wa Wb Kact Rr Cc.
  rewrite (gps_bchain_presplit _ gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S _ B WA WB kact r c Match
    (wsk_valid M K Ks A Av) Bv Wa Wb Kact Rr Cc).
  exact (wsk_chain gc M K Ks A B kact r c O Kact).
Qed.

(** ** The budget *)
Lemma wsk_budget_words : forall params gc M K Ks (A B:nat->Z) kact r c,wsk_operands gc M K Ks -> kact<=Ks ->
  wsg_output_budget params (wsk_rows_shape gc Ks) (wsk_a_view M K Ks A) B kact r c=wsg_output_budget params gc A B kact r c.
Proof.
  intros params gc M K Ks A B kact r c O Kact;unfold wsg_output_budget.
  rewrite (sg_norm_words (wsk_rows_shape gc Ks) gc (wsk_a_view M K Ks A) A B B kact r r c c);[reflexivity| |].
  - intros j J;exact (wsk_a_word gc M K Ks A r j O ltac:(lia)).
  - intros j J;exact (f_equal B (wsk_b_word gc Ks r j c)).
Qed.

(** The pre-split budget of a batched instance over those workspaces is the split budget of the slice. *)
Theorem wsk_budget : forall params gc gs M K Ks S (A B WA WB:nat->Z) rows kact row col,
  wsk_operands gc M K Ks -> gpc_bmatches (wsk_rows_shape gc Ks) gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M K Ks A) WA ->
  presplit_written (PresplitBatchColumns (gt_columns gc)) (S*gps_columns gs) Ks B WB ->
  kact<=Ks -> row<S*M -> col<gps_columns gs ->
  wx_output_budget params (wpl_shape gs rows kact) (wgg_pad kact)
    (wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs (gps_b_at gs WB row) (wgg_pad kact)) row col)=
  wsg_output_budget params gc A B kact row col.
Proof.
  intros params gc gs M K Ks S A B WA WB rows kact row col O Match Av Bv Wa Wb Kact Rr Cc.
  rewrite (wpc_bbudget params _ gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S _ B WA WB rows kact row col
    Match (wsk_valid M K Ks A Av) Bv Wa Wb Kact Rr Cc).
  exact (wsk_budget_words params gc M K Ks A B kact row col O Kact).
Qed.

(** ** The slice relation
    Every word a batched pre-split run over the split-K workspaces publishes is the A100 partial's chain of its
    output, or both are finite and within the split budget of it. *)
Theorem wsk_outputs_caller : forall params gc gs M K Ks S (A B WA WB:nat->Z) rows kact state,
  wsk_operands gc M K Ks -> gpc_bmatches (wsk_rows_shape gc Ks) gs PresplitRows (PresplitBatchColumns (gt_columns gc)) M Ks S ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written PresplitRows (S*M) Ks (wsk_a_view M K Ks A) WA ->
  presplit_written (PresplitBatchColumns (gt_columns gc)) (S*gps_columns gs) Ks B WB ->
  kact<=Ks -> rows<=S*M ->
  wps_boutputs_related params (wpl_shape gs rows kact) gs WA WB (wgg_pad kact) kact state ->
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<rows /\ col<gps_columns gs /\ index=row*gps_columns gs+col /\
    tc_output_related (wsg_output_budget params gc A B kact row col) (gt_chain gc A B kact row col) word.
Proof.
  intros params gc gs M K Ks S A B WA WB rows kact state O Match Av Bv Wa Wb Kact Rows Rel index word In.
  destruct (Rel index word In) as [row [col [R [C [E X]]]]].
  change (wg_rows (wpl_shape gs rows kact)) with rows in R.
  change (wg_cols (wpl_shape gs rows kact)) with (gps_columns gs) in C.
  rewrite (wsk_budget params gc gs M K Ks S A B WA WB rows kact row col O Match Av Bv Wa Wb Kact ltac:(lia) C) in X.
  rewrite (wsk_bchain_presplit gc gs M K Ks S A B WA WB kact row col O Match Av Bv Wa Wb Kact ltac:(lia) C) in X.
  exists row,col;split;[exact R|split;[exact C|split;[exact E|exact X]]].
Qed.
