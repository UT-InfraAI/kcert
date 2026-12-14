(** * The pre-split GEMM over the caller's operands (#798, part D; part of #594 and #598).

    The pre-split GEMM (spec/machine/PresplitTf32Gemm.v) reads two workspaces
    [WA] and [WB]. When they hold what the exact pre-split stage writes from
    the caller's [A] and [B] ([presplit_written], spec/machine/PresplitStage.v),
    with A row-major or transposed (L1 #16, #18) and B in NN or TN storage,
    its declared chain is the
    split-TF32 chain [gt_chain] of a split GEMM shape [gc] over [A] and [B]
    ([gpc_matches]), for [kact <= K] and every row and column in range
    ([gps_chain_presplit]). Each step reads [gt_split_hi] and [gt_split_lo] of
    the caller's words, and the pre-split step on them is the split step
    ([gps_step_split]: [rna] is idempotent on both).

    With [L] leading zero terms (L1 #8: the pipeline makes the GEMM's term
    count a multiple of 4) the chain over [L + kact] terms is the chain over
    the caller's [kact] terms ([gps_chain_presplit_lead]); see the last
    section.

    The output relation of a pre-split run ([wps_outputs_related],
    analyses/numerics/WgmmaPresplitNumerics.v) then is the split relation
    [wsg_outputs_related] of analyses/numerics/WgmmaSplitNumerics.v over [A]
    and [B] ([wpc_outputs_caller]): the source chains coincide, and so do the
    budgets ([wpc_budget]). The pre-split machine instance has the depth and
    the padding of the split instance, and its norm over the rounded
    pre-split words is the split norm [sg_norm] ([wpc_norm]). No premise on
    the device is involved here. *)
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
From Kcert.Analyses.numerics Require Import WgmmaSplitNumerics WgmmaPresplitNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** The words the stage writes *)
Lemma presplit_pitch_bound : forall K,K<=presplit_pitch K /\ (0<K -> 0<presplit_pitch K).
Proof.
  intros K;unfold presplit_pitch;pose proof (Nat.div_mod (K+15) 16 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (K+15) 16 ltac:(lia));lia.
Qed.
(** Row [r] and term [k] of a plane. *)
Lemma presplit_position : forall R Kp r k,r<R -> k<Kp ->
  (r*Kp+k) mod (R*Kp)=r*Kp+k /\ (r*Kp+k)/Kp=r /\ (r*Kp+k) mod Kp=k.
Proof.
  intros R Kp r k Rr Kk;split;[apply Nat.mod_small;nia|split].
  - symmetry;apply (Nat.div_unique _ _ _ k);[exact Kk|lia].
  - symmetry;apply (Nat.mod_unique _ _ r);[exact Kk|lia].
Qed.
(** The hi plane holds [gt_split_hi] and the lo plane [gt_split_lo] of every operand word. *)
Theorem presplit_words_hi : forall layout R K X r k,r<R -> k<K ->
  presplit_words layout R K X (r*presplit_pitch K+k)=gt_split_hi (presplit_operand layout R K X r k).
Proof.
  intros layout R K X r k Rr Kk;destruct (presplit_pitch_bound K) as [Ge _].
  destruct (presplit_position R (presplit_pitch K) r k Rr ltac:(lia)) as [Mq [Dq Kq]].
  unfold presplit_words;cbv zeta;rewrite Mq,Dq,Kq,Nat.mod_small by exact Kk.
  assert (Lt:Nat.ltb k K=true) by (apply Nat.ltb_lt;exact Kk).
  assert (Le:Nat.leb (R*presplit_pitch K) (r*presplit_pitch K+k)=false) by (apply Nat.leb_gt;nia).
  rewrite Lt,Le;reflexivity.
Qed.
Theorem presplit_words_lo : forall layout R K X r k,r<R -> k<K ->
  presplit_words layout R K X (R*presplit_pitch K+(r*presplit_pitch K+k))=gt_split_lo (presplit_operand layout R K X r k).
Proof.
  intros layout R K X r k Rr Kk;destruct (presplit_pitch_bound K) as [Ge _].
  destruct (presplit_position R (presplit_pitch K) r k Rr ltac:(lia)) as [Mq [Dq Kq]].
  unfold presplit_words;cbv zeta.
  assert (Mi:(R*presplit_pitch K+(r*presplit_pitch K+k)) mod (R*presplit_pitch K)=r*presplit_pitch K+k).
  { rewrite Nat.add_comm,<-(Nat.mul_1_l (R*presplit_pitch K)) at 1;rewrite Nat.Div0.mod_add;exact Mq. }
  rewrite Mi,Dq,Kq,Nat.mod_small by exact Kk.
  assert (Lt:Nat.ltb k K=true) by (apply Nat.ltb_lt;exact Kk).
  assert (Le:Nat.leb (R*presplit_pitch K) (R*presplit_pitch K+(r*presplit_pitch K+k))=true) by (apply Nat.leb_le;lia).
  rewrite Lt,Le;reflexivity.
Qed.
(** Past [K] both planes hold [+0]. *)
Theorem presplit_words_pad : forall layout R K X r k,r<R -> K<=k -> k<presplit_pitch K ->
  presplit_words layout R K X (r*presplit_pitch K+k)=0%Z /\
  presplit_words layout R K X (R*presplit_pitch K+(r*presplit_pitch K+k))=0%Z.
Proof.
  intros layout R K X r k Rr Kk Kp.
  destruct (presplit_position R (presplit_pitch K) r k Rr Kp) as [Mq [Dq Kq]].
  assert (Mi:(R*presplit_pitch K+(r*presplit_pitch K+k)) mod (R*presplit_pitch K)=r*presplit_pitch K+k).
  { rewrite Nat.add_comm,<-(Nat.mul_1_l (R*presplit_pitch K)) at 1;rewrite Nat.Div0.mod_add;exact Mq. }
  assert (Lt:Nat.ltb k K=false) by (apply Nat.ltb_ge;exact Kk).
  destruct sg_zero_split as [Zh Zl].
  unfold presplit_words;cbv zeta;rewrite Mi,Mq,Kq,Lt.
  destruct (Nat.leb _ (r*presplit_pitch K+k)),(Nat.leb _ (R*presplit_pitch K+_));
    split;first [exact Zh|exact Zl].
Qed.

(** ** The split GEMM a pre-split GEMM stands for
    The split shape [gc] reads A and B as the stage reads them
    ([gpc_operands]): A row-major with pitch [K] ([PresplitRows]) or
    transposed, stored [K x M], with pitch [M] ([PresplitColumns], L1 #16 and
    #18); B transposed with pitch [K] ([PresplitRows], a TN B) or row-major
    over the [N] columns ([PresplitColumns], an NN B). The pre-split shape
    [gs] reads workspaces of pitch [Kp] whose lo planes start after [M] (A)
    and [N] (B) rows ([gpc_matches]). *)
Record gpc_operands (gc:gt_shape) alayout layout (M K:nat) : Prop := {
  gpc_split:gt_arith gc=GtSplitTf32;
  gpc_unbatched:gt_batch_rows (gt_operands gc)=0;
  gpc_a_unbatched:gt_a_batched (gt_operands gc)=false;
  gpc_a_layout:match alayout with
    | PresplitRows=>gt_a_transposed (gt_operands gc)=false /\ gt_pitch gc=K
    | PresplitColumns=>gt_a_transposed (gt_operands gc)=true /\ gt_pitch gc=M
    | PresplitBatchColumns _=>False end;
  gpc_b_layout:match layout with
    | PresplitRows=>gt_b_transposed (gt_operands gc)=true /\ gt_b_pitch (gt_operands gc)=K
    | PresplitColumns=>gt_b_transposed (gt_operands gc)=false
    | PresplitBatchColumns _=>False end
}.
Record gpc_matches (gc:gt_shape) (gs:gps_shape) alayout layout (M K:nat) : Prop := {
  gpc_caller:gpc_operands gc alayout layout M K;
  gpc_columns:gt_columns gc=gps_columns gs;
  gpc_pitch:gps_pitch gs=presplit_pitch K;
  gpc_a_lo:gps_a_lo gs=M*presplit_pitch K;
  gpc_b_lo:gps_b_lo gs=gps_columns gs*presplit_pitch K;
  gpc_shape_unbatched:gps_batch_rows gs=0
}.

(** The split shape reads the words the stage reads. *)
Lemma gpc_a_operand : forall gc alayout layout M K (A:nat->Z) r k,gpc_operands gc alayout layout M K ->
  A (gt_a_index gc r k)=presplit_operand alayout M K A r k.
Proof.
  intros gc alayout layout M K A r k Ops;pose proof (gpc_a_layout _ _ _ _ _ Ops) as L.
  unfold gt_a_index;rewrite (gpc_a_unbatched _ _ _ _ _ Ops).
  destruct alayout;[destruct L as [T P];rewrite T,P;reflexivity|destruct L as [T P];rewrite T,P;reflexivity|contradiction].
Qed.
Lemma gpc_b_operand : forall gc alayout layout M K (B:nat->Z) row c k,gpc_operands gc alayout layout M K ->
  B (gt_b_index gc row k c)=presplit_operand layout (gt_columns gc) K B c k.
Proof.
  intros gc alayout layout M K B row c k Ops.
  unfold gt_b_index,gt_b_inner;rewrite (gpc_unbatched _ _ _ _ _ Ops).
  pose proof (gpc_b_layout _ _ _ _ _ Ops) as L.
  destruct layout;[destruct L as [T P];rewrite T,P;reflexivity|rewrite L;reflexivity|contradiction].
Qed.
Lemma gpc_operands_valid : forall gc alayout layout M K,gpc_operands gc alayout layout M K ->
  presplit_layout_valid alayout /\ presplit_layout_valid layout.
Proof.
  intros gc alayout layout M K Ops;pose proof (gpc_a_layout _ _ _ _ _ Ops) as La;pose proof (gpc_b_layout _ _ _ _ _ Ops) as Lb.
  destruct alayout,layout;cbn;try contradiction;split;exact I.
Qed.

Lemma gpc_a_words : forall gc gs alayout layout M K (A WA:nat->Z) r k,gpc_matches gc gs alayout layout M K ->
  presplit_written alayout M K A WA -> r<M -> k<K ->
  WA (gps_a_index gs r k)=gt_split_hi (A (gt_a_index gc r k)) /\
  WA (gps_a_lo gs+gps_a_index gs r k)=gt_split_lo (A (gt_a_index gc r k)).
Proof.
  intros gc gs alayout layout M K A WA r k Match Written Rr Kk;destruct (presplit_pitch_bound K) as [Ge _].
  rewrite (gpc_a_operand gc alayout layout M K A r k (gpc_caller _ _ _ _ _ _ Match)).
  unfold gps_a_index;rewrite (gpc_pitch _ _ _ _ _ _ Match),(gpc_a_lo _ _ _ _ _ _ Match).
  rewrite !Written by nia.
  rewrite presplit_words_hi,presplit_words_lo by assumption;split;reflexivity.
Qed.
Lemma gpc_b_words : forall gc gs alayout layout M K (B WB:nat->Z) row c k,gpc_matches gc gs alayout layout M K ->
  presplit_written layout (gps_columns gs) K B WB -> c<gps_columns gs -> k<K ->
  WB (gps_b_index gs c k)=gt_split_hi (B (gt_b_index gc row k c)) /\
  WB (gps_b_lo gs+gps_b_index gs c k)=gt_split_lo (B (gt_b_index gc row k c)).
Proof.
  intros gc gs alayout layout M K B WB row c k Match Written Cc Kk;destruct (presplit_pitch_bound K) as [Ge _].
  rewrite (gpc_b_operand gc alayout layout M K B row c k (gpc_caller _ _ _ _ _ _ Match)),(gpc_columns _ _ _ _ _ _ Match).
  unfold gps_b_index;rewrite (gpc_pitch _ _ _ _ _ _ Match),(gpc_b_lo _ _ _ _ _ _ Match).
  rewrite !Written by nia.
  rewrite presplit_words_hi,presplit_words_lo by assumption;split;reflexivity.
Qed.

(** ** The chain *)
(** Over the workspaces the stage writes from [A] and [B], the pre-split chain is the split chain. *)
Theorem gps_chain_presplit : forall gc gs alayout layout M K (A B WA WB:nat->Z) kact r c,
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  kact<=K -> r<M -> c<gps_columns gs ->
  gps_chain gs WA WB kact r c=gt_chain gc A B kact r c.
Proof.
  intros gc gs alayout layout M K A B WA WB kact r c Match Av Bv Wa Wb Kact Rr Cc.
  unfold gps_chain,gt_chain;apply wgg_fold_ext;intros acc k In;apply in_seq in In.
  destruct (gpc_a_words gc gs alayout layout M K A WA r k Match Wa Rr ltac:(lia)) as [Ah Al].
  destruct (gpc_b_words gc gs alayout layout M K B WB r c k Match Wb Cc ltac:(lia)) as [Bh Bl].
  rewrite Ah,Al,Bh,Bl,gps_step_split by (first [apply Av|apply Bv]).
  unfold gt_step;rewrite (gpc_split _ _ _ _ _ (gpc_caller _ _ _ _ _ _ Match));reflexivity.
Qed.

(** ** The norm and the budget *)
Lemma gpc_rna_hi : forall w,floating_raw_valid Binary32 w -> tf32_rna_word (gt_split_hi w)=tf32_rna_word w.
Proof. intros w V;unfold gt_split_hi;exact (tf32_rna_word_idempotent w V). Qed.
Lemma gpc_rna_lo : forall w,tf32_rna_word (gt_split_lo w)=tf32_rna_word (wsp_difference w).
Proof. intros w;unfold gt_split_lo,wsp_difference;apply tf32_rna_word_idempotent,gm_binary_word_valid. Qed.

Lemma gpc_norm_unfold : forall s xa xb row col,wx_norm s xa xb row col=wg_norm (wsp_shape s) (wx_a s xa) (wx_b s xb) row col.
Proof. reflexivity. Qed.
(** The norm of the pre-split instance over the rounded workspace words is
    the split norm, for one output whose workspace words are the split words
    of its caller words ([wpc_norm_at]), and so for every output of a
    matching caller ([wpc_norm]). *)
Theorem wpc_norm_at : forall gc gs (A B WA WB:nat->Z) rows kact row col,
  gt_batch_rows (gt_operands gc)=0 -> tc_words_valid A -> tc_words_valid B ->
  (forall j,j<kact -> WA (gps_a_index gs row j)=gt_split_hi (A (gt_a_index gc row j)) /\
    WA (gps_a_lo gs+gps_a_index gs row j)=gt_split_lo (A (gt_a_index gc row j))) ->
  (forall j,j<kact -> WB (gps_b_index gs col j)=gt_split_hi (B (gt_b_index gc 0 j col)) /\
    WB (gps_b_lo gs+gps_b_index gs col j)=gt_split_lo (B (gt_b_index gc 0 j col))) ->
  wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs WB (wgg_pad kact)) row col=
  sg_norm gc A B kact row col.
Proof.
  intros gc gs A B WA WB rows kact row col Unbatched Av Bv WAf WBf.
  destruct (wpl_shape_facts gs rows kact) as [M8 Depth].
  pose proof (wsg_depth_split gc rows kact) as Depth'.
  rewrite <-(wsg_norm_identity gc A B rows kact Unbatched row col).
  rewrite wsp_a_expanded,wsp_b_expanded,<-gpc_norm_unfold.
  rewrite (wx_norm_regroup _ _ _ row col (wgg_pad kact) M8 ltac:(lia)
    (fun p k _ K=>wps_pad_words gs WA WB (wgg_pad kact) p row col k K)).
  rewrite (wx_norm_regroup _ _ _ row col (wgg_pad kact) (wgg_depth_mod8 gc rows kact) ltac:(lia)
    (fun p k _ K=>wsg_pad_words gc A B rows kact Unbatched p k row col K)).
  rewrite Depth,Depth';apply zsum_ext;intros t T.
  assert (J:t/3<kact) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (P:t mod 3<3) by (apply Nat.mod_upper_bound;lia).
  set (p:=t mod 3) in *;set (j:=t/3) in *.
  assert (Kd:wgg_pad kact+j<wg_depth (wgg_shape gc rows kact)) by lia.
  destruct (WAf j J) as [Ah Al].
  destruct (WBf j J) as [Bh Bl].
  unfold wx_term_units,wps_xa,wps_xb,wsp_xa,wsp_xb;cbv zeta.
  rewrite (wsg_a_term gc A rows kact row (wgg_pad kact+j) Kd),(wsg_b_term gc B rows kact col (wgg_pad kact+j) Kd).
  assert (Ge:Nat.ltb (wgg_pad kact+j) (wgg_pad kact)=false) by (apply Nat.ltb_ge;lia);rewrite Ge.
  replace (wgg_pad kact+j-wgg_pad kact) with j by lia.
  f_equal;f_equal.
  - destruct (Nat.eqb p 0);[rewrite Al,gpc_rna_lo|rewrite Nat.add_0_l,Ah,gpc_rna_hi by apply Av];reflexivity.
  - destruct (Nat.eqb p 1);[rewrite Bl,gpc_rna_lo|rewrite Nat.add_0_l,Bh,gpc_rna_hi by apply Bv];reflexivity.
Qed.
Theorem wpc_norm : forall gc gs alayout layout M K (A B WA WB:nat->Z) rows kact row col,
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  kact<=K -> row<M -> col<gps_columns gs ->
  wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs WB (wgg_pad kact)) row col=
  sg_norm gc A B kact row col.
Proof.
  intros gc gs alayout layout M K A B WA WB rows kact row col Match Av Bv Wa Wb Kact Rr Cc.
  apply (wpc_norm_at gc gs A B WA WB rows kact row col (gpc_unbatched _ _ _ _ _ (gpc_caller _ _ _ _ _ _ Match)) Av Bv).
  - intros j J;exact (gpc_a_words gc gs alayout layout M K A WA row j Match Wa Rr ltac:(lia)).
  - intros j J;exact (gpc_b_words gc gs alayout layout M K B WB 0 col j Match Wb Cc ltac:(lia)).
Qed.
(** The budget of the pre-split instance is the split budget [wsg_output_budget]. *)
Lemma wpc_budget_norm : forall params gc gs (A B WA WB:nat->Z) rows kact row col norm,
  wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs WB (wgg_pad kact)) row col=norm ->
  sg_norm gc A B kact row col=norm ->
  wx_output_budget params (wpl_shape gs rows kact) (wgg_pad kact)
    (wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs WB (wgg_pad kact)) row col)=
  wsg_output_budget params gc A B kact row col.
Proof.
  intros params gc gs A B WA WB rows kact row col norm Pre Split.
  rewrite Pre;destruct (wpl_shape_facts gs rows kact) as [M8 Depth].
  unfold wx_output_budget,wsg_output_budget;rewrite Split.
  replace (wg_depth (wpl_shape gs rows kact)-wgg_pad kact) with kact by lia.
  assert (Groups:wsp_groups (wpl_shape gs rows kact)=wsp_caller_groups kact).
  { destruct (wsp_depth _ M8) as [_ S3].
    unfold wsp_groups,wsp_caller_groups,wsp_instructions;rewrite S3;reflexivity. }
  rewrite Groups;reflexivity.
Qed.
Theorem wpc_budget : forall params gc gs alayout layout M K (A B WA WB:nat->Z) rows kact row col,
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  kact<=K -> row<M -> col<gps_columns gs ->
  wx_output_budget params (wpl_shape gs rows kact) (wgg_pad kact)
    (wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs WB (wgg_pad kact)) row col)=
  wsg_output_budget params gc A B kact row col.
Proof.
  intros params gc gs alayout layout M K A B WA WB rows kact row col Match Av Bv Wa Wb Kact Rr Cc.
  exact (wpc_budget_norm params gc gs A B WA WB rows kact row col _
    (wpc_norm gc gs alayout layout M K A B WA WB rows kact row col Match Av Bv Wa Wb Kact Rr Cc) eq_refl).
Qed.

(** ** Runs
    Every word a pre-split run publishes, related to the pre-split chain over
    the workspaces, is related to the split chain over the caller's [A] and
    [B] within the split budget. *)
Theorem wpc_outputs_caller : forall params gc gs alayout layout M K (A B WA WB:nat->Z) rows kact state,
  gpc_matches gc gs alayout layout M K -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M K A WA -> presplit_written layout (gps_columns gs) K B WB ->
  kact<=K -> rows<=M ->
  wps_outputs_related params (wpl_shape gs rows kact) gs WA WB (wgg_pad kact) kact state ->
  wsg_outputs_related params gc A B rows kact state.
Proof.
  intros params gc gs alayout layout M K A B WA WB rows kact state Match Av Bv Wa Wb Kact Rows Rel index word In.
  destruct (Rel index word In) as [row [col [R [C [E X]]]]].
  change (wg_rows (wpl_shape gs rows kact)) with rows in R.
  change (wg_cols (wpl_shape gs rows kact)) with (gps_columns gs) in C.
  rewrite (wpc_budget params gc gs alayout layout M K A B WA WB rows kact row col Match Av Bv Wa Wb Kact ltac:(lia) C) in X.
  rewrite (gps_chain_presplit gc gs alayout layout M K A B WA WB kact row col Match Av Bv Wa Wb Kact ltac:(lia) C) in X.
  exists row,col;rewrite (gpc_columns _ _ _ _ _ _ Match).
  split;[exact R|split;[exact C|split;[exact E|exact X]]].
Qed.

(** ** Leading zero terms (L1 #8)
    The GEMM's fast path needs its term count to be a multiple of 4. For any
    [K] the pipeline sets [L = (-K) mod 4] and the stage writes the operands
    with [L] leading [+0] terms ([presplit_lead], spec/machine/PresplitStage.v);
    the GEMM is the pre-split GEMM of [K + L] terms (the split shape [gc'],
    pitch [K + L] where the layout has a K pitch) and runs over [L + kact]
    terms. The zero terms lead: a split step over [+0] words maps the chain's
    [+0] start to [+0] ([gpc_zero_step]: [fma(+0, +0, +0) = +0] under
    round-to-nearest-even), so the chain over the [L + kact] terms is the
    chain over the [kact] caller terms, word for word ([gt_chain_lead]). Zero
    terms after the data would not be neutral in general: [fma(+0, +0, -0)
    = +0] ([gpc_zero_step_negative_zero]), so a trailing zero step turns an
    exact [-0] sum into [+0]. The budget of a run is the split budget of the
    [(L + kact)]-term GEMM over the padded operands
    ([wpc_outputs_caller_lead]). *)
Lemma presplit_lead_operand : forall layout R K L (X:nat->Z) r t,presplit_layout_valid layout -> r<R -> t<K+L ->
  presplit_operand layout R (K+L) (presplit_lead layout R K L X) r t=
  if Nat.ltb t L then 0%Z else presplit_operand layout R K X r (t-L).
Proof.
  intros layout R K L X r t Valid Rr Tt;destruct layout as [| |G];unfold presplit_operand,presplit_lead.
  - assert (D:(r*(K+L)+t)/(K+L)=r) by (symmetry;apply (Nat.div_unique _ _ _ t);[exact Tt|lia]).
    assert (Mo:(r*(K+L)+t) mod (K+L)=t) by (symmetry;apply (Nat.mod_unique _ _ r);[exact Tt|lia]).
    rewrite D,Mo;reflexivity.
  - destruct (Nat.ltb t L) eqn:T.
    + apply Nat.ltb_lt in T;assert (Lt:Nat.ltb (t*R+r) (L*R)=true) by (apply Nat.ltb_lt;nia);rewrite Lt;reflexivity.
    + apply Nat.ltb_ge in T;assert (Ge:Nat.ltb (t*R+r) (L*R)=false) by (apply Nat.ltb_ge;nia);rewrite Ge.
      replace (t*R+r-L*R) with ((t-L)*R+r);[reflexivity|].
      rewrite Nat.mul_sub_distr_r;pose proof (Nat.mul_le_mono_r L t R T);lia.
  - (* a batched operand (L1 #3): row [r mod G] of batch [r / G] *)
    cbn in Valid;cbv zeta.
    pose proof (Nat.mod_upper_bound r G ltac:(lia)) as Rg.
    assert (Q:(r/G*((K+L)*G)+t*G+r mod G) mod ((K+L)*G)=t*G+r mod G).
    { symmetry;apply (Nat.mod_unique _ _ (r/G));nia. }
    assert (D:(r/G*((K+L)*G)+t*G+r mod G)/((K+L)*G)=r/G).
    { symmetry;apply (Nat.div_unique _ _ _ (t*G+r mod G));nia. }
    assert (Tg:(t*G+r mod G)/G=t) by (symmetry;apply (Nat.div_unique _ _ _ (r mod G));lia).
    assert (Mg:(t*G+r mod G) mod G=r mod G) by (symmetry;apply (Nat.mod_unique _ _ t);lia).
    rewrite Q,D,Tg,Mg;reflexivity.
Qed.
Lemma presplit_lead_valid : forall layout R K L X,tc_words_valid X -> tc_words_valid (presplit_lead layout R K L X).
Proof.
  intros layout R K L X V i;unfold presplit_lead;destruct layout;cbv zeta;
    [destruct (Nat.ltb _ L)|destruct (Nat.ltb i _)|destruct (Nat.ltb _ L)];first [apply V|unfold floating_raw_valid;cbn;lia].
Qed.
(** A split step over [+0] words keeps a [+0] carry; it does not keep a [-0] carry. *)
Lemma gpc_zero_step : gt_split_step 0 0 0=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma gpc_zero_step_negative_zero : gt_split_step 0 0 2147483648%Z=0%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma gpc_fold_zero : forall (f:Z->nat->Z) l,(forall j,In j l -> f 0%Z j=0%Z) -> fold_left f l 0%Z=0%Z.
Proof.
  intros f l;induction l as [|j l IH];intros Zero;[reflexivity|].
  cbn [fold_left];rewrite Zero by (left;reflexivity);apply IH;intros x In;apply Zero;right;exact In.
Qed.
Lemma gpc_fold_shift : forall (f g:Z->nat->Z) L s n acc,(forall a j,s<=j -> j<s+n -> f a (L+j)=g a j) ->
  fold_left f (seq (L+s) n) acc=fold_left g (seq s n) acc.
Proof.
  intros f g L s n;revert s;induction n as [|n IH];intros s acc E;[reflexivity|].
  cbn [seq fold_left];rewrite E by lia;replace (S (L+s)) with (L+S s) by lia;apply IH;intros a j J1 J2;apply E;lia.
Qed.
(** The chain over the [L] leading zero terms and the [kact] terms after them is the chain over the [kact] terms. *)
Theorem gt_chain_lead : forall gc gc' alayout layout M K L N (A B:nat->Z) kact r c,
  gpc_operands gc alayout layout M K -> gpc_operands gc' alayout layout M (K+L) ->
  gt_columns gc=N -> gt_columns gc'=N -> kact<=K -> r<M -> c<N ->
  gt_chain gc' (presplit_lead alayout M K L A) (presplit_lead layout N K L B) (L+kact) r c=gt_chain gc A B kact r c.
Proof.
  intros gc gc' alayout layout M K L N A B kact r c O O' Cs Cs' Kact Rr Cc.
  destruct (gpc_operands_valid _ _ _ _ _ O) as [VA VB].
  unfold gt_chain;rewrite seq_app,fold_left_app.
  rewrite gpc_fold_zero.
  2:{ intros j In;apply in_seq in In;cbv beta.
      rewrite (gpc_a_operand gc' alayout layout M (K+L) (presplit_lead alayout M K L A) r j O').
      rewrite (gpc_b_operand gc' alayout layout M (K+L) (presplit_lead layout N K L B) r c j O'),Cs'.
      rewrite !presplit_lead_operand by first [assumption|lia].
      assert (T:Nat.ltb j L=true) by (apply Nat.ltb_lt;lia);rewrite T.
      unfold gt_step;rewrite (gpc_split _ _ _ _ _ O');exact gpc_zero_step. }
  replace (0+L) with (L+0) by lia;apply gpc_fold_shift;intros acc j _ J;cbv beta.
  rewrite (gpc_a_operand gc' alayout layout M (K+L) (presplit_lead alayout M K L A) r (L+j) O').
  rewrite (gpc_b_operand gc' alayout layout M (K+L) (presplit_lead layout N K L B) r c (L+j) O'),Cs'.
  rewrite !presplit_lead_operand by first [assumption|lia].
  assert (T:Nat.ltb (L+j) L=false) by (apply Nat.ltb_ge;lia);rewrite T.
  replace (L+j-L) with j by lia.
  rewrite <-(gpc_a_operand gc alayout layout M K A r j O),<-Cs,<-(gpc_b_operand gc alayout layout M K B r c j O).
  unfold gt_step;rewrite (gpc_split _ _ _ _ _ O),(gpc_split _ _ _ _ _ O');reflexivity.
Qed.
(** Over the workspaces the stage writes with [L] leading zero terms, the
    pre-split chain over [L + kact] terms is the split chain over the caller's
    [A] and [B] and [kact] terms. *)
Theorem gps_chain_presplit_lead : forall gc gc' gs alayout layout M K L (A B WA WB:nat->Z) kact r c,
  gpc_operands gc alayout layout M K -> gpc_matches gc' gs alayout layout M (K+L) -> gt_columns gc=gps_columns gs ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M (K+L) (presplit_lead alayout M K L A) WA ->
  presplit_written layout (gps_columns gs) (K+L) (presplit_lead layout (gps_columns gs) K L B) WB ->
  kact<=K -> r<M -> c<gps_columns gs ->
  gps_chain gs WA WB (L+kact) r c=gt_chain gc A B kact r c.
Proof.
  intros gc gc' gs alayout layout M K L A B WA WB kact r c O Match Cs Av Bv Wa Wb Kact Rr Cc.
  rewrite (gps_chain_presplit gc' gs alayout layout M (K+L) _ _ WA WB (L+kact) r c Match
    (presplit_lead_valid _ _ _ _ _ Av) (presplit_lead_valid _ _ _ _ _ Bv) Wa Wb ltac:(lia) Rr Cc).
  exact (gt_chain_lead gc gc' alayout layout M K L _ A B kact r c O (gpc_caller _ _ _ _ _ _ Match) Cs
    (gpc_columns _ _ _ _ _ _ Match) Kact Rr Cc).
Qed.
(** Every word a pre-split run over [L + kact] terms publishes is the split
    chain over [A] and [B] and [kact] terms, or both are finite and within the
    split budget of the [(L + kact)]-term GEMM over the padded operands. *)
Theorem wpc_outputs_caller_lead : forall params gc gc' gs alayout layout M K L (A B WA WB:nat->Z) rows kact state,
  gpc_operands gc alayout layout M K -> gpc_matches gc' gs alayout layout M (K+L) -> gt_columns gc=gps_columns gs ->
  tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout M (K+L) (presplit_lead alayout M K L A) WA ->
  presplit_written layout (gps_columns gs) (K+L) (presplit_lead layout (gps_columns gs) K L B) WB ->
  kact<=K -> rows<=M ->
  wps_outputs_related params (wpl_shape gs rows (L+kact)) gs WA WB (wgg_pad (L+kact)) (L+kact) state ->
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<rows /\ col<gps_columns gs /\ index=row*gps_columns gs+col /\
    tc_output_related (wsg_output_budget params gc' (presplit_lead alayout M K L A)
      (presplit_lead layout (gps_columns gs) K L B) (L+kact) row col) (gt_chain gc A B kact row col) word.
Proof.
  intros params gc gc' gs alayout layout M K L A B WA WB rows kact state O Match Cs Av Bv Wa Wb Kact Rows Rel index word In.
  destruct (wpc_outputs_caller params gc' gs alayout layout M (K+L) _ _ WA WB rows (L+kact) state Match
    (presplit_lead_valid _ _ _ _ _ Av) (presplit_lead_valid _ _ _ _ _ Bv) Wa Wb ltac:(lia) Rows Rel index word In)
    as [row [col [R [C [E X]]]]].
  rewrite (gpc_columns _ _ _ _ _ _ Match) in C,E.
  rewrite (gt_chain_lead gc gc' alayout layout M K L _ A B kact row col O (gpc_caller _ _ _ _ _ _ Match) Cs
    (gpc_columns _ _ _ _ _ _ Match) Kact ltac:(lia) C) in X.
  exists row,col;split;[exact R|split;[exact C|split;[exact E|exact X]]].
Qed.

(** ** Batched GEMMs (L1 #3)
    A batched split GEMM [gc] (#425: [gt_batch_rows = M] rows per batch, B
    batch [r / M]) over [batches] batches stands for a batched pre-split GEMM
    [gs] ([gpc_bmatches]): the rows of A and C are flattened over the batches
    (W_A has [batches * M] rows), W_B has [batches * N] rows (row
    [b * N + c] holds column [c] of batch [b]), and the GEMM reads row [r]'s
    B words in the batch [r / M], [N * Kp] words per batch ([gps_b_at]).
    [gpc_boperands] says that the stage reads A and B as [gc] does: word
    [(r, k)] of the A stage is [A (gt_a_index gc r k)], and word
    [(r/M * N + c, k)] of the B stage is [B (gt_b_index gc r k c)]
    ([gpc_boperands_intro] for a row-major A and a batched TN or NN B).

    Over the workspaces the stage writes, the batched chain is the split
    chain ([gps_bchain_presplit], with leading zero terms
    [gps_bchain_presplit_lead]), and the budget of the batched instance at
    the B words of a row's batch is the split budget ([wpc_bbudget]): the norm
    is that of the unbatched split GEMM over the row's own words ([gpc_row_shape],
    [sg_norm_words]). So every word a batched run publishes is the split chain
    over the caller's A and B, or within the split budget of it
    ([wpc_boutputs_caller_lead]). *)
Record gpc_boperands (gc:gt_shape) alayout layout (M K batches:nat) : Prop := {
  gpcb_split:gt_arith gc=GtSplitTf32;
  gpcb_rows:gt_batch_rows (gt_operands gc)=M;
  gpcb_positive:0<M;
  gpcb_a_valid:presplit_layout_valid alayout;
  gpcb_b_valid:presplit_layout_valid layout;
  gpcb_a:forall (A:nat->Z) r k,r<batches*M -> k<K -> presplit_operand alayout (batches*M) K A r k=A (gt_a_index gc r k);
  gpcb_b:forall (B:nat->Z) r c k,r<batches*M -> c<gt_columns gc -> k<K ->
    presplit_operand layout (batches*gt_columns gc) K B (r/M*gt_columns gc+c) k=B (gt_b_index gc r k c)
}.
Record gpc_bmatches (gc:gt_shape) (gs:gps_shape) alayout layout (M K batches:nat) : Prop := {
  gpcb_caller:gpc_boperands gc alayout layout M K batches;
  gpcb_columns:gt_columns gc=gps_columns gs;
  gpcb_pitch:gps_pitch gs=presplit_pitch K;
  gpcb_a_lo:gps_a_lo gs=batches*M*presplit_pitch K;
  gpcb_b_lo:gps_b_lo gs=batches*gps_columns gs*presplit_pitch K;
  gpcb_batch_rows:gps_batch_rows gs=M;
  gpcb_batch_stride:gps_batch_stride gs=gps_columns gs*presplit_pitch K
}.

Lemma gpcb_batch_lt : forall M batches r,0<M -> r<batches*M -> r/M<batches.
Proof. intros M batches r P R;apply Nat.Div0.div_lt_upper_bound;lia. Qed.
Lemma gpcb_a_words : forall gc gs alayout layout M K batches (A WA:nat->Z) r k,
  gpc_bmatches gc gs alayout layout M K batches ->
  presplit_written alayout (batches*M) K A WA -> r<batches*M -> k<K ->
  WA (gps_a_index gs r k)=gt_split_hi (A (gt_a_index gc r k)) /\
  WA (gps_a_lo gs+gps_a_index gs r k)=gt_split_lo (A (gt_a_index gc r k)).
Proof.
  intros gc gs alayout layout M K batches A WA r k Match Written Rr Kk;destruct (presplit_pitch_bound K) as [Ge _].
  rewrite <-(gpcb_a _ _ _ _ _ _ (gpcb_caller _ _ _ _ _ _ _ Match) A r k Rr Kk).
  unfold gps_a_index;rewrite (gpcb_pitch _ _ _ _ _ _ _ Match),(gpcb_a_lo _ _ _ _ _ _ _ Match).
  rewrite !Written by nia.
  rewrite presplit_words_hi,presplit_words_lo by assumption;split;reflexivity.
Qed.
Lemma gpcb_b_words : forall gc gs alayout layout M K batches (B WB:nat->Z) r c k,
  gpc_bmatches gc gs alayout layout M K batches ->
  presplit_written layout (batches*gps_columns gs) K B WB -> r<batches*M -> c<gps_columns gs -> k<K ->
  gps_b_at gs WB r (gps_b_index gs c k)=gt_split_hi (B (gt_b_index gc r k c)) /\
  gps_b_at gs WB r (gps_b_lo gs+gps_b_index gs c k)=gt_split_lo (B (gt_b_index gc r k c)).
Proof.
  intros gc gs alayout layout M K batches B WB r c k Match Written Rr Cc Kk;destruct (presplit_pitch_bound K) as [Ge _].
  pose proof (gpcb_caller _ _ _ _ _ _ _ Match) as Ops.
  pose proof (gpcb_batch_lt M batches r (gpcb_positive _ _ _ _ _ _ Ops) Rr) as Bt.
  pose proof (gpcb_columns _ _ _ _ _ _ _ Match) as Cs.
  rewrite <-(gpcb_b _ _ _ _ _ _ Ops B r c k Rr ltac:(lia) Kk),Cs.
  set (N:=gps_columns gs) in *;set (Kp:=presplit_pitch K) in *.
  assert (Row:r/M*N+c<batches*N) by nia.
  unfold gps_b_at,gps_b_batch,gps_b_index;rewrite (gpcb_pitch _ _ _ _ _ _ _ Match),(gpcb_b_lo _ _ _ _ _ _ _ Match).
  rewrite (gpcb_batch_rows _ _ _ _ _ _ _ Match),(gpcb_batch_stride _ _ _ _ _ _ _ Match);fold N Kp.
  replace (r/M*(N*Kp)+(c*Kp+k)) with ((r/M*N+c)*Kp+k) by nia.
  replace (r/M*(N*Kp)+(batches*N*Kp+(c*Kp+k))) with (batches*N*Kp+((r/M*N+c)*Kp+k)) by nia.
  rewrite !Written by nia.
  rewrite presplit_words_hi,presplit_words_lo by assumption;split;reflexivity.
Qed.

(** Over the workspaces the stage writes, the batched chain is the split chain. *)
Theorem gps_bchain_presplit : forall gc gs alayout layout M K batches (A B WA WB:nat->Z) kact r c,
  gpc_bmatches gc gs alayout layout M K batches -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout (batches*M) K A WA -> presplit_written layout (batches*gps_columns gs) K B WB ->
  kact<=K -> r<batches*M -> c<gps_columns gs ->
  gps_bchain gs WA WB kact r c=gt_chain gc A B kact r c.
Proof.
  intros gc gs alayout layout M K batches A B WA WB kact r c Match Av Bv Wa Wb Kact Rr Cc.
  unfold gps_bchain,gps_chain,gt_chain;apply wgg_fold_ext;intros acc k In;apply in_seq in In.
  destruct (gpcb_a_words gc gs alayout layout M K batches A WA r k Match Wa Rr ltac:(lia)) as [Ah Al].
  destruct (gpcb_b_words gc gs alayout layout M K batches B WB r c k Match Wb Rr Cc ltac:(lia)) as [Bh Bl].
  rewrite Ah,Al,Bh,Bl,gps_step_split by (first [apply Av|apply Bv]).
  unfold gt_step;rewrite (gpcb_split _ _ _ _ _ _ (gpcb_caller _ _ _ _ _ _ _ Match));reflexivity.
Qed.

(** The norm of the split chain depends only on the caller words of its terms. *)
Lemma sg_norm_words : forall gc gc' (A A' B B':nat->Z) kact r r' c c',
  (forall j,j<kact -> A (gt_a_index gc r j)=A' (gt_a_index gc' r' j)) ->
  (forall j,j<kact -> B (gt_b_index gc r j c)=B' (gt_b_index gc' r' j c')) ->
  sg_norm gc A B kact r c=sg_norm gc' A' B' kact r' c'.
Proof.
  intros gc gc' A A' B B' kact r r' c c' Ea Eb;unfold sg_norm;apply zsum_ext;intros t T.
  assert (J:t/3<kact) by (apply Nat.Div0.div_lt_upper_bound;lia).
  unfold sg_term,sg_src_a,sg_src_b;rewrite (Ea _ J),(Eb _ J);reflexivity.
Qed.
(** The unbatched split shape of one row's terms: A row-major and B transposed, both of pitch [K]. *)
Definition gpc_row_shape (gc:gt_shape) (K:nat) : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap gc;gt_columns:=gt_columns gc;gt_pitch:=K;gt_arith:=GtSplitTf32;
    gt_operands:={|gt_a_transposed:=false;gt_b_transposed:=true;gt_b_pitch:=K;gt_batch_rows:=0;gt_batch_stride:=0;
      gt_a_batched:=false;gt_a_batch_stride:=0;gt_batch_shift:=false|};gt_mask:=gt_mask gc|}.
Lemma gpc_row_index : forall K i,0<K -> forall j,j<K -> (i*K+j)/K=i /\ (i*K+j) mod K=j.
Proof.
  intros K i P j J;split;[symmetry;apply (Nat.div_unique _ _ _ j);lia|symmetry;apply (Nat.mod_unique _ _ i);lia].
Qed.

(** The budget of the batched instance at the B words of a row's batch is the split budget. *)
Theorem wpc_bbudget : forall params gc gs alayout layout M K batches (A B WA WB:nat->Z) rows kact row col,
  gpc_bmatches gc gs alayout layout M K batches -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout (batches*M) K A WA -> presplit_written layout (batches*gps_columns gs) K B WB ->
  kact<=K -> row<batches*M -> col<gps_columns gs ->
  wx_output_budget params (wpl_shape gs rows kact) (wgg_pad kact)
    (wx_norm (wpl_shape gs rows kact) (wps_xa gs WA (wgg_pad kact)) (wps_xb gs (gps_b_at gs WB row) (wgg_pad kact)) row col)=
  wsg_output_budget params gc A B kact row col.
Proof.
  intros params gc gs alayout layout M K batches A B WA WB rows kact row col Match Av Bv Wa Wb Kact Rr Cc.
  apply (wpc_budget_norm params gc gs A B WA (gps_b_at gs WB row) rows kact row col (sg_norm gc A B kact row col));
    [|reflexivity].
  destruct (Nat.eq_dec K 0) as [K0|KP].
  { (* no term: both norms are empty sums *)
    assert (kact=0) by lia;subst kact.
    set (gc0:=gpc_row_shape gc 1).
    rewrite (wpc_norm_at gc0 gs A B WA (gps_b_at gs WB row) rows 0 row col eq_refl Av Bv
      (fun j J=>False_ind _ (Nat.nlt_0_r j J)) (fun j J=>False_ind _ (Nat.nlt_0_r j J))).
    reflexivity. }
  set (gc0:=gpc_row_shape gc K).
  set (A0:=fun i=>A (gt_a_index gc (i/K) (i mod K))).
  set (B0:=fun i=>B (gt_b_index gc row (i mod K) (i/K))).
  assert (Ia:forall j,gt_a_index gc0 row j=row*K+j) by (intros j;reflexivity).
  assert (Ib:forall r j,gt_b_index gc0 r j col=col*K+j) by (intros r j;reflexivity).
  assert (Ea:forall j,j<kact -> A0 (gt_a_index gc0 row j)=A (gt_a_index gc row j)).
  { intros j J;rewrite Ia;unfold A0.
    destruct (gpc_row_index K row ltac:(lia) j ltac:(lia)) as [D Mo];rewrite D,Mo;reflexivity. }
  assert (Eb:forall j,j<kact -> B0 (gt_b_index gc0 0 j col)=B (gt_b_index gc row j col)).
  { intros j J;rewrite Ib;unfold B0.
    destruct (gpc_row_index K col ltac:(lia) j ltac:(lia)) as [D Mo];rewrite D,Mo;reflexivity. }
  rewrite (wpc_norm_at gc0 gs A0 B0 WA (gps_b_at gs WB row) rows kact row col eq_refl
    (fun i=>Av _) (fun i=>Bv _)).
  - apply (sg_norm_words gc0 gc A0 A B0 B kact row row col col);[exact Ea|].
    intros j J;rewrite <-(Eb j J),!Ib;reflexivity.
  - intros j J;rewrite (Ea j J);exact (gpcb_a_words gc gs alayout layout M K batches A WA row j Match Wa Rr ltac:(lia)).
  - intros j J;rewrite (Eb j J);exact (gpcb_b_words gc gs alayout layout M K batches B WB row col j Match Wb Rr Cc ltac:(lia)).
Qed.

(** Leading zero terms: the chain over [L] leading zero terms and [kact] terms is the chain over the [kact] terms. *)
Theorem gt_bchain_lead : forall gc gc' alayout layout M K L N batches (A B:nat->Z) kact r c,
  gpc_boperands gc alayout layout M K batches -> gpc_boperands gc' alayout layout M (K+L) batches ->
  gt_columns gc=N -> gt_columns gc'=N -> kact<=K -> r<batches*M -> c<N ->
  gt_chain gc' (presplit_lead alayout (batches*M) K L A) (presplit_lead layout (batches*N) K L B) (L+kact) r c=
  gt_chain gc A B kact r c.
Proof.
  intros gc gc' alayout layout M K L N batches A B kact r c O O' Cs Cs' Kact Rr Cc.
  pose proof (gpcb_batch_lt M batches r (gpcb_positive _ _ _ _ _ _ O) Rr) as Bt.
  assert (Row:r/M*N+c<batches*N) by nia.
  pose proof (gpcb_a_valid _ _ _ _ _ _ O) as VA;pose proof (gpcb_b_valid _ _ _ _ _ _ O) as VB.
  assert (Aw:forall j,j<K+L -> presplit_lead alayout (batches*M) K L A (gt_a_index gc' r j)=
    if Nat.ltb j L then 0%Z else A (gt_a_index gc r (j-L))).
  { intros j J;rewrite <-(gpcb_a _ _ _ _ _ _ O' (presplit_lead alayout (batches*M) K L A) r j Rr J).
    rewrite presplit_lead_operand by assumption.
    destruct (Nat.ltb_spec j L);[reflexivity|rewrite (gpcb_a _ _ _ _ _ _ O A r (j-L) Rr ltac:(lia));reflexivity]. }
  assert (Bw:forall j,j<K+L -> presplit_lead layout (batches*N) K L B (gt_b_index gc' r j c)=
    if Nat.ltb j L then 0%Z else B (gt_b_index gc r (j-L) c)).
  { intros j J;rewrite <-(gpcb_b _ _ _ _ _ _ O' (presplit_lead layout (batches*N) K L B) r c j Rr ltac:(lia) J),Cs'.
    rewrite presplit_lead_operand by assumption.
    destruct (Nat.ltb_spec j L);[reflexivity|].
    rewrite <-Cs,(gpcb_b _ _ _ _ _ _ O B r c (j-L) Rr ltac:(lia) ltac:(lia));reflexivity. }
  unfold gt_chain;rewrite seq_app,fold_left_app.
  rewrite gpc_fold_zero.
  2:{ intros j In;apply in_seq in In;cbv beta.
      rewrite Aw,Bw by lia.
      assert (T:Nat.ltb j L=true) by (apply Nat.ltb_lt;lia);rewrite T.
      unfold gt_step;rewrite (gpcb_split _ _ _ _ _ _ O');exact gpc_zero_step. }
  replace (0+L) with (L+0) by lia;apply gpc_fold_shift;intros acc j _ J;cbv beta.
  rewrite Aw,Bw by lia.
  assert (T:Nat.ltb (L+j) L=false) by (apply Nat.ltb_ge;lia);rewrite T.
  replace (L+j-L) with j by lia.
  unfold gt_step;rewrite (gpcb_split _ _ _ _ _ _ O),(gpcb_split _ _ _ _ _ _ O');reflexivity.
Qed.
Theorem gps_bchain_presplit_lead : forall gc gc' gs alayout layout M K L batches (A B WA WB:nat->Z) kact r c,
  gpc_boperands gc alayout layout M K batches -> gpc_bmatches gc' gs alayout layout M (K+L) batches ->
  gt_columns gc=gps_columns gs -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout (batches*M) (K+L) (presplit_lead alayout (batches*M) K L A) WA ->
  presplit_written layout (batches*gps_columns gs) (K+L) (presplit_lead layout (batches*gps_columns gs) K L B) WB ->
  kact<=K -> r<batches*M -> c<gps_columns gs ->
  gps_bchain gs WA WB (L+kact) r c=gt_chain gc A B kact r c.
Proof.
  intros gc gc' gs alayout layout M K L batches A B WA WB kact r c O Match Cs Av Bv Wa Wb Kact Rr Cc.
  rewrite (gps_bchain_presplit gc' gs alayout layout M (K+L) batches _ _ WA WB (L+kact) r c Match
    (presplit_lead_valid _ _ _ _ _ Av) (presplit_lead_valid _ _ _ _ _ Bv) Wa Wb ltac:(lia) Rr Cc).
  exact (gt_bchain_lead gc gc' alayout layout M K L _ batches A B kact r c O (gpcb_caller _ _ _ _ _ _ _ Match) Cs
    (gpcb_columns _ _ _ _ _ _ _ Match) Kact Rr Cc).
Qed.
(** Every word a batched pre-split run over [L + kact] terms publishes is the
    split chain over [A] and [B] and [kact] terms, or both are finite and
    within the split budget of the [(L + kact)]-term GEMM over the padded
    operands. *)
Theorem wpc_boutputs_caller_lead : forall params gc gc' gs alayout layout M K L batches (A B WA WB:nat->Z) rows kact state,
  gpc_boperands gc alayout layout M K batches -> gpc_bmatches gc' gs alayout layout M (K+L) batches ->
  gt_columns gc=gps_columns gs -> tc_words_valid A -> tc_words_valid B ->
  presplit_written alayout (batches*M) (K+L) (presplit_lead alayout (batches*M) K L A) WA ->
  presplit_written layout (batches*gps_columns gs) (K+L) (presplit_lead layout (batches*gps_columns gs) K L B) WB ->
  kact<=K -> rows<=batches*M ->
  wps_boutputs_related params (wpl_shape gs rows (L+kact)) gs WA WB (wgg_pad (L+kact)) (L+kact) state ->
  forall index word,In (index,word) (wg_log state) ->
  exists row col,row<rows /\ col<gps_columns gs /\ index=row*gps_columns gs+col /\
    tc_output_related (wsg_output_budget params gc' (presplit_lead alayout (batches*M) K L A)
      (presplit_lead layout (batches*gps_columns gs) K L B) (L+kact) row col) (gt_chain gc A B kact row col) word.
Proof.
  intros params gc gc' gs alayout layout M K L batches A B WA WB rows kact state O Match Cs Av Bv Wa Wb Kact Rows Rel
    index word In.
  destruct (Rel index word In) as [row [col [R [C [E X]]]]].
  change (wg_rows (wpl_shape gs rows (L+kact))) with rows in R.
  change (wg_cols (wpl_shape gs rows (L+kact))) with (gps_columns gs) in C.
  rewrite (wpc_bbudget params gc' gs alayout layout M (K+L) batches _ _ WA WB rows (L+kact) row col Match
    (presplit_lead_valid _ _ _ _ _ Av) (presplit_lead_valid _ _ _ _ _ Bv) Wa Wb ltac:(lia) ltac:(lia) C) in X.
  rewrite (gps_bchain_presplit_lead gc gc' gs alayout layout M K L batches A B WA WB kact row col O Match Cs Av Bv Wa Wb
    Kact ltac:(lia) C) in X.
  exists row,col;split;[exact R|split;[exact C|split;[exact E|exact X]]].
Qed.

(** ** The batched layouts of the pipeline (L1 #3)
    A batched row-major A ([PresplitRows] over the flattened rows: A stored
    [batches x M x K]) or transposed A ([PresplitBatchColumns M]: A stored
    [batches x K x M], the batched transposed A of #457), and B batched TN
    ([PresplitRows] over the [batches * N] rows: B stored [batches x N x K])
    or NN ([PresplitBatchColumns N]: B stored [batches x K x N]); a split
    shape with [M] rows per batch and [N*K] B words per batch reads them as
    the stage does. *)
Definition gpc_batched_a_layoutb (gc:gt_shape) alayout (M K:nat) := match alayout with
  | PresplitRows=>negb (gt_a_transposed (gt_operands gc)) && negb (gt_a_batched (gt_operands gc)) && Nat.eqb (gt_pitch gc) K
  | PresplitColumns=>false
  | PresplitBatchColumns G=>gt_a_transposed (gt_operands gc) && gt_a_batched (gt_operands gc) && Nat.eqb (gt_pitch gc) M &&
    Nat.eqb G M && Nat.eqb (gt_a_batch_stride (gt_operands gc)) (K*M) end.
Definition gpc_batched_b_layoutb (gc:gt_shape) layout (K:nat) := match layout with
  | PresplitRows=>gt_b_transposed (gt_operands gc) && Nat.eqb (gt_b_pitch (gt_operands gc)) K
  | PresplitColumns=>false
  | PresplitBatchColumns G=>negb (gt_b_transposed (gt_operands gc)) && Nat.eqb G (gt_columns gc) end.
Theorem gpc_boperands_intro : forall gc alayout layout M K batches,
  gt_arith gc=GtSplitTf32 -> gt_batch_rows (gt_operands gc)=M -> 0<M ->
  gt_batch_stride (gt_operands gc)=gt_columns gc*K -> 0<gt_columns gc ->
  gpc_batched_a_layoutb gc alayout M K=true -> gpc_batched_b_layoutb gc layout K=true ->
  gpc_boperands gc alayout layout M K batches.
Proof.
  intros gc alayout layout M K batches Split Rows Positive Stride Columns ALayout Layout.
  destruct M as [|m];[lia|].
  constructor;try assumption.
  - destruct alayout as [| |G];cbn in ALayout;try discriminate;[exact I|cbn].
    repeat rewrite Bool.andb_true_iff in ALayout;destruct ALayout as [[_ E] _];apply Nat.eqb_eq in E;lia.
  - destruct layout as [| |G];cbn in Layout;try discriminate;[exact I|cbn].
    apply Bool.andb_true_iff in Layout as [_ E];apply Nat.eqb_eq in E;lia.
  - intros A r k _ _;unfold presplit_operand,gt_a_index.
    destruct alayout as [| |G];cbn in ALayout;try discriminate;repeat rewrite Bool.andb_true_iff in ALayout.
    + destruct ALayout as [[At Ab] P];apply Bool.negb_true_iff in At,Ab;apply Nat.eqb_eq in P.
      rewrite At,Ab,P;reflexivity.
    + destruct ALayout as [[[[At Ab] P] E] S];apply Nat.eqb_eq in P,E,S;subst G;rewrite At,Ab,P,Rows,S;cbv iota.
      f_equal;nia.
  - intros B r c k R C Kk;unfold gt_b_index,gt_b_inner;rewrite Rows;cbv iota;rewrite Stride.
    pose proof (Nat.mod_upper_bound r (S m) ltac:(lia)).
    destruct layout as [| |G];cbn in Layout;try discriminate;unfold presplit_operand.
    + apply Bool.andb_true_iff in Layout as [T P];apply Nat.eqb_eq in P;rewrite T,P;cbv iota;f_equal;nia.
    + apply Bool.andb_true_iff in Layout as [T E];apply Bool.negb_true_iff in T;apply Nat.eqb_eq in E;subst G;rewrite T;
        cbv iota.
      assert (D:(r/S m*gt_columns gc+c)/gt_columns gc=r/S m) by (symmetry;apply (Nat.div_unique _ _ _ c);lia).
      assert (Mo:(r/S m*gt_columns gc+c) mod gt_columns gc=c) by (symmetry;apply (Nat.mod_unique _ _ (r/S m));lia).
      rewrite D,Mo;f_equal;nia.
Qed.
