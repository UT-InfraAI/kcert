(** * Published outputs of the split-TF32 [wgmma] machine (#594, part of #560).
    The machine (spec/machine/WgmmaSplitTf32Contraction.v) is the TF32
    [wgmma] machine on an expanded instance of three times the depth whose
    caller words are the raw words (hi parts) and their FP32 differences
    [w - rna(w)] (lo parts). This file relates a caller of the split GEMM
    source to it:

    - the expanded instance of the caller instance ([wgg_shape], [wgg_a],
      [wgg_b]: K front-padded to [D = 32*max(1, ceil(kact/32))]) stages, at
      expanded term [24*st + 8*p + k], part [p] of the TF32 split of padded
      term [8*st + k] ([wsp_a_rounded], [wsp_b_rounded]);
    - its exact dot and norm are those of the [3*kact] split terms of the
      source ([sg_ideal], [sg_norm], analyses/split_tf32/SplitTf32Output.v):
      the expanded terms regroup by K position, and the padding terms are
      zero ([wsg_ideal_identity], [wsg_norm_identity]);
    - the guard of the expanded instance gives the split source guard
      [sg_smallb] of every active term, so the source chain is within its
      sequential budget of the same exact dot ([sg_source_error]);
    - a tile that fails the guard publishes the split source chain, which is
      the source's [gt_chain] ([wsg_source_value_chain]).

    The expanded-word lemmas ([wx_*], #798) hold for any expanded words of
    spec/machine/WgmmaExpandedTf32Contraction.v, not only the split ones: the
    guard bounds every expanded word ([wx_guard_words]), the exact dot and
    norm regroup in source order after the padding terms ([wx_ideal_regroup],
    [wx_norm_regroup]), and the source chain is the sequential chain of the
    rounded products ([wx_source_chain]).

    The windows of the promoted groups (each a window of the expanded
    instance, [wsp_window_*]) partition the terms ([wsp_partition]). The
    composed output relation, which uses the FP32 chain theorems, is
    analyses/numerics/WgmmaSplitNumerics.v. The profiles admissible at the
    split limits of #444 (3840 instructions over a norm of [30720 * 2^410]
    units, and headroom for the promoted fold; [wsp_profile_admissible])
    include the documented-derived H100 parameters. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm WgmmaTf32Contraction
  WgmmaSplitTf32Contraction WgmmaExpandedTf32Contraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics SplitTf32Numerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaGemmPlan.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics.
Import ListNotations.
Open Scope nat_scope.

(** ** Admissible profiles at the split limits
    Eight products per output, headroom for the chained instructions at the
    split limits of #444 (3840 instructions over [30720 * 2^410] units), and
    headroom for the promoted FP32 fold: at most [wsp_fold_steps] = 80 group
    results (3840 / 48), whose magnitudes sum to at most [wsp_fold_limit]. *)
Definition wsp_fold_steps : nat := 80.
Definition wsp_group_budget params (norm:Z) := tc_budget params (wsp_group*mma_tf32_rounding_allowances params) norm.
Definition wsp_fold_limit params := (sg_norm_limit+Z.of_nat wsp_fold_steps*wsp_group_budget params sg_norm_limit)%Z.
Definition wsp_profile_admissible params :=
  mma_tf32_inner_dimension params=8 /\ tc_headroom_within_at params sg_chain_limit sg_norm_limit /\
  (wsp_fold_limit params+tf32_source_budget wsp_fold_steps (wsp_fold_limit params)<=2^425)%Z.
Theorem wgmma_documented_split_admissible : wsp_profile_admissible wgmma_tf32_documented_parameters.
Proof. split;[reflexivity|split;[split;[unfold sg_norm_limit;lia|vm_compute;discriminate]|vm_compute;discriminate]]. Qed.

(** ** The expanded instance *)
Lemma wsp_decompose : forall st p kk,p<3 -> kk<8 ->
  wsp_part (st*24+(p*8+kk))=p /\ wsp_term (st*24+(p*8+kk))=8*st+kk.
Proof.
  intros st p kk P K;unfold wsp_part,wsp_term.
  assert (M24:(st*24+(p*8+kk)) mod 24=p*8+kk) by (symmetry;apply (Nat.mod_unique _ _ st);lia).
  assert (D24:(st*24+(p*8+kk))/24=st) by (symmetry;apply (Nat.div_unique _ _ _ (p*8+kk));lia).
  assert (M8:(st*24+(p*8+kk)) mod 8=kk) by (symmetry;apply (Nat.mod_unique _ _ (3*st+p));lia).
  assert (D8:(p*8+kk)/8=p) by (symmetry;apply (Nat.div_unique _ _ _ kk);lia).
  rewrite M24,D24,M8,D8;split;reflexivity.
Qed.
Lemma wsp_term_bound : forall s k3,wg_depth s mod 8=0 -> k3<3*wg_depth s -> wsp_term k3<wg_depth s /\ wsp_part k3<3.
Proof.
  intros s k3 M K;unfold wsp_term,wsp_part.
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  pose proof (Nat.div_mod k3 24 ltac:(lia));pose proof (Nat.mod_upper_bound k3 24 ltac:(lia)).
  pose proof (Nat.mod_upper_bound k3 8 ltac:(lia)).
  assert (k3/24<wg_depth s/8) by (apply Nat.Div0.div_lt_upper_bound;lia).
  split;[lia|apply Nat.Div0.div_lt_upper_bound;lia].
Qed.
Lemma wsp_index_split : forall s row k3,k3<3*wg_depth s ->
  wg_index (wsp_shape s) row k3 mod (3*wg_depth s)=k3 /\ wg_index (wsp_shape s) row k3/(3*wg_depth s)=row.
Proof. intros s row k3 K;unfold wg_index;cbn [wsp_shape wg_depth];apply wgg_index_split,K. Qed.
Lemma wsp_a_at : forall s a row k3,k3<3*wg_depth s ->
  wsp_a s a (wg_index (wsp_shape s) row k3)=
  let w:=a (wg_index s row (wsp_term k3)) in if Nat.eqb (wsp_part k3) 0 then wsp_difference w else w.
Proof. intros s a row k3 K;unfold wsp_a;destruct (wsp_index_split s row k3 K) as [M D];rewrite M,D;reflexivity. Qed.
Lemma wsp_b_at : forall s b col k3,k3<3*wg_depth s ->
  wsp_b s b (wg_index (wsp_shape s) col k3)=
  let w:=b (wg_index s col (wsp_term k3)) in if Nat.eqb (wsp_part k3) 1 then wsp_difference w else w.
Proof. intros s b col k3 K;unfold wsp_b;destruct (wsp_index_split s col k3 K) as [M D];rewrite M,D;reflexivity. Qed.
(** The staged operand of an expanded term is part [p] of the TF32 split of its source term. *)
Theorem wsp_a_rounded : forall s a row k3,k3<3*wg_depth s ->
  tf32_rna_word (wsp_a s a (wg_index (wsp_shape s) row k3))=sg_part_a (wsp_part k3) (a (wg_index s row (wsp_term k3))).
Proof.
  intros s a row k3 K;rewrite wsp_a_at by exact K;cbv zeta.
  unfold sg_part_a,gt_split_lo,gt_split_hi,wsp_difference;destruct (Nat.eqb (wsp_part k3) 0);reflexivity.
Qed.
Theorem wsp_b_rounded : forall s b col k3,k3<3*wg_depth s ->
  tf32_rna_word (wsp_b s b (wg_index (wsp_shape s) col k3))=sg_part_b (wsp_part k3) (b (wg_index s col (wsp_term k3))).
Proof.
  intros s b col k3 K;rewrite wsp_b_at by exact K;cbv zeta.
  unfold sg_part_b,gt_split_lo,gt_split_hi,wsp_difference;destruct (Nat.eqb (wsp_part k3) 1);reflexivity.
Qed.
Lemma wsp_a_valid : forall s a,tc_words_valid a -> tc_words_valid (wsp_a s a).
Proof. intros s a V i;unfold wsp_a;cbv zeta;destruct (Nat.eqb _ 0);[apply gm_binary_word_valid|apply V]. Qed.
Lemma wsp_b_valid : forall s b,tc_words_valid b -> tc_words_valid (wsp_b s b).
Proof. intros s b V i;unfold wsp_b;cbv zeta;destruct (Nat.eqb _ 1);[apply gm_binary_word_valid|apply V]. Qed.
(** ** The split machine is the expanded machine at the split words (#798)
    Its caller words, guard, source chain and register values are those of
    spec/machine/WgmmaExpandedTf32Contraction.v at [wsp_xa], [wsp_xb] (each
    by definition: the expanded source step at these words is the split step
    [gt_split_step]), and its runs are runs of that machine. *)
Lemma wsp_xa_valid : forall s a,tc_words_valid a -> forall p row k,floating_raw_valid Binary32 (wsp_xa s a p row k).
Proof. intros s a V p row k;unfold wsp_xa;cbv zeta;destruct (Nat.eqb p 0);[apply gm_binary_word_valid|apply V]. Qed.
Lemma wsp_xb_valid : forall s b,tc_words_valid b -> forall p col k,floating_raw_valid Binary32 (wsp_xb s b p col k).
Proof. intros s b V p col k;unfold wsp_xb;cbv zeta;destruct (Nat.eqb p 1);[apply gm_binary_word_valid|apply V]. Qed.
Lemma wsp_a_expanded : forall s a,wsp_a s a=wx_a s (wsp_xa s a).
Proof. reflexivity. Qed.
Lemma wsp_b_expanded : forall s b,wsp_b s b=wx_b s (wsp_xb s b).
Proof. reflexivity. Qed.
Lemma wsp_guardb_expanded : forall s a b tile,wsp_guardb s a b tile=wx_guardb s (wsp_xa s a) (wsp_xb s b) tile.
Proof. reflexivity. Qed.
Lemma wsp_source_step_expanded : forall s a b row col acc k,
  wsp_source_step s a b row col acc k=wx_source_step (wsp_xa s a) (wsp_xb s b) row col acc k.
Proof. reflexivity. Qed.
Lemma wsp_source_value_expanded : forall s a b row col,
  wsp_source_value s a b row col=wx_source_value s (wsp_xa s a) (wsp_xb s b) row col.
Proof. reflexivity. Qed.
Lemma wsp_tile_values_expanded : forall native s plan a b tile image_a image_b value,
  wsp_tile_values native s plan a b tile image_a image_b value=
  wx_tile_values native s plan (wsp_xa s a) (wsp_xb s b) tile image_a image_b value.
Proof. reflexivity. Qed.
Theorem wsp_run_expanded : forall native s plan grid a b actions start final,
  wsp_run native s plan grid a b actions start final -> wx_run native s plan grid (wsp_xa s a) (wsp_xb s b) actions start final.
Proof.
  intros native s plan grid a b actions start final Run;induction Run as [state|action actions state middle final Step Rest IH].
  - constructor.
  - destruct Step as [bid state image_a image_b value Bid tile Tile Staged Values].
    econstructor;[|exact IH];econstructor;eassumption.
Qed.
Lemma wsp_depth : forall s,wg_depth s mod 8=0 -> wg_depth (wsp_shape s)=wg_steps (wsp_shape s)*8 /\
  wg_steps (wsp_shape s)=3*(wg_depth s/8).
Proof.
  intros s M;unfold wg_steps;cbn [wsp_shape wg_depth].
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  assert (S:3*wg_depth s/8=3*(wg_depth s/8)) by (symmetry;apply (Nat.div_unique _ _ _ 0);lia).
  rewrite S;split;lia.
Qed.

(** ** Regrouping the expanded terms by source position *)
Lemma wsp_regroup : forall (f:nat->nat->Z) depth,depth mod 8=0 ->
  zsum (3*depth) (fun k3=>f (wsp_part k3) (wsp_term k3))=zsum depth (fun k=>zsum 3 (fun p=>f p k)).
Proof.
  intros f depth M.
  pose proof (Nat.div_mod depth 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  set (S0:=depth/8) in *.
  rewrite E;replace (3*(8*S0)) with (S0*24) by lia;replace (8*S0) with (S0*8) by lia.
  rewrite !zsum_mul;apply zsum_ext;intros st _.
  replace 24 with (3*8) by reflexivity;rewrite zsum_mul.
  rewrite zsum_swap;apply zsum_ext;intros kk K;apply zsum_ext;intros p P.
  replace (st*(3*8)+(p*8+kk)) with (st*24+(p*8+kk)) by lia.
  destruct (wsp_decompose st p kk P K) as [Pp Pt];rewrite Pp,Pt;f_equal;lia.
Qed.

(** ** Expanded words (#798)
    The lemmas of this section hold for any expanded words [xa], [xb] of the
    machine of spec/machine/WgmmaExpandedTf32Contraction.v: the split words
    ([wsp_xa], [wsp_xb]) and the words a pre-split kernel loads from its
    workspace. Padding terms ([k < pad]) whose words are all [+0] add nothing
    to the exact dot, its norm and the source chain. *)
Lemma wx_a_at : forall s xa row k3,k3<3*wg_depth s ->
  wx_a s xa (wg_index (wsp_shape s) row k3)=xa (wsp_part k3) row (wsp_term k3).
Proof. intros s xa row k3 K;unfold wx_a;destruct (wsp_index_split s row k3 K) as [M D];rewrite M,D;reflexivity. Qed.
Lemma wx_b_at : forall s xb col k3,k3<3*wg_depth s ->
  wx_b s xb (wg_index (wsp_shape s) col k3)=xb (wsp_part k3) col (wsp_term k3).
Proof. intros s xb col k3 K;unfold wx_b;destruct (wsp_index_split s col k3 K) as [M D];rewrite M,D;reflexivity. Qed.
Lemma wx_a_valid : forall s xa,(forall p row k,floating_raw_valid Binary32 (xa p row k)) -> tc_words_valid (wx_a s xa).
Proof. intros s xa V i;unfold wx_a;cbv zeta;apply V. Qed.
Lemma wx_b_valid : forall s xb,(forall p col k,floating_raw_valid Binary32 (xb p col k)) -> tc_words_valid (wx_b s xb).
Proof. intros s xb V i;unfold wx_b;cbv zeta;apply V. Qed.
(** Part [p] of term [k] is an expanded term. *)
Lemma wx_k3 : forall s k p,wg_depth s mod 8=0 -> k<wg_depth s -> p<3 ->
  exists k3,k3<3*wg_depth s /\ wsp_part k3=p /\ wsp_term k3=k.
Proof.
  intros s k p M K P.
  pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  pose proof (Nat.div_mod k 8 ltac:(lia)) as Ek;pose proof (Nat.mod_upper_bound k 8 ltac:(lia)).
  destruct (wsp_decompose (k/8) p (k mod 8) P ltac:(lia)) as [Pp Pt].
  exists (k/8*24+(p*8+k mod 8));rewrite Pp,Pt;split;[|split;[reflexivity|lia]].
  assert (k/8<wg_depth s/8) by (apply Nat.Div0.div_lt_upper_bound;lia);lia.
Qed.
(** The guard of a tile bounds every expanded word of its active rows and columns. *)
Theorem wx_guard_words : forall s xa xb tile m n,wg_depth s mod 8=0 -> wx_guardb s xa xb tile=true ->
  m<64 -> n<wg_tile_n s -> wg_tile_row s tile+m<wg_rows s -> wg_tile_col s tile+n<wg_cols s ->
  forall p k,p<3 -> k<wg_depth s ->
  wg_operand_okb (xa p (wg_tile_row s tile+m) k)=true /\ wg_operand_okb (xb p (wg_tile_col s tile+n) k)=true.
Proof.
  intros s xa xb tile m n M8 Guard M N R C p k P K.
  destruct (wx_k3 s k p M8 K P) as [k3 [K3 [Pp Pt]]].
  pose proof (wgg_guard_left (wsp_shape s) _ _ tile m Guard M R k3 K3) as Gl.
  pose proof (wgg_guard_right (wsp_shape s) _ _ tile n Guard N C k3 K3) as Gr.
  rewrite wx_a_at in Gl by exact K3;rewrite wx_b_at in Gr by exact K3;rewrite Pp,Pt in Gl,Gr.
  split;[exact Gl|exact Gr].
Qed.
(** The exact product of part [p] of term [k], in units of [2^-298]. *)
Definition wx_term_units (xa xb:nat->nat->nat->Z) row col p k :=
  (tc_units (tf32_rna_word (xa p row k))*tc_units (tf32_rna_word (xb p col k)))%Z.
Definition wx_norm s xa xb row col := wg_norm (wsp_shape s) (wx_a s xa) (wx_b s xb) row col.
Lemma wx_term_units_at : forall s xa xb row col k3,k3<3*wg_depth s ->
  wg_term_units (wsp_shape s) (wx_a s xa) (wx_b s xb) row col k3=wx_term_units xa xb row col (wsp_part k3) (wsp_term k3).
Proof. intros;unfold wg_term_units,wx_term_units;rewrite wx_a_at,wx_b_at by assumption;reflexivity. Qed.
Lemma wx_zero_units : tc_units (tf32_rna_word 0)=0%Z.
Proof. vm_compute;reflexivity. Qed.
(** The expanded terms, regrouped in source order: term [t] is part [t mod 3]
    of source term [pad + t/3], after the padding terms. *)
Theorem wx_regroup : forall s xa xb row col pad (g:Z->Z),wg_depth s mod 8=0 -> g 0%Z=0%Z -> pad<=wg_depth s ->
  (forall p k,p<3 -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  zsum (3*wg_depth s) (fun k3=>g (wg_term_units (wsp_shape s) (wx_a s xa) (wx_b s xb) row col k3))=
  zsum (3*(wg_depth s-pad)) (fun t=>g (wx_term_units xa xb row col (t mod 3) (pad+t/3))).
Proof.
  intros s xa xb row col pad g M8 G0 Pad Zero.
  rewrite (zsum_ext _ _ (fun k3=>g (wx_term_units xa xb row col (wsp_part k3) (wsp_term k3))))
    by (intros k3 K3;rewrite wx_term_units_at by exact K3;reflexivity).
  rewrite (wsp_regroup (fun p k=>g (wx_term_units xa xb row col p k)) _ M8).
  set (n:=wg_depth s-pad);assert (E:wg_depth s=pad+n) by (unfold n;lia);rewrite E,zsum_add.
  rewrite (zsum_ext pad _ (fun _=>0%Z)).
  2:{ intros k K;rewrite (zsum_ext 3 _ (fun _=>0%Z));[apply zsum_zero|].
      intros p P;destruct (Zero p k P K) as [Za Zb];unfold wx_term_units;rewrite Za,Zb,wx_zero_units;exact G0. }
  rewrite zsum_zero,Z.add_0_l.
  replace (3*n) with (n*3) by lia;rewrite zsum_mul;apply zsum_ext;intros j J;apply zsum_ext;intros p P.
  destruct (sg_three_mod j p P) as [Mp Dp];replace (j*3+p) with (3*j+p) by lia;rewrite Mp,Dp;reflexivity.
Qed.
Theorem wx_ideal_regroup : forall s xa xb row col pad,wg_depth s mod 8=0 -> pad<=wg_depth s ->
  (forall p k,p<3 -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wg_ideal (wsp_shape s) (wx_a s xa) (wx_b s xb) row col=
  zsum (3*(wg_depth s-pad)) (fun t=>wx_term_units xa xb row col (t mod 3) (pad+t/3)).
Proof.
  intros s xa xb row col pad M8 Pad Zero;unfold wg_ideal;change (wg_depth (wsp_shape s)) with (3*wg_depth s).
  exact (wx_regroup s xa xb row col pad (fun x=>x) M8 eq_refl Pad Zero).
Qed.
Theorem wx_norm_regroup : forall s xa xb row col pad,wg_depth s mod 8=0 -> pad<=wg_depth s ->
  (forall p k,p<3 -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wx_norm s xa xb row col=zsum (3*(wg_depth s-pad)) (fun t=>Z.abs (wx_term_units xa xb row col (t mod 3) (pad+t/3))).
Proof.
  intros s xa xb row col pad M8 Pad Zero;unfold wx_norm,wg_norm;change (wg_depth (wsp_shape s)) with (3*wg_depth s).
  exact (wx_regroup s xa xb row col pad Z.abs M8 eq_refl Pad Zero).
Qed.
(** The expanded source chain is the sequential FMA chain of its [3*(D - pad)]
    rounded products after the padding steps, in source order. *)
Theorem wx_source_chain : forall s xa xb row col pad,pad<=wg_depth s ->
  (forall p k,p<3 -> k<pad -> xa p row k=0%Z /\ xb p col k=0%Z) ->
  wx_source_value s xa xb row col=
  tf32_chain_word (fun t=>tf32_rna_word (xa (t mod 3) row (pad+t/3))) (fun t=>tf32_rna_word (xb (t mod 3) col (pad+t/3)))
    (3*(wg_depth s-pad)).
Proof.
  intros s xa xb row col pad Pad Zero;unfold wx_source_value,tf32_chain_word.
  set (n:=wg_depth s-pad);assert (E:wg_depth s=pad+n) by (unfold n;lia);rewrite E.
  replace (seq 0 (pad+n)) with (seq 0 pad++seq pad n) by (rewrite <-seq_app;reflexivity).
  rewrite fold_left_app,wgg_fold_zero.
  2:{ intros k Hk;apply in_seq in Hk.
      destruct (Zero 0 k ltac:(lia) ltac:(lia)) as [A0 B0];destruct (Zero 1 k ltac:(lia) ltac:(lia)) as [A1 B1];
        destruct (Zero 2 k ltac:(lia) ltac:(lia)) as [A2 B2].
      unfold wx_source_step;rewrite A0,B0,A1,B1,A2,B2;vm_compute;reflexivity. }
  rewrite wgg_fold_shift;clearbody n;clear E Zero Pad.
  induction n as [|j IH];[reflexivity|].
  rewrite seq_S,fold_left_app,IH.
  replace (3*S j) with (3*j+3) by lia.
  rewrite seq_app,fold_left_app;cbn [seq fold_left Nat.add].
  unfold wx_source_step.
  destruct (sg_three_mod j 0 ltac:(lia)) as [M0 D0];destruct (sg_three_mod j 1 ltac:(lia)) as [M1 D1];
    destruct (sg_three_mod j 2 ltac:(lia)) as [M2 D2].
  rewrite Nat.add_0_r in M0,D0.
  replace (S (3*j)) with (3*j+1) by lia;replace (S (3*j+1)) with (3*j+2) by lia.
  rewrite M0,D0,M1,D1,M2,D2.
  unfold gt_fma_word,fp32_fma_word;reflexivity.
Qed.

(** The split limits of #444 in small literals (a [nat] literal above 5000 is abstracted). *)
Lemma wsp_limits : sg_chain_limit=3*1280 /\ sg_norm_limit=(Z.of_nat (3*(1280*8))*2^410)%Z /\ sg_kact_limit=1280*8.
Proof. split;[vm_compute;reflexivity|split;vm_compute;reflexivity]. Qed.
Lemma wsg_steps_limit : forall kact,kact<=wsp_depth_limit -> wgg_depth kact/8<=1280.
Proof.
  intros kact K;unfold wgg_depth,wsp_depth_limit in *.
  pose proof (Nat.div_mod (kact+31) 32 ltac:(lia));pose proof (Nat.mod_upper_bound (kact+31) 32 ltac:(lia)).
  assert (Nat.max 1 ((kact+31)/32)<=320) by lia.
  replace (32*Nat.max 1 ((kact+31)/32)) with ((4*Nat.max 1 ((kact+31)/32))*8) by lia.
  rewrite Nat.div_mul by lia;lia.
Qed.

(** ** Accumulator promotion
    A group of [count] instructions from step [start] is the TF32 machine on
    a window of the instance: depth [8*count], the words of terms
    [8*start ..], the plan and images shifted by [start]
    ([wsp_window_chain], [wsp_window_staged], [wsp_window_guard]). The
    windows of the groups partition the terms ([wsp_partition]), and the FP32
    fold of the group results is a sequential FMA chain with the constant
    [1.0] ([wsp_promoted] is [tf32_chain_word]). *)
Definition wsp_window (s:wg_shape) (count:nat) : wg_shape :=
  {|wg_rows:=wg_rows s;wg_cols:=wg_cols s;wg_depth:=8*count;wg_tile_n:=wg_tile_n s|}.
Definition wsp_window_word (s:wg_shape) (w:nat->Z) start count (index:nat) : Z :=
  w (wg_index s (index/(8*count)) (8*start+index mod (8*count))).
Definition wsp_window_plan (plan:wg_plan) start : wg_plan :=
  {|wg_plan_a:=fun tile st=>wg_plan_a plan tile (start+st);wg_plan_b:=fun tile st=>wg_plan_b plan tile (start+st)|}.
Definition wsp_window_image (image:nat->Z->Z) start : nat->Z->Z := fun st=>image (start+st).

Lemma wsp_seq_shift : forall start count,seq start count=map (Nat.add start) (seq 0 count).
Proof.
  intros start count;revert start;induction count as [|count IH];intros start;[reflexivity|].
  cbn [seq map];rewrite Nat.add_0_r;f_equal;rewrite IH,(IH 1),map_map;apply map_ext;intros;lia.
Qed.
Lemma wsp_window_chain : forall native plan tile image_a image_b m n start l seed final,
  wg_native_chain native plan tile image_a image_b m n (map (Nat.add start) l) seed final ->
  wg_native_chain native (wsp_window_plan plan start) tile (wsp_window_image image_a start) (wsp_window_image image_b start)
    m n l seed final.
Proof.
  intros native plan tile image_a image_b m n start l;induction l as [|st rest IH];intros seed final Chain;
    inversion Chain;subst;[constructor|].
  econstructor;[exact H1|apply IH;exact H4].
Qed.
Lemma wsp_window_word_at : forall s w start count row k,k<8*count ->
  wsp_window_word s w start count (wg_index (wsp_window s count) row k)=w (wg_index s row (8*start+k)).
Proof.
  intros s w start count row k K;unfold wsp_window_word,wg_index;cbn [wsp_window wg_depth].
  destruct (wgg_index_split _ row k K) as [M D];rewrite M,D;reflexivity.
Qed.
Lemma wsp_window_steps : forall s count,wg_steps (wsp_window s count)=count.
Proof. intros;unfold wg_steps;cbn [wsp_window wg_depth];rewrite Nat.mul_comm;apply Nat.div_mul;lia. Qed.
Lemma wsp_window_tiles : forall s count tile,
  wg_tile_row (wsp_window s count) tile=wg_tile_row s tile /\ wg_tile_col (wsp_window s count) tile=wg_tile_col s tile.
Proof. split;reflexivity. Qed.
Theorem wsp_window_staged : forall s plan a b tile image_a image_b start count,
  wg_depth s=wg_steps s*8 -> start+count<=wg_steps s -> wg_staged s plan a b tile image_a image_b ->
  wg_staged (wsp_window s count) (wsp_window_plan plan start) (wsp_window_word s a start count)
    (wsp_window_word s b start count) tile (wsp_window_image image_a start) (wsp_window_image image_b start).
Proof.
  intros s plan a b tile image_a image_b start count Depth Fit Staged st St.
  rewrite wsp_window_steps in St;destruct (Staged (start+st) ltac:(lia)) as [Sa Sb].
  split;intros r k R K;unfold wsp_window_image,wsp_window_plan;cbn [wg_plan_a wg_plan_b].
  - rewrite Sa by assumption;unfold wg_a_word;cbn [wsp_window wg_rows].
    rewrite wsp_window_word_at by lia;replace (8*(start+st)+k) with (8*start+(8*st+k)) by lia;reflexivity.
  - rewrite Sb by assumption;unfold wg_b_word;cbn [wsp_window wg_cols].
    rewrite wsp_window_word_at by lia;replace (8*(start+st)+k) with (8*start+(8*st+k)) by lia;reflexivity.
Qed.
Theorem wsp_window_guard : forall s a b tile start count,
  8*(start+count)<=wg_depth s -> wg_guardb s a b tile=true ->
  wg_guardb (wsp_window s count) (wsp_window_word s a start count) (wsp_window_word s b start count) tile=true.
Proof.
  intros s a b tile start count Fit Guard.
  unfold wg_guardb;apply Bool.andb_true_iff;split;apply forallb_forall;intros r Hr;apply in_seq in Hr;cbn [wsp_window wg_rows wg_cols wg_tile_n wg_depth] in *.
  - change (wg_tile_row (wsp_window s count) tile) with (wg_tile_row s tile).
    destruct (Nat.ltb_spec (wg_tile_row s tile+r) (wg_rows s)) as [Act|_];[|reflexivity].
    apply forallb_forall;intros k Hk;apply in_seq in Hk;rewrite wsp_window_word_at by lia.
    exact (wgg_guard_left s a b tile r Guard ltac:(lia) Act (8*start+k) ltac:(lia)).
  - change (wg_tile_col (wsp_window s count) tile) with (wg_tile_col s tile).
    destruct (Nat.ltb_spec (wg_tile_col s tile+r) (wg_cols s)) as [Act|_];[|reflexivity].
    apply forallb_forall;intros k Hk;apply in_seq in Hk;rewrite wsp_window_word_at by lia.
    exact (wgg_guard_right s a b tile r Guard ltac:(lia) Act (8*start+k) ltac:(lia)).
Qed.
Lemma wsp_window_terms : forall s a b start count row col k,k<8*count ->
  wg_term_units (wsp_window s count) (wsp_window_word s a start count) (wsp_window_word s b start count) row col k=
  wg_term_units s a b row col (8*start+k).
Proof. intros;unfold wg_term_units;rewrite !wsp_window_word_at by assumption;reflexivity. Qed.

Lemma wsp_zsum_front : forall G (h:nat->Z),zsum (S G) h=(h 0%nat+zsum G (fun g=>h (S g)))%Z.
Proof.
  intros G h;change (S G) with (1+G);rewrite zsum_add;f_equal;unfold zsum;cbn;lia.
Qed.
Lemma wsp_zsum_single_le : forall (G:nat) (h:nat->Z) (g:nat),(forall i:nat,i<G -> (0<=h i)%Z) -> g<G -> (h g<=zsum G h)%Z.
Proof.
  induction G as [|G IH];intros h g Pos Gg;[lia|rewrite zsum_succ].
  destruct (Nat.eq_dec g G) as [->|Ne].
  - pose proof (zsum_nonnegative G h ltac:(intros;apply Pos;lia));lia.
  - pose proof (IH h g ltac:(intros;apply Pos;lia) ltac:(lia));pose proof (Pos G ltac:(lia));lia.
Qed.
Lemma wsp_zsum_minus : forall n (f g:nat->Z),zsum n (fun i=>f i-g i)%Z=(zsum n f-zsum n g)%Z.
Proof. induction n;intros f g;[reflexivity|rewrite !zsum_succ,IHn;lia]. Qed.
Lemma wsp_zsum_const : forall n (c:Z),zsum n (fun _=>c)=(Z.of_nat n*c)%Z.
Proof. induction n;intros c;[reflexivity|rewrite zsum_succ,IHn;lia]. Qed.
(** The windows of the groups partition the terms. *)
Theorem wsp_partition : forall G (f:nat->Z) total,total<=wsp_group*G ->
  zsum G (fun g=>zsum (8*Nat.min wsp_group (total-wsp_group*g)) (fun k=>f (8*(wsp_group*g)+k)))=zsum (8*total) f.
Proof.
  unfold wsp_group;induction G as [|G IH];intros f total Fit.
  - replace total with 0 by lia;reflexivity.
  - rewrite wsp_zsum_front;cbn beta;rewrite Nat.mul_0_r,Nat.sub_0_r.
    destruct (Nat.le_gt_cases total 48) as [Small|Large].
    + rewrite Nat.min_r by exact Small.
      rewrite (zsum_ext G _ (fun _=>0%Z)),zsum_zero,Z.add_0_r.
      * apply zsum_ext;intros;reflexivity.
      * intros g _;replace (Nat.min 48 (total-48*S g)) with 0 by lia;reflexivity.
    + rewrite Nat.min_l by lia.
      specialize (IH (fun i=>f (384+i)) (total-48) ltac:(lia));cbn beta in IH.
      replace (8*total) with (384+8*(total-48)) by lia;rewrite zsum_add,<-IH.
      f_equal;try (apply zsum_ext;intros;reflexivity).
      apply zsum_ext;intros g _;replace (total-48*S g) with (total-48-48*g) by lia.
      apply zsum_ext;intros k _;f_equal;lia.
Qed.

Lemma wsp_one_units : floating_finite_units Binary32 wsp_one=Some (2^149)%Z.
Proof. vm_compute;reflexivity. Qed.
Lemma wsp_promoted_chain_word : forall partial groups,
  wsp_promoted partial groups=tf32_chain_word (fun _=>wsp_one) partial groups.
Proof. reflexivity. Qed.

(** ** The caller instance *)
Lemma wgg_depth_mod8 : forall gs rows kact,wg_depth (wgg_shape gs rows kact) mod 8=0.
Proof.
  intros gs rows kact;unfold wgg_shape;cbn [wg_depth];destruct (wgg_depth_facts kact) as [_ [M _]].
  pose proof (Nat.div_mod (wgg_depth kact) 32 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  rewrite E;replace (32*(wgg_depth kact/32)) with ((4*(wgg_depth kact/32))*8) by lia;apply Nat.Div0.mod_mul.
Qed.
Section Caller.
Variable gs:gt_shape.
Variables A B:nat->Z.
Variables rows kact:nat.
Hypothesis Split:gt_arith gs=GtSplitTf32.
Hypothesis Unbatched:gt_batch_rows (gt_operands gs)=0.
Let s:=wgg_shape gs rows kact.
Let a:=wgg_a gs A kact.
Let b:=wgg_b gs B kact.

Lemma wsg_depth_mod : wg_depth s mod 8=0.
Proof. exact (wgg_depth_mod8 gs rows kact). Qed.
(** Padded term [k] of a row and of a column. *)
Lemma wsg_a_term : forall row k,k<wg_depth s ->
  a (wg_index s row k)=if Nat.ltb k (wgg_pad kact) then 0%Z else A (gt_a_index gs row (k-wgg_pad kact)).
Proof.
  intros row k K;unfold a,wgg_a,wg_index;unfold s,wgg_shape in K|-*;cbn [wg_depth] in K|-*.
  destruct (wgg_index_split _ row k K) as [Mk Dk];cbv zeta;rewrite Mk,Dk;reflexivity.
Qed.
Lemma wsg_b_term : forall col k,k<wg_depth s ->
  b (wg_index s col k)=if Nat.ltb k (wgg_pad kact) then 0%Z else B (gt_b_index gs 0 (k-wgg_pad kact) col).
Proof.
  intros col k K;unfold b,wgg_b,wg_index;unfold s,wgg_shape in K|-*;cbn [wg_depth] in K|-*.
  destruct (wgg_index_split _ col k K) as [Mk Dk];cbv zeta;rewrite Mk,Dk;reflexivity.
Qed.
Lemma wsg_b_index_row : forall row k col,gt_b_index gs row k col=gt_b_index gs 0 k col.
Proof. intros;unfold gt_b_index;rewrite Unbatched;reflexivity. Qed.
Lemma wsg_depth_split : wg_depth s=wgg_pad kact+kact.
Proof. unfold s,wgg_shape;cbn [wg_depth];rewrite wgg_pad_sum;reflexivity. Qed.

(** The term of part [p] at padded position [k]. *)
Definition wsg_pair_units row col p k :=
  (tc_units (sg_part_a p (a (wg_index s row k)))*tc_units (sg_part_b p (b (wg_index s col k))))%Z.
Lemma wsg_pair_units_source : forall row col p k,p<3 -> k<wg_depth s ->
  wsg_pair_units row col p k=if Nat.ltb k (wgg_pad kact) then 0%Z else sg_term gs A B row col (3*(k-wgg_pad kact)+p).
Proof.
  intros row col p k P K;unfold wsg_pair_units;rewrite wsg_a_term,wsg_b_term by exact K.
  destruct (Nat.ltb_spec k (wgg_pad kact)) as [Lo|Hi].
  - destruct (sg_zero_operands p) as [_ [Za [_ Zb]]];rewrite Za;reflexivity.
  - unfold sg_term,sg_src_a,sg_src_b.
    destruct (sg_three_mod (k-wgg_pad kact) p P) as [Mp Dp].
    rewrite Mp,Dp,(wsg_b_index_row row);reflexivity.
Qed.
Lemma wsg_term_units : forall row col k3,k3<3*wg_depth s ->
  wg_term_units (wsp_shape s) (wsp_a s a) (wsp_b s b) row col k3=wsg_pair_units row col (wsp_part k3) (wsp_term k3).
Proof. intros row col k3 K;unfold wg_term_units,wsg_pair_units;rewrite wsp_a_rounded,wsp_b_rounded by exact K;reflexivity. Qed.

Lemma wsg_regroup_source : forall (g:Z->Z) row col,g 0%Z=0%Z ->
  zsum (3*wg_depth s) (fun k3=>g (wsg_pair_units row col (wsp_part k3) (wsp_term k3)))=
  zsum (3*kact) (fun t=>g (sg_term gs A B row col t)).
Proof.
  intros g row col G0.
  rewrite (wsp_regroup (fun p k=>g (wsg_pair_units row col p k)) _ wsg_depth_mod).
  rewrite (zsum_ext _ _ (fun k=>zsum 3 (fun p=>g (if Nat.ltb k (wgg_pad kact) then 0%Z
    else sg_term gs A B row col (3*(k-wgg_pad kact)+p))))).
  2:{ intros k K;apply zsum_ext;intros p P;rewrite wsg_pair_units_source by assumption;reflexivity. }
  rewrite wsg_depth_split,zsum_add.
  rewrite (zsum_ext (wgg_pad kact) _ (fun _=>0%Z)).
  2:{ intros k K;assert (Lt:Nat.ltb k (wgg_pad kact)=true) by (apply Nat.ltb_lt,K);rewrite Lt.
      rewrite (zsum_ext 3 _ (fun _=>0%Z)) by (intros;exact G0);apply zsum_zero. }
  rewrite zsum_zero,Z.add_0_l.
  replace (3*kact) with (kact*3) by lia;rewrite zsum_mul;apply zsum_ext;intros j J;apply zsum_ext;intros p P.
  assert (Ge:Nat.ltb (wgg_pad kact+j) (wgg_pad kact)=false) by (apply Nat.ltb_ge;lia);rewrite Ge.
  f_equal;f_equal;lia.
Qed.
Theorem wsg_ideal_identity : forall row col,
  wg_ideal (wsp_shape s) (wsp_a s a) (wsp_b s b) row col=sg_ideal gs A B kact row col.
Proof.
  intros row col;unfold wg_ideal,sg_ideal;cbn [wsp_shape wg_depth].
  rewrite (zsum_ext _ _ (fun k3=>(fun x:Z=>x) (wsg_pair_units row col (wsp_part k3) (wsp_term k3))))
    by (intros k3 K;apply wsg_term_units,K).
  exact (wsg_regroup_source (fun x=>x) row col eq_refl).
Qed.
Theorem wsg_norm_identity : forall row col,
  wg_norm (wsp_shape s) (wsp_a s a) (wsp_b s b) row col=sg_norm gs A B kact row col.
Proof.
  intros row col;unfold wg_norm,sg_norm;cbn [wsp_shape wg_depth].
  rewrite (zsum_ext _ _ (fun k3=>Z.abs (wsg_pair_units row col (wsp_part k3) (wsp_term k3))))
    by (intros k3 K;rewrite wsg_term_units by exact K;reflexivity).
  exact (wsg_regroup_source Z.abs row col eq_refl).
Qed.

(** The split source chain over the padded instance is the source's chain. *)
Lemma wsg_padding_step : gt_split_step 0 0 0=0%Z.
Proof. vm_compute;reflexivity. Qed.
Theorem wsg_source_value_chain : forall row col,
  wsp_source_value s a b row col=gt_chain gs A B kact row col.
Proof.
  intros row col;unfold wsp_source_value,gt_chain.
  rewrite wsg_depth_split.
  replace (seq 0 (wgg_pad kact+kact)) with (seq 0 (wgg_pad kact)++seq (wgg_pad kact) kact) by (rewrite <-seq_app;reflexivity).
  rewrite fold_left_app,wgg_fold_zero.
  2:{ intros k Hk;apply in_seq in Hk;unfold wsp_source_step.
      assert (Kd:k<wg_depth s) by (rewrite wsg_depth_split;lia).
      rewrite wsg_a_term,wsg_b_term by exact Kd.
      assert (Lt:Nat.ltb k (wgg_pad kact)=true) by (apply Nat.ltb_lt;lia);rewrite Lt;exact wsg_padding_step. }
  rewrite wgg_fold_shift;apply wgg_fold_ext;intros acc j Hj;apply in_seq in Hj;unfold wsp_source_step.
  assert (Kd:wgg_pad kact+j<wg_depth s) by (rewrite wsg_depth_split;lia).
  rewrite wsg_a_term,wsg_b_term by exact Kd.
  assert (Ge:Nat.ltb (wgg_pad kact+j) (wgg_pad kact)=false) by (apply Nat.ltb_ge;lia);rewrite Ge.
  replace (wgg_pad kact+j-wgg_pad kact) with j by lia.
  unfold gt_step;rewrite Split,(wsg_b_index_row row);reflexivity.
Qed.

(** The guard of the expanded instance gives the split source guard of every active term. *)
Lemma wsg_k3_raw : forall k p,k<wg_depth s -> p<3 ->
  let k3:=24*(k/8)+8*p+k mod 8 in k3<3*wg_depth s /\ wsp_part k3=p /\ wsp_term k3=k.
Proof.
  intros k p K P k3.
  pose proof wsg_depth_mod as M;pose proof (Nat.div_mod (wg_depth s) 8 ltac:(lia)) as E;rewrite M,Nat.add_0_r in E.
  pose proof (Nat.div_mod k 8 ltac:(lia)) as Ek;pose proof (Nat.mod_upper_bound k 8 ltac:(lia)).
  destruct (wsp_decompose (k/8) p (k mod 8) P ltac:(lia)) as [Pp Pt].
  replace k3 with (k/8*24+(p*8+k mod 8)) by (unfold k3;lia).
  rewrite Pp,Pt;split;[|split;[reflexivity|lia]].
  assert (k/8<wg_depth s/8) by (apply Nat.Div0.div_lt_upper_bound;lia);lia.
Qed.
Theorem wsg_guard_source : forall tile m n,
  wsp_guardb s a b tile=true -> m<64 -> n<wg_tile_n s ->
  wg_tile_row s tile+m<wg_rows s -> wg_tile_col s tile+n<wg_cols s ->
  forall j,j<kact ->
  sg_smallb (A (gt_a_index gs (wg_tile_row s tile+m) j))=true /\
  sg_smallb (B (gt_b_index gs (wg_tile_row s tile+m) j (wg_tile_col s tile+n)))=true.
Proof.
  intros tile m n Guard M N R C j J.
  set (k:=wgg_pad kact+j).
  assert (Kd:k<wg_depth s) by (unfold k;rewrite wsg_depth_split;lia).
  assert (Gl:forall k3,k3<3*wg_depth s ->
    wg_operand_okb (wsp_a s a (wg_index (wsp_shape s) (wg_tile_row s tile+m) k3))=true)
    by (intros k3 K3;exact (wgg_guard_left (wsp_shape s) _ _ tile m Guard M R k3 K3)).
  assert (Gr:forall k3,k3<3*wg_depth s ->
    wg_operand_okb (wsp_b s b (wg_index (wsp_shape s) (wg_tile_col s tile+n) k3))=true)
    by (intros k3 K3;exact (wgg_guard_right (wsp_shape s) _ _ tile n Guard N C k3 K3)).
  assert (Raw:forall p,p<3 -> exists k3,k3<3*wg_depth s /\ wsp_part k3=p /\ wsp_term k3=k)
    by (intros p P;destruct (wsg_k3_raw k p Kd P) as [K3 [Pp Pt]];eexists;split;[exact K3|split;[exact Pp|exact Pt]]).
  assert (At:a (wg_index s (wg_tile_row s tile+m) k)=A (gt_a_index gs (wg_tile_row s tile+m) j)).
  { rewrite wsg_a_term by exact Kd;assert (Ge:Nat.ltb k (wgg_pad kact)=false) by (apply Nat.ltb_ge;unfold k;lia).
    rewrite Ge;unfold k;f_equal;f_equal;lia. }
  assert (Bt:b (wg_index s (wg_tile_col s tile+n) k)=B (gt_b_index gs (wg_tile_row s tile+m) j (wg_tile_col s tile+n))).
  { rewrite wsg_b_term by exact Kd;assert (Ge:Nat.ltb k (wgg_pad kact)=false) by (apply Nat.ltb_ge;unfold k;lia).
    rewrite Ge,(wsg_b_index_row (wg_tile_row s tile+m));unfold k;f_equal;f_equal;lia. }
  destruct (Raw 0 ltac:(lia)) as [d0 [D0 [P0 T0]]];destruct (Raw 1 ltac:(lia)) as [d1 [D1 [P1 T1]]].
  pose proof (Gl d0 D0) as Ald;pose proof (Gl d1 D1) as Alr;pose proof (Gr d0 D0) as Brr;pose proof (Gr d1 D1) as Brd.
  rewrite wsp_a_at in Ald,Alr by assumption;rewrite wsp_b_at in Brr,Brd by assumption;cbv zeta in Ald,Alr,Brr,Brd.
  rewrite P0,T0 in Ald,Brr;rewrite P1,T1 in Alr,Brd;cbn [Nat.eqb] in Ald,Alr,Brr,Brd.
  rewrite At in Ald,Alr;rewrite Bt in Brr,Brd.
  unfold wg_operand_okb in Ald,Alr,Brr,Brd;unfold sg_smallb,wsp_difference in *.
  apply Bool.andb_true_iff in Ald as [Ald _];apply Bool.andb_true_iff in Alr as [Alr _].
  apply Bool.andb_true_iff in Brr as [Brr _];apply Bool.andb_true_iff in Brd as [Brd _].
  rewrite Ald,Alr,Brr,Brd;split;reflexivity.
Qed.

(** The split words of the padding terms are [+0]. *)
Lemma wsg_pad_words : forall p k row col,k<wgg_pad kact -> wsp_xa s a p row k=0%Z /\ wsp_xb s b p col k=0%Z.
Proof.
  intros p k row col K;assert (Kd:k<wg_depth s) by (rewrite wsg_depth_split;lia).
  assert (Lt:Nat.ltb k (wgg_pad kact)=true) by (apply Nat.ltb_lt,K).
  unfold wsp_xa,wsp_xb;rewrite wsg_a_term,wsg_b_term,Lt by exact Kd.
  split;cbv zeta;[destruct (Nat.eqb p 0)|destruct (Nat.eqb p 1)];vm_compute;reflexivity.
Qed.
End Caller.

(** ** The composed output relation *)
Definition wsp_instructions (kact:nat) := 3*(wgg_depth kact/8).
Lemma wsg_shape_valid : forall gs rows kact,0<rows -> 0<gt_columns gs -> kact<=wsp_depth_limit ->
  wsp_shape_validb (wgg_shape gs rows kact)=true.
Proof.
  intros gs rows kact R C K;destruct (wgg_depth_facts kact) as [_ [M [Lo _]]].
  assert (Hi:wgg_depth kact<=wsp_depth_limit).
  { unfold wgg_depth,wsp_depth_limit in *;pose proof (Nat.div_mod (kact+31) 32 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (kact+31) 32 ltac:(lia)).
    assert ((kact+31)/32<=320) by lia;lia. }
  pose proof (wgg_depth_mod8 gs rows kact) as M8;unfold wgg_shape in M8;cbn [wg_depth] in M8.
  unfold wsp_shape_validb,wgg_shape;cbn [wg_tile_n wg_depth wg_rows wg_cols].
  assert (T:wg_tile_n_validb wgg_tile_n=true) by reflexivity.
  assert (E1:Nat.eqb (wgg_depth kact mod 8) 0=true) by (rewrite M8;reflexivity).
  assert (E2:Nat.ltb 0 (wgg_depth kact)=true) by (apply Nat.ltb_lt;lia).
  assert (E3:Nat.leb (wgg_depth kact) wsp_depth_limit=true) by (apply Nat.leb_le,Hi).
  assert (E4:Nat.ltb 0 rows=true) by (apply Nat.ltb_lt,R).
  assert (E5:Nat.ltb 0 (gt_columns gs)=true) by (apply Nat.ltb_lt,C).
  rewrite T,E1,E2,E3,E4,E5;reflexivity.
Qed.

(** The split plan: instruction [j] (K step [j/3], part [j mod 3]) of half [h = (j/3) mod 2]
    reads A slice [2h + 1] (lo) for part 0, else [2h] (hi), and B slice [2h + 1] (lo) for part 1,
    else [2h]: the half stage of 8 K positions holds the hi words at chunk positions [16h .. 16h+7]
    and the lo words at [16h+8 .. 16h+15]. *)
Definition wsp_a_slice (j:nat) := 2*((j/3) mod 2)+(if Nat.eqb (j mod 3) 0 then 1 else 0).
Definition wsp_b_slice (j:nat) := 2*((j/3) mod 2)+(if Nat.eqb (j mod 3) 1 then 1 else 0).
Definition wsp_plan (base:Z) : wg_plan :=
  {|wg_plan_a:=fun _ j=>wgg_a_descriptor base (wsp_a_slice j);wg_plan_b:=fun _ j=>wgg_b_descriptor base (wsp_b_slice j)|}.
Theorem wsp_plan_valid : forall gs rows kact base tile,wgg_base_validb base=true ->
  wg_plan_validb (wsp_shape (wgg_shape gs rows kact)) (wsp_plan base) tile=true.
Proof.
  intros gs rows kact base tile Valid;unfold wg_plan_validb;apply forallb_forall;intros st _.
  cbn [wsp_plan wg_plan_a wg_plan_b wsp_shape wgg_shape wg_tile_n].
  rewrite wgg_a_descriptor_valid,wgg_b_descriptor_valid by exact Valid;reflexivity.
Qed.
(** Every tile has staged images, for any expanded words (#798). *)
Theorem wx_staging_exists : forall gs rows kact base xa xb tile,wgg_base_validb base=true ->
  exists image_a image_b,wg_staged (wsp_shape (wgg_shape gs rows kact)) (wsp_plan base)
    (wx_a (wgg_shape gs rows kact) xa) (wx_b (wgg_shape gs rows kact) xb) tile image_a image_b.
Proof. intros;apply wg_staging_exists,wsp_plan_valid;assumption. Qed.
Theorem wsp_staging_exists : forall gs rows kact base a b tile,wgg_base_validb base=true ->
  exists image_a image_b,wg_staged (wsp_shape (wgg_shape gs rows kact)) (wsp_plan base)
    (wsp_a (wgg_shape gs rows kact) a) (wsp_b (wgg_shape gs rows kact) b) tile image_a image_b.
Proof. intros;apply wg_staging_exists,wsp_plan_valid;assumption. Qed.

