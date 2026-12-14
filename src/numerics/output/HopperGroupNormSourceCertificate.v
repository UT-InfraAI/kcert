(** Numerical relation for the admitted #37 source views. The result of the
    original transposed contraction is compared with the exact dot product
    of the original operands, before any staging or TF32 operand rounding. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.ZArith Reals.Reals Lia Lra.
From Kcert.Spec.machine Require Import OrderedTileGemm Tf32MmaContraction.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicySums PolicyOperations PolicyChains.
From Kcert.Spec.profiles.h100_v0 Require Import Division Rsqrt HardwareArithmetic.
From Kcert.Spec.target Require Import TmaBulkStore.
From Kcert.Analyses.numerics Require Import WgmmaRnaGroupNormArithmetic
  HopperGroupNormCertificate HopperGroupNormPrefix.
From Kcert.Analyses.wgmma Require Import HopperVectorGroupNorm.
From Kcert.Numerics.output Require Import WgmmaRnaGroupNormRefinement WgmmaFoldPipeline.
Import ListNotations.
Open Scope R_scope.

Definition hgn_source_dot (A B:nat->Z) (k row column:nat) :=
  policy_sum k (fun i=> fp32_word_real (A (row*k+i)%nat)*fp32_word_real (B (column*k+i)%nat)).

Lemma hgn_dyadic_dot_transport : forall n (x w rounded_x rounded_w:nat->R),
  (forall k,(k<n)%nat ->
    Rabs (x k-rounded_x k)<=1/33554432 /\ Rabs (w k-rounded_w k)<=1/1073741824 /\
    Rabs (rounded_x k)<=1 /\ Rabs (w k)<=1/32) ->
  Rabs (policy_sum n (fun i=>x i*w i)-policy_sum n (fun i=>rounded_x i*rounded_w i))
    <= INR n/536870912.
Proof.
  intros n x w rx rw Ranges.
  assert (Rearrange:forall m,
    policy_sum m (fun i=>x i*w i)-policy_sum m (fun i=>rx i*rw i)=
    policy_sum m (fun i=>(x i-rx i)*w i+rx i*(w i-rw i))).
  { induction m;cbn [policy_sum];[ring|rewrite <-IHm;ring]. }
  rewrite Rearrange.
  replace (INR n/536870912) with (INR n*(1/536870912)) by (unfold Rdiv;ring).
  rewrite <-policy_sum_const.
  apply policy_sum_abs_le;intros k K;destruct (Ranges k K) as [X [W [RX B]]].
  pose proof (hgn_product_limit _ _ _ _ X B).
  pose proof (hgn_product_limit _ _ _ _ RX W).
  pose proof (Rabs_triang ((x k-rx k)*w k) (rx k*(w k-rw k))).
  unfold Rdiv in *;lra.
Qed.

Lemma hgn_source_dot_range : forall A B row col k,
  (forall i,(i<k)%nat -> hgn_bound (A (row*k+i)%nat) 1) ->
  (forall i,(i<k)%nat -> hgn_bound (B (col*k+i)%nat) (1/32)) ->
  Rabs (hgn_source_dot A B k row col)<=INR k/32.
Proof.
  intros A B row col k Ab Bb;unfold hgn_source_dot.
  set (term:=fun i=>fp32_word_real (A (row*k+i)%nat)*fp32_word_real (B (col*k+i)%nat)).
  replace (INR k/32) with (INR k*(1/32)) by (unfold Rdiv;ring).
  rewrite <-policy_sum_const.
  apply policy_sum_abs_le;intros i K;unfold term.
  replace (1/32) with (1*(1/32)) by ring.
  apply hgn_product_limit;[apply (Ab i K)|apply (Bb i K)].
Qed.

Lemma hgn_fixture_contraction_bound : forall A B row col c,
  (forall i,(i<1024)%nat -> hgn_bound (A (row*1024+i)%nat) 1) ->
  (forall i,(i<1024)%nat -> hgn_bound (B (col*1024+i)%nat) (1/32)) ->
  hgn_bound c 4 -> Rabs (fp32_word_real c-hgn_source_dot A B 1024 row col)<=36.
Proof.
  intros A B row col c AR BR [_ CR].
  pose proof (hgn_source_dot_range A B row col 1024 AR BR) as Dot.
  assert (Count:INR 1024=1024) by (rewrite INR_IZR_INZ;reflexivity).
  rewrite Count in Dot.
  pose proof (Rabs_triang (fp32_word_real c) (-hgn_source_dot A B 1024 row col)) as Total.
  rewrite Rabs_Ropp in Total;unfold Rminus;unfold Rdiv in Dot;lra.
Qed.

Definition hgn_group_channel column member := (wgn_channel_group column+member mod 64)%nat.
Definition hgn_group_word columns row column (view:nat->Z) member :=
  view (row*columns+hgn_group_channel column member)%nat.
Definition hgn_group_bias column (view:nat->Z) member := view (hgn_group_channel column member).
Definition hgn_group_dots A B k row column member := hgn_source_dot A B k row (hgn_group_channel column member).

Definition hgn_group_scope ops columns row (C bias extra:nat->Z) :=
  forall column,(column<columns)%nat ->
  hgn_prefix_in_range ops (C (row*columns+column)%nat) (bias column) (extra column).

Definition hgn_input_ranges rows columns (A B:nat->Z) :=
  (forall i,(i<rows*1024)%nat -> hgn_bound (A i) 1) /\
  (forall i,(i<columns*1024)%nat -> hgn_bound (B i) (1/32)).

Definition hgn_row_dot_range A B (C:nat->Z) columns row budget :=
  forall column,(column<columns)%nat ->
    Rabs (fp32_word_real (C (row*columns+column)%nat)-hgn_source_dot A B 1024 row column)<=budget.

Lemma hgn_source_input_budget : forall ops A B C bias extra rows columns row,
  (row<rows)%nat -> hgn_input_ranges rows columns A B ->
  hgn_group_scope ops columns row C bias extra -> hgn_row_dot_range A B C columns row 36.
Proof.
  intros ops A B C bias extra rows columns row Row [AR BR] Scope j J.
  exact (hgn_fixture_contraction_bound A B row j (C (row*columns+j)%nat)
    (fun k K=>AR (row*1024+k)%nat ltac:(lia))
    (fun k K=>BR (j*1024+k)%nat ltac:(lia)) (proj1 (Scope j J))).
Qed.

Theorem hgn_active_source_group_error : forall hw rcp lg2 S ops A B C bias extra gamma beta rows columns row column dot_error,
  (forall l,(hgn_depth (hgn_tree S l)<=10)%nat) ->
  (row<rows)%nat -> (column<columns)%nat -> (columns mod 64=0)%nat ->
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  hgn_row_dot_range A B C columns row dot_error ->
  hgn_group_scope ops columns row C bias extra ->
  hgn_bound (gamma column) 8 -> hgn_bound (beta column) 8 ->
  let member:=(column mod 64)%nat in
  let lane:=hgn_owner S member in
  let c:=hgn_group_word columns row column C in
  let b:=hgn_group_bias column bias in
  let e:=hgn_group_bias column extra in
  let dot:=hgn_group_dots A B 1024 row column in
  let words i:=wgrn_prefix ops (c i) (b i) (e i) in
  let ideal i:=hgn_ideal_prefix (dot i) (b i) (e i) in
  let errors i:=hgn_prefix_error ops (c i) (b i) (e i) (dot i) dot_error in
  h100_rsqrt_fp32_normal (hgn_shifted S words lane) ->
  hgn_bound (wgrn_rsqrt ops (hgn_shifted S words lane)) 8 ->
  policy_finite (hgn_output S ops words lane member (gamma column) (beta column)) /\
  Rabs (fp32_word_real (hgn_output S ops words lane member (gamma column) (beta column))-
    hgn_ideal_group_output ideal member (gamma column) (beta column))<=
    hgn_output_budget S ops words ideal errors lane member (gamma column) (beta column).
Proof.
  intros hw rcp lg2 S ops A B C bias extra gamma beta rows columns row column dot_error Depth Row Col Multiple Ex Div Sqrt
    Dot Scope Gain Offset member lane c b e dot words ideal errors Range Inv.
  assert (Live:forall i,(hgn_group_channel column i<columns)%nat).
  { intros i;unfold hgn_group_channel;apply wgn_group_fits;try assumption;apply Nat.mod_upper_bound;lia. }
  assert (Local:forall i,hgn_prefix_in_range ops (c i) (b i) (e i)).
  { intros i;exact (Scope _ (Live i)). }
  apply (hgn_original_group_bound hw rcp lg2 S ops c b e dot (fun _=>dot_error) lane member (gamma column) (beta column));
    try assumption.
  intros i;exact (Dot _ (Live i)).
Qed.

Definition hvg_group_source_word ops columns row column (C bias extra gamma beta:nat->Z) :=
  let member:=(column mod 64)%nat in
  let lane:=hgn_owner hgn_vector_schedule member in
  let words i:=wgrn_prefix ops (hgn_group_word columns row column C i)
    (hgn_group_bias column bias i) (hgn_group_bias column extra i) in
  hgn_output hgn_vector_schedule ops words lane member (gamma column) (beta column).

Definition hvg_tail_source_output ops rows C bias extra gamma beta (initial:nat->Z) i :=
  if (i <? rows*4096)%nat then hvg_group_source_word ops 4096 (i/4096)%nat (i mod 4096)%nat
    C bias extra gamma beta else initial i.

Lemma hvg_tail_source_output_live : forall ops rows row column C bias extra gamma beta initial,
  (row<rows)%nat -> (column<4096)%nat ->
  hvg_tail_source_output ops rows C bias extra gamma beta initial (row*4096+column)%nat=
  hvg_group_source_word ops 4096 row column C bias extra gamma beta.
Proof.
  intros ops rows row column C bias extra gamma beta initial R Cn.
  unfold hvg_tail_source_output.
  assert (Index:(row*4096+column <? rows*4096)%nat=true) by (apply Nat.ltb_lt;lia).
  rewrite Index.
  replace (row*4096+column)%nat with (column+row*4096)%nat by lia.
  rewrite Nat.Div0.mod_add,Nat.mod_small,Nat.div_add,Nat.div_small by lia.
  rewrite Nat.add_0_l;reflexivity.
Qed.

Lemma hvg_tail_source_output_inactive : forall ops rows C bias extra gamma beta initial i,
  (rows*4096<=i)%nat ->
  hvg_tail_source_output ops rows C bias extra gamma beta initial i=initial i.
Proof.
  intros ops rows C bias extra gamma beta initial i Inactive;unfold hvg_tail_source_output.
  apply Nat.ltb_ge in Inactive;rewrite Inactive;reflexivity.
Qed.

Lemma hvg_source_vector_site : forall rows row column,
  (row<rows)%nat -> (column<4096)%nat ->
  let group:=(row*64+column/64)%nat in
  let lane:=hgn_owner hgn_vector_schedule (column mod 64)%nat in
  (group<rows*64)%nat /\ (lane<16)%nat /\
  hvg_flat_column group lane (column mod 64 mod 4)%nat=(row*4096+column)%nat.
Proof.
  intros rows row column Row Column group lane.
  unfold group,lane,hvg_flat_column,hvg_local_column.
  change ((row*64+column/64<rows*64)%nat /\ (column mod 64/4<16)%nat /\
    (64*(row*64+column/64)+(4*(column mod 64/4)+column mod 64 mod 4)=row*4096+column)%nat).
  pose proof (Nat.div_mod column 64 ltac:(lia)).
  pose proof (Nat.mod_upper_bound column 64 ltac:(lia)).
  pose proof (Nat.div_mod (column mod 64) 4 ltac:(lia)).
  lia.
Qed.

Definition hvg_ordered_source_words (shape:gt_shape) A B i :=
  gt_chain shape A B 1024 (i/4096)%nat (i mod 4096)%nat.

(** This model consumes the output of the existing ordered FP32 tile
    refinement. The vector lane's word has the sixteen-lane arithmetic
    certificate and its exact source site from [hvg_source_vector_site]. *)
Theorem hvg_publish_ordered_source_group_error : forall hw rcp lg2 ops shape A B C bias extra gamma beta
  rows row column initial dot_error,
  (row<rows)%nat -> (column<4096)%nat ->
  (forall i,(i<rows*4096)%nat -> C i=hvg_ordered_source_words shape A B i) ->
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  hgn_row_dot_range A B C 4096 row dot_error ->
  hgn_group_scope ops 4096 row (hvg_ordered_source_words shape A B) bias extra ->
  hgn_bound (gamma column) 8 -> hgn_bound (beta column) 8 ->
  let member:=(column mod 64)%nat in
  let lane:=hgn_owner hgn_vector_schedule member in
  let cw:=hgn_group_word 4096 row column C in
  let b:=hgn_group_bias column bias in let e:=hgn_group_bias column extra in
  let dot:=hgn_group_dots A B 1024 row column in
  let V i:=hgn_ideal_prefix (dot i) (b i) (e i) in
  let W i:=wgrn_prefix ops (cw i) (b i) (e i) in
  let E i:=hgn_prefix_error ops (cw i) (b i) (e i) (dot i) dot_error in
  h100_rsqrt_fp32_normal (hgn_shifted hgn_vector_schedule W lane) ->
  hgn_bound (wgrn_rsqrt ops (hgn_shifted hgn_vector_schedule W lane)) 8 ->
  let result:=hvg_tail_source_output ops rows C bias extra gamma beta initial (row*4096+column)%nat in
  policy_finite result /\ Rabs (fp32_word_real result-hgn_ideal_group_output V member (gamma column) (beta column))<=
    hgn_output_budget hgn_vector_schedule ops W V E lane member (gamma column) (beta column).
Proof.
  intros hw rcp lg2 ops shape A B C bias extra gamma beta rows row column initial dot_error R Col Source
    Ex Div Sqrt Dot Scope Gain Offset member lane cw b e dot V W E Range Inverse result.
  assert (Scopes:hgn_group_scope ops 4096 row C bias extra).
  { intros j J;rewrite Source by lia;apply Scope,J. }
  pose proof (hgn_active_source_group_error hw rcp lg2 hgn_vector_schedule ops A B C bias extra
    gamma beta rows 4096 row column dot_error hgn_vector_depth R Col eq_refl Ex Div Sqrt Dot Scopes Gain Offset Range Inverse)
    as Bound.
  unfold result;rewrite hvg_tail_source_output_live by assumption.
  exact Bound.
Qed.

Lemma hgn_quad_site_output_word : forall ops columns row column log bias extra gamma beta,
  let local:=(column mod 64)%nat in
  let lane:=hgn_owner hgn_quad_schedule local in
  let words i:=wgrn_prefix ops (hgn_group_word columns row column (wgn_publication_word log) i)
    (hgn_group_bias column bias i) (hgn_group_bias column extra i) in
  hgn_output hgn_quad_schedule ops words lane local (gamma column) (beta column)=
    wgn_epilogue_outputs ops columns log bias extra gamma beta row column.
Proof.
  intros ops columns row column log bias extra gamma beta local lane words.
  assert (Lane:(lane<4)%nat).
  { unfold lane,hgn_quad_schedule,hgn_owner;cbn -[Nat.div Nat.modulo].
    pose proof (Nat.mod_upper_bound local 8 ltac:(lia)).
    apply Nat.Div0.div_lt_upper_bound;lia. }
  rewrite hgn_quad_output_word by exact Lane.
  reflexivity.
Qed.

(** The fused route instantiates the same source-group certificate at the
    original publication sites. The rank-three store writes that certified
    word at its live row/column site and clips the inactive suffix by
    [wgn_preserve_inactive_output]. *)
Theorem wgn_publish_source_group_error : forall hw rcp lg2 native ops columns rows row0 col0 row col
  A B log bias extra gamma beta epochs initial final dot_error,
  h100_tma_bulk_store_conformance native ->
  native epochs initial final ->
  Forall (wgn_group_site_epoch ops columns rows log bias extra gamma beta) epochs ->
  In (wgn_output_epoch ops columns rows row0 col0 log bias extra gamma beta) epochs ->
  (row<64)%nat -> (col<128)%nat -> (row0+row<rows)%nat -> (col0+col<columns)%nat ->
  (columns mod 64=0)%nat ->
  h100_fp32_approx_instructions_conformance hw (fun a b=>wgrn_ex2 ops a=b) rcp lg2 ->
  h100_div_fp32_swish_conformance (fun a b y=>wgrn_div ops a b=y) ->
  h100_rsqrt_fp32_positive_normal_conformance (fun a b=>wgrn_rsqrt ops a=b) ->
  let r:=(row0+row)%nat in let c:=(col0+col)%nat in
  hgn_row_dot_range A B (wgn_publication_word log) columns r dot_error ->
  (forall i,(i<rows*columns)%nat -> exists w,tc_log_word log i=Some w) ->
  (forall i w,In (i,w) log ->
    hgn_prefix_in_range ops w (bias (i mod columns)%nat) (extra (i mod columns)%nat)) ->
  hgn_bound (gamma c) 8 -> hgn_bound (beta c) 8 ->
  let member:=(c mod 64)%nat in
  let lane:=hgn_owner hgn_quad_schedule member in
  let cw:=hgn_group_word columns r c (wgn_publication_word log) in
  let b:=hgn_group_bias c bias in let e:=hgn_group_bias c extra in
  let dot:=hgn_group_dots A B 1024 r c in
  let V i:=hgn_ideal_prefix (dot i) (b i) (e i) in
  let W i:=wgrn_prefix ops (cw i) (b i) (e i) in
  let E i:=hgn_prefix_error ops (cw i) (b i) (e i) (dot i) dot_error in
  h100_rsqrt_fp32_normal (hgn_shifted hgn_quad_schedule W lane) ->
  hgn_bound (wgrn_rsqrt ops (hgn_shifted hgn_quad_schedule W lane)) 8 ->
  let result:=final (r*columns+c)%nat in
  policy_finite result /\ Rabs (fp32_word_real result-hgn_ideal_group_output V member (gamma c) (beta c))<=
    hgn_output_budget hgn_quad_schedule ops W V E lane member (gamma c) (beta c).
Proof.
  intros hw rcp lg2 native ops columns rows row0 col0 row col A B log bias extra gamma beta epochs initial final dot_error
    Native Run All Live R C Ar Ac Multiple Ex Div Sqrt r c Dot Covered Domains Gain Offset
    member lane cw b e dot V W E Range Inverse result.
  assert (Scopes:hgn_group_scope ops columns r (wgn_publication_word log) bias extra).
  { intros j J.
    assert (I:(r*columns+j<rows*columns)%nat) by (unfold r;nia).
    destruct (Covered _ I) as [w Word].
    pose proof (wfold_latest_member _ _ _ Word) as Publishes.
    specialize (Domains _ _ Publishes).
    replace (r*columns+j)%nat with (j+r*columns)%nat in Domains by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small in Domains by assumption.
    unfold wgn_publication_word;rewrite Word;exact Domains. }
  pose proof (hgn_active_source_group_error hw rcp lg2 hgn_quad_schedule ops A B
    (wgn_publication_word log) bias extra gamma beta rows columns r c dot_error hgn_quad_depth Ar Ac Multiple
    Ex Div Sqrt Dot Scopes Gain Offset Range Inverse) as Bound.
  rewrite hgn_quad_site_output_word in Bound.
  unfold result,r,c;rewrite (wgn_publish_live_run native ops columns rows log bias extra gamma beta
    epochs initial final row0 col0 row col Native Run All Live R C Ar Ac).
  exact Bound.
Qed.
