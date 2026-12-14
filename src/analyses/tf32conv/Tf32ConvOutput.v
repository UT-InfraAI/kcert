(** One guarded output of the generalized TF32 convolution machine. The PTX fragment layout delivers to
    every scalar output the eight weights of its own channel and the eight input words of its own slot
    for the instruction step; under the device premise the chained instructions return a finite word
    within [10*steps] allowances of the exact sum of the declared source terms. Contraction indices
    from [K] on are zero on both operands, and outside (padded) terms have a zero input operand: both
    contribute exact zero products. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape.
Import ListNotations.
Open Scope Z_scope.

(** ** Fragment layout *)
Definition tg_left_words s (w:nat->Z) oc st := map (fun c=>tg_a_word s w oc (8*st+c)) (seq 0 8).
Definition tg_right_words s gm (x:nat->Z) tile n st :=
  map (fun k=>if tg_slot_activeb s gm tile n then
    tg_b_word s x (tg_tile_batch s gm tile) (tg_slot_position s gm tile n) (8*st+k) else 0) (seq 0 8).
Theorem tg_step_input_exact : forall s gm w x tile m0 n0 st seed row col,(row<16)%nat -> (col<8)%nat ->
  tg_step_input s gm w x tile m0 n0 st seed row col=
  {|mma_tf32_left:=tg_left_words s w (m0+row) st;mma_tf32_right:=tg_right_words s gm x tile (n0+col) st;
    mma_tf32_accumulator:=seed|}.
Proof.
  intros s gm w x tile m0 n0 st seed row col Row Col;unfold tg_step_input,ptx_mma_input;f_equal.
  - unfold tg_left_words;apply map_ext_in;intros c Hc;apply in_seq in Hc.
    unfold tg_a_register,ptx_a_lane,ptx_a_register.
    pose proof (Nat.div_mod row 8 ltac:(lia)) as Dr;pose proof (Nat.mod_upper_bound row 8 ltac:(lia)).
    pose proof (Nat.div_mod c 4 ltac:(lia)) as Dc;pose proof (Nat.mod_upper_bound c 4 ltac:(lia)).
    assert (Hr:(row/8<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    assert (Hc4:(c/4<2)%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
    rewrite (tc_div_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq ((row mod 8)*4+c mod 4) 4 (row mod 8) (c mod 4)) by lia.
    rewrite (tc_mod_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    rewrite (tc_div_eq (row/8+2*(c/4)) 2 (c/4) (row/8)) by lia.
    f_equal;lia.
  - unfold tg_right_words;apply map_ext_in;intros k Hk;apply in_seq in Hk.
    unfold tg_b_register,ptx_b_lane,ptx_b_register.
    pose proof (Nat.div_mod k 4 ltac:(lia));pose proof (Nat.mod_upper_bound k 4 ltac:(lia)).
    rewrite (tc_div_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    rewrite (tc_mod_eq (col*4+k mod 4) 4 col (k mod 4)) by lia.
    replace (8*st+k mod 4+4*(k/4))%nat with (8*st+k)%nat by lia;reflexivity.
Qed.

(** ** The declared terms of one output: inside terms only *)
Definition tg_weight_word s (w:nat->Z) oc k := tf32_rna_word (w (tg_weight_index s oc k)).
Definition tg_input_word s (x:nat->Z) b p k := tf32_rna_word (x (tg_input_index s b p k)).
Definition tg_term_units s w x b oc p k :=
  if tg_insideb s p k then tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k) else 0.
Definition tg_ideal s w x b oc p := zsum (tg_terms s) (tg_term_units s w x b oc p).
Definition tg_norm s w x b oc p := zsum (tg_terms s) (fun k=>Z.abs (tg_term_units s w x b oc p k)).

Lemma tg_steps_bound : forall s,tg_shape_facts s -> (tg_terms s<=8*tg_steps s)%nat /\ (tg_steps s<=tc_chain_limit)%nat.
Proof.
  intros s Shape;pose proof (tgs_terms _ Shape) as Terms;unfold tg_term_limit in Terms.
  unfold tg_steps,tc_chain_limit.
  pose proof (Nat.div_mod (tg_terms s+7) 8 ltac:(lia));pose proof (Nat.mod_upper_bound (tg_terms s+7) 8 ltac:(lia)).
  split;[lia|];assert ((tg_terms s+7)/8<2305)%nat by (apply Nat.Div0.div_lt_upper_bound;lia);lia.
Qed.

(** The coordinates of an active slot. *)
Open Scope nat_scope.
Lemma tg_active_slot_coordinates : forall s g t n,tg_slot_activeb s g t n=true ->
  let p:=tg_slot_position s g t n in
  tg_pos_d s p=tg_tile_plane s g t /\ tg_pos_h s p=(tg_tile_oh0 s g t+n/tg_cols g)%nat /\
  tg_pos_w s p=(tg_tile_ow0 s g t+n mod tg_cols g)%nat /\
  (n/tg_cols g<tg_trows g)%nat /\ (tg_tile_oh0 s g t+n/tg_cols g<tg_out_h s)%nat /\ (tg_tile_ow0 s g t+n mod tg_cols g<tg_out_w s)%nat.
Proof.
  intros s g t n Active p;unfold tg_slot_activeb in Active;repeat rewrite Bool.andb_true_iff in Active.
  destruct Active as [[R H] W];apply Nat.ltb_lt in R,H,W.
  unfold p,tg_slot_position,tg_pos_d,tg_pos_h,tg_pos_w,tg_tile_oh0,tg_tile_ow0 in *.
  set (pd:=tg_tile_plane s g t);set (ph:=tg_tile_rgroup s g t*tg_trows g+n/tg_cols g);set (pw:=tg_tile_cseg s g t*tg_cols g+n mod tg_cols g).
  fold ph in H;fold pw in W.
  rewrite (tc_div_eq ((pd*tg_out_h s+ph)*tg_out_w s+pw) (tg_out_w s) (pd*tg_out_h s+ph) pw) by lia.
  rewrite (tc_mod_eq ((pd*tg_out_h s+ph)*tg_out_w s+pw) (tg_out_w s) (pd*tg_out_h s+ph) pw) by lia.
  rewrite (tc_div_eq (pd*tg_out_h s+ph) (tg_out_h s) pd ph) by lia.
  rewrite (tc_mod_eq (pd*tg_out_h s+ph) (tg_out_h s) pd ph) by lia.
  repeat split;lia.
Qed.
Open Scope Z_scope.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** A guarded tile's channel block has small weights: every index of every active channel. *)
Lemma tg_guard_channel_weights : forall s gm w x tile m k,tg_guardb s gm w x tile=true -> (m<tg_mblock gm)%nat ->
  (tg_tile_channel s gm tile m<tg_out_channels s)%nat -> (k<tg_terms s)%nat ->
  tc_okb (w (tg_weight_index s (tg_tile_channel s gm tile m) k))=true.
Proof.
  intros s gm w x tile m k Guard M Channel K.
  unfold tg_guardb in Guard;apply Bool.andb_true_iff in Guard as [Weights _].
  unfold tg_block_weights_smallb in Weights;rewrite forallb_forall in Weights.
  specialize (Weights m ltac:(apply in_seq;lia)).
  rewrite (proj2 (Nat.ltb_lt _ _) Channel),forallb_forall in Weights;apply Weights,in_seq;lia.
Qed.
Section Output.
Variable s:tg_shape.
Variable gm:tg_geometry.
Variables w x:nat->Z.
Variables tile m0 n0 row col:nat.
Hypothesis ShapeValid:tg_shape_validb s=true.
Let Shape:=tg_shape_validb_facts s ShapeValid.
Hypothesis WeightsValid:tc_words_valid w.
Hypothesis InputsValid:tc_words_valid x.
Hypothesis Guard:tg_guardb s gm w x tile=true.
Hypothesis Row:(row<16)%nat.
Hypothesis Col:(col<8)%nat.
Let oc:=(m0+row)%nat.
Let n:=(n0+col)%nat.
Hypothesis Channel:(oc<tg_out_channels s)%nat.
Hypothesis Slot:(n<tg_slots gm)%nat.
Hypothesis Active:tg_slot_activeb s gm tile n=true.
Hypothesis Cols:(0<tg_cols gm)%nat.
Let b:=tg_tile_batch s gm tile.
Let p:=tg_slot_position s gm tile n.

(** The weights of the output's channel are small: a guarded tile gives this for its own channels
    ([tg_guard_channel_weights]). *)
Hypothesis WeightsSmall:forall k,(k<tg_terms s)%nat -> tc_okb (w (tg_weight_index s oc k))=true.
Lemma tg_guard_weights_ok : forall k,(k<tg_terms s)%nat -> tc_okb (w (tg_weight_index s oc k))=true.
Proof. exact WeightsSmall. Qed.
Lemma tg_guard_weights : forall k,(k<tg_terms s)%nat -> tc_smallb (w (tg_weight_index s oc k))=true.
Proof. intros k K;pose proof (WeightsSmall k K) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
(** Every inside input word of an active output is in the staged window. *)
Open Scope nat_scope.
Lemma tg_guard_inputs_ok : forall k,(k<tg_terms s)%nat -> tg_insideb s p k=true -> tc_okb (x (tg_input_index s b p k))=true.
Proof.
  intros k K Inside;unfold tg_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Staged].
  destruct (tg_term_ranges s Shape k K) as [Ic [Kd [Kh Kw]]].
  destruct (tg_active_slot_coordinates s gm tile n Active) as [Pd [Ph [Pw [Br [Bh Bw]]]]];fold p in Pd,Ph,Pw.
  pose proof (tgx_stride _ _ _ _ _ (tgs_w _ Shape)) as Sw.
  unfold tg_staged_smallb in Staged;rewrite forallb_forall in Staged.
  specialize (Staged (tg_term_channel s k) ltac:(apply in_seq;lia));rewrite forallb_forall in Staged.
  specialize (Staged (tg_term_kd s k) ltac:(apply in_seq;lia));rewrite forallb_forall in Staged.
  specialize (Staged (tg_term_kh s k) ltac:(apply in_seq;lia));rewrite forallb_forall in Staged.
  specialize (Staged (n/tg_cols gm) ltac:(apply in_seq;lia)).
  rewrite (proj2 (Nat.ltb_lt _ _) Bh),forallb_forall in Staged.
  set (cn:=n mod tg_cols gm) in *.
  assert (Act:(cn<tg_tile_active_cols s gm tile)%nat).
  { unfold tg_tile_active_cols;pose proof (Nat.mod_upper_bound n (tg_cols gm) ltac:(lia));unfold cn in *;lia. }
  assert (Span:(cn*tg_stride_w s+tg_term_kw s k*tg_dilation_w s<tg_tile_span s gm tile)%nat).
  { unfold tg_tile_span;assert (cn<=tg_tile_active_cols s gm tile-1)%nat by lia.
    assert (cn*tg_stride_w s<=(tg_tile_active_cols s gm tile-1)*tg_stride_w s)%nat by (apply Nat.mul_le_mono_r;lia).
    assert (tg_term_kw s k*tg_dilation_w s<=(tg_kernel_w s-1)*tg_dilation_w s)%nat by (apply Nat.mul_le_mono_r;lia).
    lia. }
  specialize (Staged (cn*tg_stride_w s+tg_term_kw s k*tg_dilation_w s) ltac:(apply in_seq;lia)).
  destruct (tg_insideb_axes s Shape p k Inside) as [Id [Ih Iw]].
  unfold tg_spread_d,tg_spread_h,tg_spread_w in Id,Ih,Iw.
  rewrite Pd in Id;rewrite Ph in Ih;rewrite Pw in Iw.
  replace ((tg_tile_ow0 s gm tile+cn)*tg_stride_w s+tg_term_kw s k*tg_dilation_w s)%nat
    with (tg_tile_ow0 s gm tile*tg_stride_w s+(cn*tg_stride_w s+tg_term_kw s k*tg_dilation_w s))%nat in Iw by nia.
  rewrite Id,Ih,Iw in Staged;cbn [andb] in Staged.
  unfold tg_input_index,tg_spread_d,tg_spread_h,tg_spread_w;rewrite Pd,Ph,Pw.
  replace ((tg_tile_ow0 s gm tile+cn)*tg_stride_w s+tg_term_kw s k*tg_dilation_w s)%nat
    with (tg_tile_ow0 s gm tile*tg_stride_w s+(cn*tg_stride_w s+tg_term_kw s k*tg_dilation_w s))%nat by nia.
  exact Staged.
Qed.
Lemma tg_guard_inputs : forall k,(k<tg_terms s)%nat -> tg_insideb s p k=true -> tc_smallb (x (tg_input_index s b p k))=true.
Proof. intros k K Inside;pose proof (tg_guard_inputs_ok k K Inside) as Ok;apply Bool.andb_true_iff in Ok;tauto. Qed.
Open Scope Z_scope.

Definition tg_pair_term k := if Nat.ltb k (tg_terms s) then tg_term_units s w x b oc p k else 0.
Lemma tg_pair_operands : forall k,
  mma_tf32_operandb (tg_a_word s w oc k)=true /\ mma_tf32_operandb (tg_b_word s x b p k)=true /\
  tc_units (tg_a_word s w oc k)*tc_units (tg_b_word s x b p k)=tg_pair_term k.
Proof.
  intros k;unfold tg_a_word,tg_b_word,tg_pair_term,tg_term_units,tg_weight_word,tg_input_word.
  assert (ChannelB:Nat.ltb oc (tg_out_channels s)=true) by (apply Nat.ltb_lt;exact Channel).
  rewrite ChannelB,Bool.andb_true_r.
  destruct tc_zero_operand as [Zo Zu].
  destruct (Nat.ltb_spec k (tg_terms s)) as [K|K];cbn [andb].
  - pose proof (tg_guard_weights_ok k K) as WOk;apply Bool.andb_true_iff in WOk as [WS WN].
    destruct (tc_small_operand_raw _ (WeightsValid _) WS WN) as [Wo _].
    destruct (tg_insideb s p k) eqn:Inside.
    + pose proof (tg_guard_inputs_ok k K Inside) as XOk;apply Bool.andb_true_iff in XOk as [XS XN].
      destruct (tc_small_operand_raw _ (InputsValid _) XS XN) as [Xo _].
      split;[exact Wo|split;[exact Xo|reflexivity]].
    + split;[exact Wo|split;[exact Zo|unfold tc_units at 2;rewrite Zu;lia]].
  - split;[exact Zo|split;[exact Zo|unfold tc_units;rewrite Zu;reflexivity]].
Qed.

Lemma tg_pair_products : forall st,
  mma_tf32_products (tg_left_words s w oc st) (tg_right_words s gm x tile n st)=
  Some (map (fun c=>tg_pair_term (8*st+c)) (seq 0 8)).
Proof.
  intros st;unfold tg_left_words,tg_right_words;fold b p;rewrite Active.
  rewrite (tc_products_map (fun c=>tg_a_word s w oc (8*st+c)) (fun c=>tg_b_word s x b p (8*st+c))).
  - f_equal;apply map_ext;intros c;destruct (tg_pair_operands (8*st+c)) as [_ [_ E]];exact E.
  - intros c _;destruct (tg_pair_operands (8*st+c)) as [A [B _]];split;assumption.
Qed.

Definition tg_pair s' gm' w' x' tile' oc' n' st := (tg_left_words s' w' oc' st,tg_right_words s' gm' x' tile' n' st).
Lemma tg_chain_products_steps : forall count,
  mma_tf32_chain_products (map (tg_pair s gm w x tile oc n) (seq 0 count))=
  Some (concat (map (fun st=>map (fun c=>tg_pair_term (8*st+c)) (seq 0 8)) (seq 0 count))).
Proof.
  intros count;induction count;[reflexivity|].
  rewrite seq_S,!map_app,concat_app.
  apply mma_tf32_chain_products_app;[exact IHcount|].
  cbn [map];unfold tg_pair;rewrite mma_tf32_chain_products_cons;rewrite tg_pair_products;cbn [mma_tf32_chain_products concat];rewrite ?app_nil_r;reflexivity.
Qed.

Definition tg_step_terms :=
  concat (map (fun st=>map (fun c=>tg_pair_term (8*st+c)) (seq 0 8)) (seq 0 (tg_steps s))).
Lemma tg_padded_sum : forall f,zsum (tg_steps s) (fun st=>zsum 8 (fun c=>if Nat.ltb (8*st+c) (tg_terms s) then f (8*st+c)%nat else 0))=
  zsum (tg_terms s) f.
Proof.
  intros f;destruct (tg_steps_bound s Shape) as [Pad _].
  transitivity (zsum (tg_steps s*8) (fun k=>if Nat.ltb k (tg_terms s) then f k else 0)).
  { rewrite zsum_mul;apply zsum_ext;intros i _;apply zsum_ext;intros j _;cbn beta;
      replace (8*i+j)%nat with (i*8+j)%nat by lia;reflexivity. }
  replace (tg_steps s*8)%nat with (tg_terms s+(tg_steps s*8-tg_terms s))%nat by lia.
  rewrite zsum_add.
  rewrite (zsum_ext (tg_steps s*8-tg_terms s) _ (fun _=>0)).
  - rewrite zsum_zero,Z.add_0_r;apply zsum_ext;intros i I;apply Nat.ltb_lt in I;rewrite I;reflexivity.
  - intros i _;destruct (Nat.ltb_spec (tg_terms s+i) (tg_terms s));[lia|reflexivity].
Qed.
Lemma tg_sum_identity : mma_tf32_sum tg_step_terms=tg_ideal s w x b oc p.
Proof.
  unfold tg_step_terms;rewrite mma_tf32_sum_concat;unfold tg_ideal.
  rewrite <-(tg_padded_sum (tg_term_units s w x b oc p)).
  apply zsum_ext;intros st _;rewrite mma_tf32_sum_map;apply zsum_ext;intros c _;reflexivity.
Qed.
Lemma tg_abs_identity : mma_tf32_abs_sum tg_step_terms=tg_norm s w x b oc p.
Proof.
  unfold tg_step_terms;rewrite mma_tf32_abs_sum_concat;unfold tg_norm.
  rewrite <-(tg_padded_sum (fun k=>Z.abs (tg_term_units s w x b oc p k))).
  apply zsum_ext;intros st _;rewrite mma_tf32_abs_sum_map;apply zsum_ext;intros c _.
  unfold tg_pair_term;destruct (Nat.ltb _ _);reflexivity.
Qed.

Lemma tg_term_bound : forall k,(k<tg_terms s)%nat -> Z.abs (tg_term_units s w x b oc p k)<=2^410.
Proof.
  intros k K;unfold tg_term_units,tg_weight_word,tg_input_word.
  destruct (tg_insideb s p k) eqn:Inside;[|cbn;lia].
  destruct (tc_small_units _ (WeightsValid _) (tg_guard_weights k K)) as [uw [Uw Bw]].
  destruct (tc_small_units _ (InputsValid _) (tg_guard_inputs k K Inside)) as [ux [Ux Bx]].
  unfold tc_units;rewrite Uw,Ux;rewrite Z.abs_mul.
  change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma tg_norm_bound : tg_norm s w x b oc p<=tc_norm_limit.
Proof.
  unfold tg_norm;pose proof (tgs_terms _ Shape) as Terms;unfold tg_term_limit in Terms.
  assert (Each:zsum (tg_terms s) (fun k=>Z.abs (tg_term_units s w x b oc p k))<=zsum (tg_terms s) (fun _=>2^410))
    by (apply zsum_le;intros k K;apply tg_term_bound,K).
  assert (Const:forall m,zsum m (fun _=>2^410)=Z.of_nat m*2^410) by (induction m;[reflexivity|rewrite zsum_succ,IHm;lia]).
  rewrite Const in Each;unfold tc_norm_limit.
  assert (Z.of_nat (tg_terms s)*2^410<=18432*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  change (3*2^423) with (24576*2^410);lia.
Qed.

Lemma tg_native_chain_pairs : forall native steps seed final,
  tg_native_chain native s gm w x tile m0 n0 row col steps seed final ->
  native_pairs_chain native (map (tg_pair s gm w x tile oc n) steps) seed final.
Proof.
  intros native steps seed final Chain;induction Chain;cbn;[constructor|].
  econstructor;[|exact IHChain].
  rewrite (tg_step_input_exact s gm w x tile m0 n0 st seed row col Row Col) in H;exact H.
Qed.
Lemma tg_pairs_native_chain : forall native steps seed final,
  native_pairs_chain native (map (tg_pair s gm w x tile oc n) steps) seed final ->
  tg_native_chain native s gm w x tile m0 n0 row col steps seed final.
Proof.
  intros native steps;induction steps as [|st rest IH];intros seed final Chain;cbn in Chain;inversion Chain;subst.
  - constructor.
  - econstructor;[|apply IH;eassumption].
    rewrite (tg_step_input_exact s gm w x tile m0 n0 st seed row col Row Col);eassumption.
Qed.
Lemma tg_pair_lengths : forall steps,Forall (fun pair=>List.length (fst pair)=8%nat) (map (tg_pair s gm w x tile oc n) steps).
Proof.
  intros steps;apply Forall_forall;intros pair Member;apply in_map_iff in Member as [st [<- _]].
  cbn [fst tg_pair];unfold tg_left_words;rewrite length_map,length_seq;reflexivity.
Qed.

(** Main per-output theorem. *)
Theorem tg_guarded_output_error_at : forall params,tc_profile_admissible params -> forall native value,
  mma_tf32_numerical_conformance params native ->
  tg_native_chain native s gm w x tile m0 n0 row col (seq 0 (tg_steps s)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tg_ideal s w x b oc p)<=tc_budget params (tg_steps s*mma_tf32_rounding_allowances params) (tg_norm s w x b oc p).
Proof.
  intros params Admissible native value Conforming Chain.
  pose proof (tg_native_chain_pairs native _ 0 value Chain) as Pairs.
  pose proof (tg_chain_products_steps (tg_steps s)) as Products;fold tg_step_terms in Products.
  assert (Count:(List.length (map (tg_pair s gm w x tile oc n) (seq 0 (tg_steps s)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;exact (proj2 (tg_steps_bound s Shape)). }
  assert (Norm:mma_tf32_abs_sum tg_step_terms<=tc_norm_limit) by (rewrite tg_abs_identity;exact tg_norm_bound).
  destruct (native_pairs_chain_error_at params Admissible native _ value tg_step_terms Conforming Pairs (tg_pair_lengths _) Products Count Norm)
    as [units [Units Bound]].
  rewrite length_map,length_seq,tg_sum_identity,tg_abs_identity in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem tg_guarded_output_error : forall native value,
  a100_mma_tf32_numerical_conformance native ->
  tg_native_chain native s gm w x tile m0 n0 row col (seq 0 (tg_steps s)) 0 value ->
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tg_ideal s w x b oc p)<=tc_a100_budget (tg_steps s*10) (tg_norm s w x b oc p).
Proof. exact (tg_guarded_output_error_at _ a100_tc_profile_admissible). Qed.
Theorem tg_guarded_output_exists_at : forall params,tc_profile_admissible params -> forall native,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists value,tg_native_chain native s gm w x tile m0 n0 row col (seq 0 (tg_steps s)) 0 value.
Proof.
  intros params Admissible native Conforming Responds.
  pose proof (tg_chain_products_steps (tg_steps s)) as Products;fold tg_step_terms in Products.
  assert (Count:(List.length (map (tg_pair s gm w x tile oc n) (seq 0 (tg_steps s)))<=tc_chain_limit)%nat).
  { rewrite length_map,length_seq;exact (proj2 (tg_steps_bound s Shape)). }
  assert (Norm:mma_tf32_abs_sum tg_step_terms<=tc_norm_limit) by (rewrite tg_abs_identity;exact tg_norm_bound).
  destruct (native_pairs_chain_exists_at params Admissible native _ tg_step_terms Conforming Responds (tg_pair_lengths _) Products Count Norm)
    as [value Chain].
  exists value;apply tg_pairs_native_chain;exact Chain.
Qed.
Theorem tg_guarded_output_exists : forall native,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists value,tg_native_chain native s gm w x tile m0 n0 row col (seq 0 (tg_steps s)) 0 value.
Proof. exact (tg_guarded_output_exists_at _ a100_tc_profile_admissible). Qed.
End Output.
