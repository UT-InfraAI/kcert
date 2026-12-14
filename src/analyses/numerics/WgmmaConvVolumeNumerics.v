(** * The guard-free [wgmma] convolution machine of volumetric outputs under the input-range precondition
    (spec/machine/WgmmaConvVolume.v; the volumetric im2col form, L2 #77)

    The per-unit argument of the 2D machine (analyses/numerics/WgmmaConvNumerics.v), generalized to the volumetric
    A words [wcv_unit_a]: the unit instance of a published output reads, at term [k], the template's input word of
    the output's position ([wcv_raw]: [tg_input_index] when the term is inside, [+0] otherwise), so its exact
    ideal and norm are the template's ([tg_ideal], [tg_norm]) at that batch and position ([wcv_ideal_identity],
    [wcv_norm_identity]). Under the caller's input-range precondition ([wcf_words_below], as for
    WgmmaConvPremised) every operand word is its own [tf32_rna_word] and passes the [wgmma] operand guard, so the
    instruction reads exactly the instance's operands ([wcv_staged_wg]) and the guarded chain theorem
    ([wg_guarded_output_error_within]) bounds the native chain; the source chain's bound is [wc_source_error].
    Every word a run of the machine publishes is related to its declared source chain by the conv budget at the
    profile ([wcv_initial_run_outputs_related_at]); [wc_published_related] is the 2D machine's relation, whose
    output index and position are the template's full output order, so it is the same statement. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction
  WgmmaConvVolume.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics WgmmaConvNumerics
  WgmmaConvRange.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaSplitOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope nat_scope.

(** ** The unit instance *)
Definition wcv_slot_liveb s rows t n := Nat.ltb (wcv_batch s (wc_slot_pixel t n)) (tg_active_batches s rows).
Lemma wcv_unit_a_at : forall s rows x t half m k,0<wc_depth s -> k<wc_depth s ->
  wcv_slot_liveb s rows t (64*half+m)=true ->
  wcv_unit_a s rows x t half (wg_index (wc_unit_shape s) m k)=
  wcv_raw s x (wcv_batch s (wc_slot_pixel t (64*half+m))) (wcv_position s (wc_slot_pixel t (64*half+m))) k.
Proof.
  intros s rows x t half m k D K Live;destruct (wc_index_split s m k D K) as [Q R];unfold wcv_unit_a;rewrite Q,R.
  unfold wcv_slot_liveb in Live;rewrite Live;reflexivity.
Qed.
Lemma wcv_slot_live_published : forall s rows t n oc,oc<tg_out_channels s ->
  wcv_batch s (wc_slot_pixel t n)*tg_out_channels s+oc<rows -> wcv_slot_liveb s rows t n=true.
Proof.
  intros s rows t n oc Oc Rows;unfold wcv_slot_liveb,tg_active_batches;apply Nat.ltb_lt.
  set (b:=wcv_batch s (wc_slot_pixel t n)) in *;set (OC:=tg_out_channels s) in *.
  assert (b+1<=(rows+OC-1)/OC) by (apply Nat.div_le_lower_bound;lia).
  lia.
Qed.
Lemma wcv_unit_a_valid : forall s rows x t half,tc_words_valid x -> tc_words_valid (wcv_unit_a s rows x t half).
Proof.
  intros s rows x t half Valid i;unfold wcv_unit_a,wcv_raw.
  destruct (Nat.ltb _ _);[|exact wc_zero_valid].
  destruct (_ && _);[apply Valid|exact wc_zero_valid].
Qed.
Lemma wcv_input_index_bound : forall s rows b p k,
  b<tg_active_batches s rows -> k<tg_terms s -> tg_insideb s p k=true ->
  tg_input_index s b p k<wcf_input_words s rows.
Proof.
  intros s rows b p k B K Inside.
  unfold tg_insideb in Inside.
  apply andb_true_iff in Inside as [DH W];apply andb_true_iff in DH as [D H].
  assert (Channel:tg_term_channel s k<tg_in_channels s).
  { unfold tg_term_channel;unfold tg_terms in K.
    destruct (tg_taps s) as [|taps];[lia|].
    apply Nat.Div0.div_lt_upper_bound;lia. }
  unfold tg_input_index.
  eapply Nat.lt_le_trans;[apply wcf_input_at_bound;assumption|].
  unfold wcf_input_words;apply Nat.mul_le_mono_r;lia.
Qed.

Lemma wcv_unit_a_in_range : forall s rows x t half,wcf_words_below (wcf_input_words s rows) x ->
  forall i,wcf_wordb (wcv_unit_a s rows x t half i)=true.
Proof.
  intros s rows x t half X i;unfold wcv_unit_a,wcv_raw.
  set (b:=wcv_batch s (wc_slot_pixel t (64*half+i/wc_depth s))).
  destruct (Nat.ltb_spec b (tg_active_batches s rows)) as [Live|Dead];[|exact wcf_zero].
  destruct (_ && _) eqn:Read;[|exact wcf_zero].
  apply andb_true_iff in Read as [K Inside];apply Nat.ltb_lt in K.
  apply X,wcv_input_index_bound;assumption.
Qed.

(** ** In range, the raw staged words are the instance's operands and pass its guard *)
Lemma wcv_staged_wg : forall s rows plan w x t half image_a image_b,
  tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wcv_staged s rows plan w x t half image_a image_b ->
  wg_staged (wc_unit_shape s) (wc_unit_plan plan (wc_unit_tile t half)) (wcv_unit_a s rows x t half) (wc_unit_b s w) 0
    image_a image_b.
Proof.
  intros s rows plan w x t half image_a image_b Wv Xv W X Staged st St.
  rewrite wcf_unit_steps in St;destruct (Staged st St) as [Left Right];split.
  - intros m k M Kk;rewrite (Left m k M Kk);unfold wg_a_word.
    assert (R0:wg_tile_row (wc_unit_shape s) 0=0) by (unfold wg_tile_row;rewrite Nat.Div0.div_0_l;lia).
    rewrite R0,Nat.add_0_l;change (wg_rows (wc_unit_shape s)) with 64;rewrite (proj2 (Nat.ltb_lt m 64) M).
    symmetry;apply wcf_rna;[apply wcv_unit_a_valid,Xv|apply wcv_unit_a_in_range,X].
  - intros n k N Kk;change (wg_tile_n (wc_unit_shape s)) with (tg_out_channels s) in N.
    rewrite (Right n k N Kk);unfold wg_b_word.
    assert (C0:wg_tile_col (wc_unit_shape s) 0=0) by (unfold wg_tile_col;rewrite Nat.Div0.mod_0_l;lia).
    rewrite C0,Nat.add_0_l;change (wg_cols (wc_unit_shape s)) with (tg_out_channels s).
    rewrite (proj2 (Nat.ltb_lt n (tg_out_channels s)) N).
    symmetry;apply wcf_rna;[apply wc_unit_b_valid,Wv|].
    apply wcf_unit_b_below;[exact W|exact N|].
    unfold wc_depth;lia.
Qed.
Lemma wcv_guard : forall s rows w x t half,wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wg_guardb (wc_unit_shape s) (wcv_unit_a s rows x t half) (wc_unit_b s w) 0=true.
Proof.
  intros s rows w x t half W X;apply wcf_wg_guard_below.
  - intros i;pose proof (wcv_unit_a_in_range s rows x t half X i) as A.
    unfold wcf_wordb in A;apply andb_true_iff in A as [Good _];exact Good.
  - intros n k N K.
    cbn [wg_cols wg_depth wc_unit_shape] in N,K.
    pose proof (wcf_unit_b_below s w W n k N K) as B.
    unfold wcf_wordb in B;apply andb_true_iff in B as [Good _];exact Good.
Qed.
Lemma wcv_small : forall word,wcf_wordb word=true -> tc_smallb word=true.
Proof.
  intros word InRange;unfold wcf_wordb,wg_operand_okb in InRange.
  repeat rewrite andb_true_iff in InRange;destruct InRange as [[Small _] _];exact Small.
Qed.

(** ** The exact terms of the unit instance are the declared terms *)
Open Scope Z_scope.
Lemma wcv_term_identity : forall s rows w x t half m oc k,tg_shape_validb s=true ->
  wcv_slot_liveb s rows t (64*half+m)=true -> (k<wc_depth s)%nat ->
  wg_term_units (wc_unit_shape s) (wcv_unit_a s rows x t half) (wc_unit_b s w) m oc k=
  if Nat.ltb k (tg_terms s) then tg_term_units s w x (wcv_batch s (wc_slot_pixel t (64*half+m)))
    oc (wcv_position s (wc_slot_pixel t (64*half+m))) k else 0.
Proof.
  intros s rows w x t half m oc k ShapeValid Live K;destruct (wc_depth_facts s ShapeValid) as [Pad [D _]].
  unfold wg_term_units;rewrite wcv_unit_a_at,wc_unit_b_at by (try exact Live;lia).
  unfold wcv_raw;destruct (Nat.ltb_spec k (tg_terms s)) as [Kt|Kt];cbn [andb].
  - unfold tg_term_units,tg_weight_word,tg_input_word.
    destruct (tg_insideb s _ k);[ring|rewrite wc_units_zero;ring].
  - rewrite wc_units_zero;ring.
Qed.
Lemma wcv_ideal_identity : forall s rows w x t half m oc,tg_shape_validb s=true ->
  wcv_slot_liveb s rows t (64*half+m)=true ->
  wg_ideal (wc_unit_shape s) (wcv_unit_a s rows x t half) (wc_unit_b s w) m oc=
  tg_ideal s w x (wcv_batch s (wc_slot_pixel t (64*half+m))) oc (wcv_position s (wc_slot_pixel t (64*half+m))).
Proof.
  intros s rows w x t half m oc ShapeValid Live;unfold wg_ideal,tg_ideal;change (wg_depth (wc_unit_shape s)) with (wc_depth s).
  rewrite <-(wc_padded_sum s _ ShapeValid);apply zsum_ext;intros k K;apply wcv_term_identity;assumption.
Qed.
Lemma wcv_norm_identity : forall s rows w x t half m oc,tg_shape_validb s=true ->
  wcv_slot_liveb s rows t (64*half+m)=true ->
  wg_norm (wc_unit_shape s) (wcv_unit_a s rows x t half) (wc_unit_b s w) m oc=
  tg_norm s w x (wcv_batch s (wc_slot_pixel t (64*half+m))) oc (wcv_position s (wc_slot_pixel t (64*half+m))).
Proof.
  intros s rows w x t half m oc ShapeValid Live;unfold wg_norm,tg_norm;change (wg_depth (wc_unit_shape s)) with (wc_depth s).
  rewrite <-(wc_padded_sum s (fun k=>Z.abs (tg_term_units s w x (wcv_batch s (wc_slot_pixel t (64*half+m))) oc
    (wcv_position s (wc_slot_pixel t (64*half+m))) k)) ShapeValid);apply zsum_ext;intros k K.
  rewrite wcv_term_identity by assumption;destruct (Nat.ltb _ _);reflexivity.
Qed.

(** ** One published output *)
Theorem wcv_output_related_at : forall params,tc_profile_admissible params ->
  forall native s rows plan w x t half m oc image_a image_b value,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  (m<64)%nat -> (oc<tg_out_channels s)%nat -> wcv_slot_liveb s rows t (64*half+m)=true ->
  wcv_staged s rows plan w x t half image_a image_b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc (seq 0 (tg_steps s)) 0 value ->
  let b:=wcv_batch s (wc_slot_pixel t (64*half+m)) in let p:=wcv_position s (wc_slot_pixel t (64*half+m)) in
  tc_output_related (tg_output_budget_at params s w x b oc p) (tg_source_chain s w x b oc p) value.
Proof.
  intros params [Inner Within] native s rows plan w x t half m oc image_a image_b value ShapeValid Wv Xv W X Row Col Live
    Staged Conforming Chain b p;right.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (wc_depth_facts s ShapeValid) as [Pad [D [Depth [Steps Limit]]]].
  destruct (wc_unit_tile_origin s ltac:(pose proof (tgs_oc _ Shape);lia)) as [R0 C0].
  assert (Chain':wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc
    (seq 0 (wg_steps (wc_unit_shape s))) 0 value) by (rewrite Steps;exact Chain).
  assert (NormLe:(Z.of_nat (wg_depth (wc_unit_shape s))*2^410<=tc_norm_limit)%Z).
  { change (wg_depth (wc_unit_shape s)) with (wc_depth s);unfold tc_norm_limit;change (3*2^423)%Z with (24576*2^410)%Z.
    apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|unfold wc_depth;unfold tc_chain_limit in Limit;lia]. }
  destruct (wg_guarded_output_error_within (wc_unit_shape s) (wc_unit_plan plan (wc_unit_tile t half))
    (wcv_unit_a s rows x t half) (wc_unit_b s w) 0 m oc image_a image_b Depth (wcv_unit_a_valid s rows x t half Xv)
    (wc_unit_b_valid s w Wv) (wcv_guard s rows w x t half W X) Row
    ltac:(change (wg_tile_n (wc_unit_shape s)) with (tg_out_channels s);exact Col)
    ltac:(rewrite R0;change (wg_rows (wc_unit_shape s)) with 64%nat;lia)
    ltac:(rewrite C0;change (wg_cols (wc_unit_shape s)) with (tg_out_channels s);lia)
    (wcv_staged_wg s rows plan w x t half image_a image_b Wv Xv W X Staged)
    params tc_chain_limit tc_norm_limit Inner Within ltac:(rewrite Steps;exact Limit) NormLe native value Conforming Chain')
    as [un [Un NativeBound]].
  rewrite R0,C0,!Nat.add_0_l in NativeBound.
  rewrite (wcv_ideal_identity s rows w x t half m oc ShapeValid Live),(wcv_norm_identity s rows w x t half m oc ShapeValid Live),
    Steps in NativeBound.
  assert (Batch:(b<tg_active_batches s rows)%nat).
  { unfold wcv_slot_liveb in Live;apply Nat.ltb_lt in Live;exact Live. }
  destruct (wc_source_error s w x b oc p ShapeValid Wv Xv) as [us [Us SourceBound]].
  { intros k K;apply wcv_small,W,wcf_weight_index_bound;assumption. }
  { intros k K Inside;apply wcv_small,X,wcv_input_index_bound;assumption. }
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tg_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

(** ** Runs *)
Lemma wcv_unit_outputs_related : forall params,tc_profile_admissible params ->
  forall native s rows plan w x t half image_a image_b value,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wgmma_tf32_numerical_conformance params native ->
  wcv_staged s rows plan w x t half image_a image_b ->
  wcv_unit_values native s rows plan t half image_a image_b value ->
  forall idx word,In (idx,word) (wcv_unit_outputs s rows t half value) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s rows plan w x t half image_a image_b value ShapeValid Wv Xv W X Conforming Staged Values
    idx word Member.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape;pose proof (tgs_oc _ Shape) as Oc.
  pose proof (tg_out_plane_positive s Shape) as OPp.
  unfold wcv_unit_outputs in Member;apply in_flat_map in Member as [m [Hm Member]];apply in_seq in Hm.
  apply in_flat_map in Member as [oc [Hoc Member]];apply in_seq in Hoc.
  set (b:=wcv_batch s (wc_slot_pixel t (64*half+m))) in *;set (r:=(b*tg_out_channels s+oc)%nat) in *.
  destruct (Nat.ltb r rows) eqn:Rows;[|contradiction];apply Nat.ltb_lt in Rows.
  destruct Member as [E|[]].
  pose proof (f_equal fst E) as E1;pose proof (f_equal snd E) as E2;cbn [fst snd] in E1,E2;subst idx word;clear E.
  set (p:=wcv_position s (wc_slot_pixel t (64*half+m))) in *.
  assert (P:(p<tg_out_plane s)%nat) by (unfold p,wcv_position;apply Nat.mod_upper_bound;lia).
  unfold tg_output_index.
  assert (Q:((r*tg_out_plane s+p)/tg_out_plane s=r)%nat) by (apply (tc_div_eq _ _ r p);lia).
  assert (Rm:((r*tg_out_plane s+p) mod tg_out_plane s=p)%nat) by (apply (tc_mod_eq _ _ r p);lia).
  assert (B:(r/tg_out_channels s=b)%nat) by (apply (tc_div_eq _ _ b oc);unfold r;lia).
  assert (O:(r mod tg_out_channels s=oc)%nat) by (apply (tc_mod_eq _ _ b oc);unfold r;lia).
  split.
  { clearbody r p;clear -P Rows.
    assert (Lt:(r*tg_out_plane s+p<(r+1)*tg_out_plane s)%nat) by (rewrite Nat.mul_add_distr_r;lia).
    assert (Le:((r+1)*tg_out_plane s<=rows*tg_out_plane s)%nat) by (apply Nat.mul_le_mono_r;lia).
    lia. }
  cbv zeta;rewrite Q,Rm,B,O.
  specialize (Values m oc ltac:(lia) ltac:(lia) Rows).
  exact (wcv_output_related_at params Admissible native s rows plan w x t half m oc image_a image_b _ ShapeValid Wv Xv W X
    ltac:(lia) ltac:(lia) (wcv_slot_live_published s rows t (64*half+m) oc ltac:(lia) Rows) Staged Conforming Values).
Qed.
Theorem wcv_run_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native s rows plan grid w x actions state final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wgmma_tf32_numerical_conformance params native ->
  (forall idx word,In (idx,word) (wc_log state) -> wc_published_related params s w x rows idx word) ->
  wcv_run native s rows plan grid w x actions state final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s rows plan grid w x actions state final ShapeValid Wv Xv W X Conforming Prior Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Prior|apply IH].
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  intros idx word Member;cbn [wc_log] in Member;apply in_app_or in Member as [New|Old];[|exact (Prior idx word Old)].
  apply in_rev in New.
  exact (wcv_unit_outputs_related params Admissible native s rows plan w x t half image_a image_b value ShapeValid Wv Xv W X
    Conforming Staged Values idx word New).
Qed.
Theorem wcv_initial_run_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native s rows plan grid w x actions final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wgmma_tf32_numerical_conformance params native ->
  wcv_run native s rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s rows plan grid w x actions final ShapeValid Wv Xv W X Conforming Run.
  exact (wcv_run_outputs_related_at params Admissible native s rows plan grid w x actions wc_initial final ShapeValid Wv Xv W X
    Conforming (fun idx word Member=>False_ind _ Member) Run).
Qed.
(** The documented-derived H100 instance. *)
Theorem wcv_initial_run_outputs_related_documented : forall native s rows plan grid w x actions final,
  h100_wgmma_tf32_documented_conformance native ->
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wcv_run native s rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related wgmma_tf32_documented_parameters s w x rows idx word.
Proof.
  intros native s rows plan grid w x actions final Conforming ShapeValid Wv Xv W X Run.
  exact (wcv_initial_run_outputs_related_at _ wgmma_documented_admissible native s rows plan grid w x actions final ShapeValid Wv Xv
    W X Conforming Run).
Qed.
