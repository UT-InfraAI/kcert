(** * The guard-free [wgmma] convolution machine under the caller's input-range precondition
    (spec/machine/WgmmaConvUnguarded.v; tf32-input-precondition).

    The precondition ([wcf_words_in_range]) is on the two words the stage reads, the rounded NHWC input [x] and the
    rounded KRSC weight [w]: every word is a TF32 word (its 13 low fraction bits are zero, [wc_fixedb]) whose
    magnitude bits are below [tc_limit] ([|v| < 2^56]) and which is zero or normal ([wg_operand_okb]). Outside the
    views the source's load returns [+0], which is in range, so the statement over all indices is the statement over
    the views' elements.

    Under it every step of the guard-free machine is a step of the guarded machine
    (spec/machine/WgmmaConvContraction.v) with the same images and values: the raw staged words are their own
    [tf32_rna_word], and the guard [wc_guardb] of every unit holds. So every word a guard-free run publishes is
    related to the declared source chain. On a valid single-plane linear geometry the proof uses the volumetric
    numerical theorem via [wcf_run_planar_iff]. Other geometries use [wc_initial_run_outputs_related_at].

    How a caller meets the precondition: the operands are the words two exact stages wrote, [tf32_rna_word] of the
    model's input and weight. [wcf_rna_in_range] shows that [tf32_rna_word v] is in range for every finite model word
    [v] that is zero or normal with [|v| < 2^55] ([wcf_model_wordb]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction
  WgmmaConvUnguarded WgmmaConvVolume.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.wgmma Require Import WgmmaTf32Output.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics WgmmaConvPlanar WgmmaConvVolumeNumerics.
From Kcert.Analyses.numerics Require WgmmaConvRange.
From Kcert.Spec.problem Require Import ValuePremise.
Import ListNotations.
Open Scope Z_scope.

(** Compatibility names for the shared operand facts. *)
Definition wcf_wordb := WgmmaConvRange.wcf_wordb.
Definition wcf_words_in_range := WgmmaConvRange.wcf_words_in_range.
Definition wcf_zero := WgmmaConvRange.wcf_zero.
Definition wcf_rna := WgmmaConvRange.wcf_rna.
Definition wcf_unit_a_in_range := WgmmaConvRange.wcf_unit_a_in_range.
Definition wcf_unit_b_in_range := WgmmaConvRange.wcf_unit_b_in_range.
Definition wcf_wg_guard := WgmmaConvRange.wcf_wg_guard.
Definition wcf_guard := WgmmaConvRange.wcf_guard.
Definition wcf_unit_steps := WgmmaConvRange.wcf_unit_steps.

Open Scope nat_scope.
Lemma wcf_staged_guarded_iff : forall s g rows plan w x t half image_a image_b,
  tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  (wcf_staged s g rows plan w x t half image_a image_b <-> wc_staged s g rows plan w x t half image_a image_b).
Proof.
  intros s g rows plan w x t half image_a image_b Wv Xv W X.
  set (shape:=wc_unit_shape s).
  set (a:=wc_unit_a s g rows x t half). set (b:=wc_unit_b s w).
  assert (A:forall m k,m<64 -> wg_a_word shape a 0 m k=a (wg_index shape m k)).
  { intros m k M; unfold wg_a_word.
    assert (R0:wg_tile_row shape 0=0) by (unfold wg_tile_row;rewrite Nat.Div0.div_0_l;lia).
    rewrite R0,Nat.add_0_l; change (wg_rows shape) with 64; rewrite (proj2 (Nat.ltb_lt _ _) M).
    apply wcf_rna; [apply wc_unit_a_valid,Xv|apply wcf_unit_a_in_range,X]. }
  assert (B:forall n k,n<tg_out_channels s -> wg_b_word shape b 0 n k=b (wg_index shape n k)).
  { intros n k N; unfold wg_b_word.
    assert (C0:wg_tile_col shape 0=0) by (unfold wg_tile_col;rewrite Nat.Div0.mod_0_l;lia).
    rewrite C0,Nat.add_0_l; change (wg_cols shape) with (tg_out_channels s); rewrite (proj2 (Nat.ltb_lt _ _) N).
    apply wcf_rna; [apply wc_unit_b_valid,Wv|apply wcf_unit_b_in_range,W]. }
  unfold wc_staged,wg_staged,wcf_staged; rewrite wcf_unit_steps; fold shape a b.
  split; intros Staged st St; destruct (Staged st St) as [Left Right]; split.
  - intros m k M K; rewrite A by exact M; apply Left; assumption.
  - intros n k N K; rewrite B by exact N; apply Right; assumption.
  - intros m k M K; rewrite (Left m k M K); apply A,M.
  - intros n k N K; rewrite (Right n k N K); apply B,N.
Qed.

Lemma wcf_staged_guarded : forall s g rows plan w x t half image_a image_b,
  tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  wcf_staged s g rows plan w x t half image_a image_b -> wc_staged s g rows plan w x t half image_a image_b.
Proof.
  intros s g rows plan w x t half image_a image_b Wv Xv W X.
  exact (proj1 (wcf_staged_guarded_iff _ _ _ _ _ _ _ _ _ _ Wv Xv W X)).
Qed.

(** ** Steps and runs *)
Lemma wcf_step_guarded : forall native s g rows plan grid w x unit state next,
  tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  wcf_step native s g rows plan grid w x unit state next -> wc_step native s g rows plan grid w x unit state next.
Proof.
  intros native s g rows plan grid w x unit state next Wv Xv W X Step.
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  apply (WcStep native s g rows plan grid w x unit state image_a image_b value Unit Tile).
  - exact (wcf_staged_guarded s g rows plan w x t half image_a image_b Wv Xv W X Staged).
  - intros m oc;cbv zeta;intros M Oc Active Rows;rewrite (wcf_guard s g rows w x _ _ W X);exact (Values m oc M Oc Active Rows).
Qed.
Lemma wcf_run_guarded : forall native s g rows plan grid w x actions state final,
  tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  wcf_run native s g rows plan grid w x actions state final -> wc_run native s g rows plan grid w x actions state final.
Proof.
  intros native s g rows plan grid w x actions state final Wv Xv W X Run.
  induction Run as [state|action actions state middle final Step Run IH];[constructor|].
  econstructor;[exact (wcf_step_guarded native s g rows plan grid w x action state middle Wv Xv W X Step)|exact IH].
Qed.

(** In range the guard always succeeds, so the guarded machine can also
    replay its own witnesses on the guard-free machine. *)
Theorem wc_run_planar_iff : forall native s g rows plan grid w x actions state final,
  tg_shape_validb s=true -> tg_out_d s=1 -> wc_linear g=true ->
  tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  (wc_run native s g rows plan grid w x actions state final <->
   wcv_run native s rows plan grid w x actions state final).
Proof.
  intros native s g rows plan grid w x actions state final Valid One Linear Wv Xv W X.
  rewrite <-(wcf_run_planar_iff native s g rows plan grid w x actions state final Valid One Linear).
  split; [|apply wcf_run_guarded; assumption].
  intro Run; induction Run as [state|action actions state middle final Step Run IH]; [constructor|].
  econstructor; [|exact IH].
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  econstructor; [exact Unit|exact Tile| |].
  - apply (proj2 (wcf_staged_guarded_iff _ _ _ _ _ _ _ _ _ _ Wv Xv W X)),Staged.
  - intros m oc M Oc Active Row. specialize (Values m oc M Oc Active Row).
    rewrite (wcf_guard s g rows w x t half W X) in Values. exact Values.
Qed.

(** ** The run of a plan: the guard-free machine for a guard-free plan, else the guarded one *)
Definition wcx_run native (free:bool) s g rows plan grid w x actions final : Prop :=
  if free then wcf_run native s g rows plan grid w x actions wc_initial final
  else wc_run native s g rows plan grid w x actions wc_initial final.
Lemma wcx_run_guarded : forall native free s g rows plan grid w x actions final,
  tc_words_valid w -> tc_words_valid x -> (free=true -> wcf_words_in_range w /\ wcf_words_in_range x) ->
  wcx_run native free s g rows plan grid w x actions final -> wc_run native s g rows plan grid w x actions wc_initial final.
Proof.
  intros native free s g rows plan grid w x actions final Wv Xv Pre Run;unfold wcx_run in Run.
  destruct free;[destruct (Pre eq_refl) as [W X];exact (wcf_run_guarded _ _ _ _ _ _ _ _ _ _ _ Wv Xv W X Run)|exact Run].
Qed.

(** ** Every word a guard-free run publishes is related to the source chain *)
Theorem wcf_initial_run_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native s g rows plan grid w x actions final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wgmma_tf32_numerical_conformance params native ->
  wcf_words_in_range w -> wcf_words_in_range x ->
  wcf_run native s g rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s g rows plan grid w x actions final ShapeValid Wv Xv Conforming W X Run.
  destruct (wc_linear g && Nat.eqb (tg_out_d s) 1) eqn:Planar.
  - apply andb_true_iff in Planar as [Linear One]; apply Nat.eqb_eq in One.
    apply (wcv_initial_run_outputs_related_at params Admissible native s rows plan grid w x actions final
      ShapeValid Wv Xv (WgmmaConvRange.wcf_words_in_range_below _ _ W) (WgmmaConvRange.wcf_words_in_range_below _ _ X) Conforming).
    exact (proj1 (wcf_run_planar_iff _ _ _ _ _ _ _ _ _ _ _ ShapeValid One Linear) Run).
  - exact (wc_initial_run_outputs_related_at params Admissible native s g rows plan grid w x actions final ShapeValid Wv Xv
    Conforming (wcf_run_guarded _ _ _ _ _ _ _ _ _ _ _ Wv Xv W X Run)).
Qed.
Theorem wcf_initial_run_outputs_related_documented : forall native s g rows plan grid w x actions final,
  h100_wgmma_tf32_documented_conformance native ->
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wcf_words_in_range w -> wcf_words_in_range x ->
  wcf_run native s g rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related wgmma_tf32_documented_parameters s w x rows idx word.
Proof.
  intros native s g rows plan grid w x actions final Conforming ShapeValid Wv Xv W X Run.
  exact (wcf_initial_run_outputs_related_at _ wgmma_documented_admissible native s g rows plan grid w x actions final
    ShapeValid Wv Xv Conforming W X Run).
Qed.

(** ** The caller side: [tf32_rna_word] of a model word in range is in range
    A model word is in range when it is finite, zero or normal, with magnitude bits below [0x5B000000]
    ([|v| < 2^55]). Its rounding is a TF32 word of magnitude at most [2^55], zero or normal. *)
Open Scope Z_scope.
Definition wcf_model_limit : Z := 1526726656.   (* 0x5B000000, the bits of 2^55 *)
Definition wcf_model_wordb (raw:Z) : bool :=
  let m:=Z.land raw tf32_magnitude_mask in ((m =? 0) || (8388608 <=? m)) && (m <? wcf_model_limit).

Lemma wcf_magnitude_split : forall raw,0<=raw<2^32 ->
  raw=(raw/2^31)*2^31+Z.land raw tf32_magnitude_mask /\ 0<=Z.land raw tf32_magnitude_mask<2^31 /\ 0<=raw/2^31<=1.
Proof.
  intros raw R.
  assert (M:Z.land raw tf32_magnitude_mask=raw mod 2^31).
  { change tf32_magnitude_mask with (Z.ones 31);rewrite Z.land_ones by lia;reflexivity. }
  rewrite M;pose proof (Z.div_mod raw (2^31) ltac:(lia));pose proof (Z.mod_pos_bound raw (2^31) ltac:(lia)).
  split;[lia|split;[lia|]].
  split;[apply Z.div_pos;lia|apply Z.lt_succ_r,Z.div_lt_upper_bound;lia].
Qed.

Theorem wcf_rna_in_range : forall raw,floating_raw_valid Binary32 raw -> wcf_model_wordb raw=true ->
  wcf_wordb (tf32_rna_word raw)=true.
Proof.
  intros raw Valid Model.
  assert (R:0<=raw<2^32) by (unfold floating_raw_valid,floating_capacity in Valid;cbn in Valid;lia).
  destruct (wcf_magnitude_split raw R) as [E [Mb Sb]].
  set (m:=Z.land raw tf32_magnitude_mask) in *;set (sg:=raw/2^31) in *.
  change (2^31) with 2147483648 in E,Mb;change (2^32) with 4294967296 in R.
  unfold wcf_model_wordb in Model;fold m in Model.
  apply Bool.andb_true_iff in Model as [Low High];apply Z.ltb_lt in High;unfold wcf_model_limit in High.
  assert (NotNan:tf32_nan_wordb raw=false) by (unfold tf32_nan_wordb,tf32_infinity_bits;fold m;apply Z.ltb_ge;lia).
  (* the rounded word: sign and the magnitude rounded to a multiple of 8192 *)
  set (q:=(m+4096)/8192).
  assert (Q:m+4096=8192*q+(m+4096) mod 8192) by (apply Z.div_mod;lia).
  pose proof (Z.mod_pos_bound (m+4096) 8192 ltac:(lia)) as Qb.
  assert (Rounded:tf32_rna_word raw=sg*2147483648+8192*q).
  { unfold tf32_rna_word;rewrite NotNan,tf32_land_keep by (unfold tf32_half_unit;change (2^32) with 4294967296;lia).
    replace (raw+tf32_half_unit) with ((m+4096)+sg*262144*8192) by (unfold tf32_half_unit;lia).
    rewrite Z.mod_add by lia;lia. }
  assert (Qlo:0<=q) by (apply Z.div_pos;lia).
  assert (Qhi:8192*q<=m+4096) by lia.
  assert (Rm:Z.land (sg*2147483648+8192*q) tf32_magnitude_mask=8192*q).
  { change tf32_magnitude_mask with (Z.ones 31);rewrite Z.land_ones by lia;change (2^31) with 2147483648.
    replace (sg*2147483648+8192*q) with (8192*q+sg*2147483648) by lia;rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
  unfold wcf_wordb,WgmmaConvRange.wcf_wordb,wg_operand_okb;rewrite (tf32_rna_word_idempotent raw Valid),Rounded.
  apply Bool.andb_true_iff;split;[apply Bool.andb_true_iff;split|].
  - unfold tc_smallb;rewrite Rm;apply Z.ltb_lt;unfold tc_limit;lia.
  - unfold wgmma_tf32_not_subnormalb,floating_classify,floating_unpack.
    change (floating_fraction_capacity Binary32) with 8388608;change (floating_exponent_capacity Binary32) with 256.
    cbn [floating_exponent floating_fraction].
    assert (Ex:((sg*2147483648+8192*q)/8388608) mod 256=q/1024).
    { assert (0<=q mod 1024<1024) by (apply Z.mod_pos_bound;lia).
      replace (sg*2147483648+8192*q) with (8192*(q mod 1024)+(q/1024+sg*256)*8388608) by
        (pose proof (Z.div_mod q 1024 ltac:(lia));lia).
      rewrite Z.div_add,Z.div_small,Z.add_0_l,Z.mod_add by lia.
      apply Z.mod_small;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]. }
    rewrite Ex.
    apply Bool.orb_true_iff in Low as [Zero|Normal].
    + apply Z.eqb_eq in Zero.
      assert (Q0:q=0) by (unfold q;rewrite Zero;reflexivity).
      rewrite Q0,Z.mul_0_r,Z.add_0_r;replace (sg*2147483648) with ((sg*256)*8388608) by lia;rewrite Z.mod_mul by lia;reflexivity.
    + apply Z.leb_le in Normal.
      assert (Q1:1<=q/1024).
      { apply Z.div_le_lower_bound;[lia|].
        assert (1024<=q) by (unfold q;apply Z.div_le_lower_bound;lia);lia. }
      destruct (Z.eqb_spec (q/1024) 0);[lia|].
      destruct (Z.eqb_spec (q/1024) (256-1));[|reflexivity].
      destruct (_ =? 0);reflexivity.
  - unfold wc_fixedb;apply Z.eqb_eq.
    change tf32_low_bits with (Z.ones 13);rewrite Z.land_ones by lia.
    replace (sg*2147483648+8192*q) with ((sg*262144+q)*8192) by lia;apply Z.mod_mul;lia.
Qed.

(** ** The caller's premises give a model word in range
    A word under a value premise of power at most [55] (finite, [|v| < 2^55]) and a no-subnormal premise
    ([normal_premise_wordb]) is a model word in range: valid, with magnitude bits zero or at least [2^23] and below
    [0x5B000000]. Its [tf32-rna/v1] rounding is then in range ([wcf_rna_in_range]). *)
Definition wcf_premise_power : Z := 55.
Lemma wcf_premise_fields : forall power raw,power<=wcf_premise_power -> value_premise_wordb power raw=true ->
  floating_raw_valid Binary32 raw /\ raw mod 2^31<wcf_model_limit.
Proof.
  intros power raw Power Word;unfold value_premise_wordb,wcf_premise_power in *.
  destruct (floating_finite_units Binary32 raw) as [units|] eqn:Units;[|discriminate].
  apply Z.ltb_lt in Word.
  assert (Pow:2^(power+149)<=2^204) by (apply Z.pow_le_mono_r;lia).
  destruct (binary32_finite_units_fields _ _ Units) as [Valid [_ Abs]].
  split;[unfold floating_raw_valid;cbn;exact Valid|].
  rewrite binary32_magnitude_fields;unfold wcf_model_limit.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  destruct (e =? 0) eqn:Zero;[apply Z.eqb_eq in Zero;rewrite Zero;change (2^23) with 8388608 in *;lia|].
  assert (Small:e<=181).
  { destruct (Z.le_gt_cases e 181) as [Le|Gt];[exact Le|exfalso].
    assert (2^181<=2^(e-1)) by (apply Z.pow_le_mono_r;lia).
    assert (2^23*2^181<=(2^23+m)*2^(e-1)) by (apply Z.mul_le_mono_nonneg;lia).
    change (2^23*2^181) with (2^204) in *;lia. }
  change (2^23) with 8388608 in *;lia.
Qed.
Theorem wcf_premise_model_word : forall power raw,power<=wcf_premise_power -> value_premise_wordb power raw=true ->
  normal_premise_wordb raw=true -> floating_raw_valid Binary32 raw /\ wcf_model_wordb raw=true.
Proof.
  intros power raw Power Word Normal.
  destruct (wcf_premise_fields power raw Power Word) as [Valid Small].
  split;[exact Valid|].
  unfold wcf_model_wordb;rewrite tf32_land_magnitude.
  unfold normal_premise_wordb,floating_classify,floating_unpack in Normal.
  cbn [floating_exponent floating_fraction] in Normal.
  change (floating_fraction_capacity Binary32) with (2^23) in Normal.
  change (floating_exponent_capacity Binary32) with (2^8) in Normal.
  rewrite binary32_magnitude_fields in Small|-*.
  pose proof (Z.mod_pos_bound raw (2^23) ltac:(lia)) as Fraction.
  pose proof (Z.mod_pos_bound (raw/2^23) (2^8) ltac:(lia)) as Exponent.
  set (e:=(raw/2^23) mod 2^8) in *;set (m:=raw mod 2^23) in *.
  apply Bool.andb_true_iff;split;[|apply Z.ltb_lt;exact Small].
  apply Bool.orb_true_iff.
  destruct (Z.eqb_spec e 0) as [E|E].
  - destruct (Z.eqb_spec m 0) as [M|M];[|discriminate].
    left;apply Z.eqb_eq;rewrite E,M;reflexivity.
  - right;apply Z.leb_le;change (2^23) with 8388608 in *;lia.
Qed.
(** Hence the rounding of a premised word is in range. *)
Theorem wcf_premise_rna_in_range : forall power raw,power<=wcf_premise_power -> value_premise_wordb power raw=true ->
  normal_premise_wordb raw=true -> wcf_wordb (tf32_rna_word raw)=true.
Proof.
  intros power raw Power Word Normal.
  destruct (wcf_premise_model_word power raw Power Word Normal) as [Valid Model].
  exact (wcf_rna_in_range raw Valid Model).
Qed.

(** ** The precondition on the words a run reads
    The read counts [wcf_input_words] and [wcf_weight_words] and the precondition below them ([wcf_words_below])
    are defined in analyses/numerics/WgmmaConvRange.v, shared with the volumetric machine; these are their
    compatibility names. *)
Open Scope nat_scope.
Definition wcf_words_below := WgmmaConvRange.wcf_words_below.
Definition wcf_input_words := WgmmaConvRange.wcf_input_words.
Definition wcf_weight_words := WgmmaConvRange.wcf_weight_words.
Definition wcf_words_in_range_below := WgmmaConvRange.wcf_words_in_range_below.
Definition wcf_axis_in := WgmmaConvRange.wcf_axis_in.
Definition wcf_input_at_bound := WgmmaConvRange.wcf_input_at_bound.
Definition wcf_weight_index_bound := WgmmaConvRange.wcf_weight_index_bound.
Definition wcf_unit_b_below := WgmmaConvRange.wcf_unit_b_below.
Definition wcf_wg_guard_below := WgmmaConvRange.wcf_wg_guard_below.

Lemma wcf_virtual_below : forall s x b oh ow k,
  wcf_words_below ((b+1)*(tg_in_channels s*tg_plane s)) x -> wcf_wordb (wc_virtual_raw s x b oh ow k)=true.
Proof.
  intros s x b oh ow k X;unfold wc_virtual_raw.
  destruct (Nat.ltb k (tg_terms s) && wc_insideb s oh ow k) eqn:In;[|exact wcf_zero].
  apply Bool.andb_true_iff in In as [K Inside];apply Nat.ltb_lt in K.
  unfold wc_insideb in Inside;apply Bool.andb_true_iff in Inside as [DH W];apply Bool.andb_true_iff in DH as [D H].
  apply X,wcf_input_at_bound;try assumption.
  unfold tg_term_channel;unfold tg_terms in K.
  destruct (tg_taps s) as [|taps] eqn:Taps;[lia|].
  apply Nat.Div0.div_lt_upper_bound;lia.
Qed.

Lemma wcf_live_batch : forall s g rows t n,t<wc_tiles s g rows -> wc_slot_liveb s g rows t n=true ->
  wc_slot_batch s g t n<tg_active_batches s rows.
Proof.
  intros s g rows t n Tile Live;unfold wc_slot_liveb in Live;unfold wc_tiles in Tile.
  destruct (wc_linear g) eqn:L.
  { change (negb true) with false in Live;rewrite Bool.orb_false_l in Live;apply Nat.ltb_lt;exact Live. }
  unfold wc_slot_batch;rewrite L.
  unfold wc_tile_batch;destruct (wc_tiles_per_batch s g) as [|per] eqn:Per;[lia|].
  apply Nat.Div0.div_lt_upper_bound;lia.
Qed.

Lemma wcf_unit_a_below : forall s g rows x t half,t<wc_tiles s g rows -> wcf_words_below (wcf_input_words s rows) x ->
  forall i,wcf_wordb (wc_unit_a s g rows x t half i)=true.
Proof.
  intros s g rows x t half Tile X i;unfold wc_unit_a.
  destruct (wc_slot_liveb _ _ _ _ _) eqn:Live;[|exact wcf_zero].
  apply wcf_virtual_below;intros j J;apply X.
  pose proof (wcf_live_batch _ _ _ _ _ Tile Live) as B;unfold wcf_input_words,WgmmaConvRange.wcf_input_words.
  assert (Mono:(wc_slot_batch s g t (64*half+i/wc_depth s)+1)*(tg_in_channels s*tg_plane s)<=
    tg_active_batches s rows*(tg_in_channels s*tg_plane s)) by (apply Nat.mul_le_mono_r;lia).
  lia.
Qed.

Lemma wcf_guard_below : forall s g rows w x t half,t<wc_tiles s g rows ->
  wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wc_guardb s g rows w x t half=true.
Proof.
  intros s g rows w x t half Tile W X.
  pose proof (wcf_unit_a_below s g rows x t half Tile X) as A.
  pose proof (wcf_unit_b_below s w W) as B.
  unfold wc_guardb;apply Bool.andb_true_iff;split.
  - apply wcf_wg_guard_below.
    + intros i;specialize (A i);unfold wcf_wordb in A;apply Bool.andb_true_iff in A as [A _];exact A.
    + intros n k N K;cbn [wg_cols wg_depth wc_unit_shape] in N,K;specialize (B n k N K).
      unfold wcf_wordb in B;apply Bool.andb_true_iff in B as [B _];exact B.
  - unfold wc_fixed_tileb;apply Bool.andb_true_iff;split;apply forallb_forall;intros r Rin;apply forallb_forall;
      intros k Kin;apply in_seq in Rin,Kin.
    + specialize (A (wg_index (wc_unit_shape s) r k));unfold wcf_wordb in A;apply Bool.andb_true_iff in A as [_ A];exact A.
    + specialize (B r k ltac:(lia) ltac:(lia));unfold wcf_wordb in B;apply Bool.andb_true_iff in B as [_ B];exact B.
Qed.
Lemma wcf_staged_guarded_below : forall s g rows plan w x t half image_a image_b,t<wc_tiles s g rows ->
  tc_words_valid w -> tc_words_valid x ->
  wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wcf_staged s g rows plan w x t half image_a image_b -> wc_staged s g rows plan w x t half image_a image_b.
Proof.
  intros s g rows plan w x t half image_a image_b Tile Wv Xv W X Staged st St.
  rewrite wcf_unit_steps in St;destruct (Staged st St) as [Left Right];split.
  - intros m k M Kk;rewrite (Left m k M Kk);unfold wg_a_word.
    assert (R0:wg_tile_row (wc_unit_shape s) 0=0) by (unfold wg_tile_row;rewrite Nat.Div0.div_0_l;lia).
    rewrite R0,Nat.add_0_l;change (wg_rows (wc_unit_shape s)) with 64;rewrite (proj2 (Nat.ltb_lt m 64) M).
    symmetry;apply wcf_rna;[apply wc_unit_a_valid,Xv|apply wcf_unit_a_below;assumption].
  - intros n k N Kk;change (wg_tile_n (wc_unit_shape s)) with (tg_out_channels s) in N.
    rewrite (Right n k N Kk);unfold wg_b_word.
    assert (C0:wg_tile_col (wc_unit_shape s) 0=0) by (unfold wg_tile_col;rewrite Nat.Div0.mod_0_l;lia).
    rewrite C0,Nat.add_0_l;change (wg_cols (wc_unit_shape s)) with (tg_out_channels s).
    rewrite (proj2 (Nat.ltb_lt n (tg_out_channels s)) N).
    symmetry;apply wcf_rna;[apply wc_unit_b_valid,Wv|apply wcf_unit_b_below;[exact W|exact N|]].
    unfold wc_depth;lia.
Qed.
Lemma wcf_step_guarded_below : forall native s g rows plan grid w x unit state next,
  tc_words_valid w -> tc_words_valid x ->
  wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wcf_step native s g rows plan grid w x unit state next -> wc_step native s g rows plan grid w x unit state next.
Proof.
  intros native s g rows plan grid w x unit state next Wv Xv W X Step.
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  apply (WcStep native s g rows plan grid w x unit state image_a image_b value Unit Tile).
  - exact (wcf_staged_guarded_below s g rows plan w x t half image_a image_b Tile Wv Xv W X Staged).
  - intros m oc;cbv zeta;intros M Oc Active Rows;rewrite (wcf_guard_below s g rows w x _ _ Tile W X);
      exact (Values m oc M Oc Active Rows).
Qed.
Lemma wcf_run_guarded_below : forall native s g rows plan grid w x actions state final,
  tc_words_valid w -> tc_words_valid x ->
  wcf_words_below (wcf_weight_words s) w -> wcf_words_below (wcf_input_words s rows) x ->
  wcf_run native s g rows plan grid w x actions state final -> wc_run native s g rows plan grid w x actions state final.
Proof.
  intros native s g rows plan grid w x actions state final Wv Xv W X Run.
  induction Run as [state|action actions state middle final Step Run IH];[constructor|].
  econstructor;[exact (wcf_step_guarded_below native s g rows plan grid w x action state middle Wv Xv W X Step)|exact IH].
Qed.
(** The precondition of a plan's run on the words it reads. *)
Definition wcf_precondition (free:bool) s rows (w x:nat->Z) : Prop :=
  free=true -> wcf_words_below (wcf_weight_words s) w /\ wcf_words_below (wcf_input_words s rows) x.
Lemma wcx_run_guarded_below : forall native free s g rows plan grid w x actions final,
  tc_words_valid w -> tc_words_valid x -> wcf_precondition free s rows w x ->
  wcx_run native free s g rows plan grid w x actions final -> wc_run native s g rows plan grid w x actions wc_initial final.
Proof.
  intros native free s g rows plan grid w x actions final Wv Xv Pre Run;unfold wcx_run in Run.
  destruct free;[destruct (Pre eq_refl) as [W X];exact (wcf_run_guarded_below _ _ _ _ _ _ _ _ _ _ _ Wv Xv W X Run)|exact Run].
Qed.
