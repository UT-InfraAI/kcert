(** * Output relation of the direct TF32 [wgmma] convolution machine (spec/machine/WgmmaConvContraction.v).
    For a guarded unit, the native chain of [ceil(K/8)] [wgmma] instructions
    of an active output and its declared source chain [tg_source_chain] (the
    FP32 FMAs of the inside terms from [+0], in source order) meet at the same
    exact ideal of TF32 products [tg_ideal]. The instruction reads the products
    in the order of the unit instance (input word times weight word); the
    ideal is a sum of the same exact products. So every published word is the
    source word or within [tg_output_budget_at params] units of [2^-149] of it:
    the conv's declared relation [tf32-conv-output-budget/v1], at the
    allowances of the [wgmma] envelope instead of the [mma.sync] one.

    The device premise [wgmma_tf32_numerical_conformance params native] is an
    explicit hypothesis, with [tc_profile_admissible params] (eight products and
    headroom for the 576 instructions and the norm [2^423] of the template's
    4608 terms). The documented-derived H100 parameters are admissible
    ([wgmma_documented_admissible]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.wgmma Require Import WgmmaLayout WgmmaTf32Output WgmmaSplitOutput.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope Z_scope.

(** ** Admissible profiles
    The profile of the pre-split composition ([wsp_profile_admissible]) has headroom for at least the [wgmma]
    machine's and the template's limits. *)
Lemma wc_headroom_monotone : forall params,mma_tf32_inner_dimension params=8%nat ->
  forall chain limit chain' limit',tc_headroom_within_at params chain limit ->
  (chain'<=chain)%nat -> 0<=limit' -> limit'<=limit -> tc_headroom_within_at params chain' limit'.
Proof.
  intros params Inner chain limit chain' limit' [Positive Room] Chain Low Limit;split;[exact Low|].
  set (R:=mma_tf32_rounding_allowances params) in *.
  assert (Steps:(chain'*R<=chain*R)%nat) by (apply Nat.mul_le_mono_r;exact Chain).
  assert (B1:tc_budget params (chain'*R) limit'<=tc_budget params (chain*R) limit).
  { apply (Z.le_trans _ (tc_budget params (chain*R) limit')).
    - apply tc_budget_steps_monotone;[exact Steps|exact Low].
    - apply tc_budget_monotone;exact Limit. }
  assert (B2:tc_budget params R (limit'+tc_budget params (chain'*R) limit')<=tc_budget params R (limit+tc_budget params (chain*R) limit))
    by (apply tc_budget_monotone;lia).
  lia.
Qed.
Theorem wc_split_profile_admissible : forall params,wsp_profile_admissible params ->
  wg_profile_admissible params /\ tc_profile_admissible params.
Proof.
  intros params [Inner [Within _]].
  assert (Limits:(wg_chain_limit<=sg_chain_limit)%nat /\ (tc_chain_limit<=sg_chain_limit)%nat /\
    wg_norm_limit<=sg_norm_limit /\ tc_norm_limit<=sg_norm_limit).
  { unfold wg_chain_limit,sg_chain_limit,tc_chain_limit,wg_norm_limit,sg_norm_limit,tc_norm_limit,sg_fma_limit.
    split;[apply Nat.leb_le;vm_compute;reflexivity|split;[apply Nat.leb_le;vm_compute;reflexivity|]].
    split;apply Z.leb_le;vm_compute;reflexivity. }
  destruct Limits as [C1 [C2 [N1 N2]]].
  split;split;try exact Inner.
  - exact (wc_headroom_monotone params Inner _ _ wg_chain_limit wg_norm_limit Within C1 ltac:(unfold wg_norm_limit;apply Z.pow_nonneg;lia) N1).
  - exact (wc_headroom_monotone params Inner _ _ tc_chain_limit tc_norm_limit Within C2 ltac:(unfold tc_norm_limit;pose proof (Z.pow_nonneg 2 423 ltac:(lia));lia) N2).
Qed.

(** ** Slots *)
Open Scope nat_scope.
Lemma wc_slot_coordinates : forall s g t n,tg_shape_validb s=true -> wc_slot_activeb s g t n=true ->
  let p:=wc_slot_position s g t n in
  tg_pos_w s p=wc_slot_ow s g t n /\ tg_pos_h s p=wc_slot_oh s g t n /\ tg_pos_d s p=0 /\ p<tg_out_plane s.
Proof.
  intros s g t n ShapeValid Active p.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (tg_out_positive s Shape) as [Od [Oh Ow]].
  unfold wc_slot_activeb in Active;apply Bool.andb_true_iff in Active as [H W];apply Nat.ltb_lt in H,W.
  set (oh:=wc_slot_oh s g t n) in *;set (ow:=wc_slot_ow s g t n) in *.
  assert (Pw:p mod tg_out_w s=ow) by (apply (tc_mod_eq _ _ oh);[lia|unfold p,wc_slot_position;fold oh ow;lia]).
  assert (Pq:p/tg_out_w s=oh) by (apply (tc_div_eq _ _ oh ow);[lia|unfold p,wc_slot_position;fold oh ow;lia]).
  unfold tg_pos_w,tg_pos_h,tg_pos_d;rewrite Pw,Pq,Nat.mod_small,Nat.div_small by lia.
  split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
  unfold tg_out_plane;unfold p,wc_slot_position;fold oh ow.
  assert (oh*tg_out_w s+ow<tg_out_h s*tg_out_w s) by nia.
  assert (tg_out_h s*tg_out_w s<=tg_out_d s*tg_out_h s*tg_out_w s) by nia.
  lia.
Qed.
(** An active slot reads the words of its source terms. *)
Lemma wc_virtual_active : forall s g t n x b k,tg_shape_validb s=true -> wc_slot_activeb s g t n=true ->
  let p:=wc_slot_position s g t n in
  wc_virtual_raw s x b (wc_slot_oh s g t n) (wc_slot_ow s g t n) k=
  if Nat.ltb k (tg_terms s) && tg_insideb s p k then x (tg_input_index s b p k) else 0%Z.
Proof.
  intros s g t n x b k ShapeValid Active p.
  destruct (wc_slot_coordinates s g t n ShapeValid Active) as [Pw [Ph [Pd _]]];fold p in Pw,Ph,Pd.
  assert (Sd:tg_spread_d s p k=wc_spread_d s k) by (unfold tg_spread_d,wc_spread_d;rewrite Pd;lia).
  assert (Sh:tg_spread_h s p k=wc_spread_h s (wc_slot_oh s g t n) k) by (unfold tg_spread_h,wc_spread_h;rewrite Ph;reflexivity).
  assert (Sw:tg_spread_w s p k=wc_spread_w s (wc_slot_ow s g t n) k) by (unfold tg_spread_w,wc_spread_w;rewrite Pw;reflexivity).
  unfold wc_virtual_raw,wc_insideb,tg_insideb,tg_input_index;rewrite Sd,Sh,Sw;reflexivity.
Qed.

(** ** The unit instance *)
Lemma wc_depth_facts : forall s,tg_shape_validb s=true ->
  tg_terms s<=wc_depth s /\ 0<wc_depth s /\ wc_depth s=wg_steps (wc_unit_shape s)*8 /\ wg_steps (wc_unit_shape s)=tg_steps s /\
  tg_steps s<=tc_chain_limit.
Proof.
  intros s ShapeValid;pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (tg_steps_bound s Shape) as [Pad Limit];pose proof (tg_terms_positive s Shape).
  assert (Steps:wg_steps (wc_unit_shape s)=tg_steps s).
  { unfold wg_steps,wc_unit_shape,wc_depth;cbn [wg_depth];rewrite Nat.mul_comm,Nat.div_mul by lia;reflexivity. }
  unfold wc_depth in *;rewrite Steps;split;[lia|split;[lia|split;[lia|split;[reflexivity|exact Limit]]]].
Qed.
Lemma wc_index_split : forall s m k,0<wc_depth s -> k<wc_depth s ->
  wg_index (wc_unit_shape s) m k/wc_depth s=m /\ wg_index (wc_unit_shape s) m k mod wc_depth s=k.
Proof.
  intros s m k D K;unfold wg_index,wc_unit_shape;cbn [wg_depth].
  split;[apply (tc_div_eq _ _ m k)|apply (tc_mod_eq _ _ m k)];lia.
Qed.
Lemma wc_unit_a_at : forall s g rows x t half m k,0<wc_depth s -> k<wc_depth s ->
  wc_slot_liveb s g rows t (64*half+m)=true ->
  wc_unit_a s g rows x t half (wg_index (wc_unit_shape s) m k)=
  wc_virtual_raw s x (wc_slot_batch s g t (64*half+m)) (wc_slot_oh s g t (64*half+m)) (wc_slot_ow s g t (64*half+m)) k.
Proof.
  intros s g rows x t half m k D K Live;destruct (wc_index_split s m k D K) as [Q R];unfold wc_unit_a;rewrite Q,R,Live;
    reflexivity.
Qed.
(** A slot whose batch row is published is live. *)
Lemma wc_slot_live_published : forall s g rows t n oc,(oc<tg_out_channels s)%nat ->
  (wc_slot_batch s g t n*tg_out_channels s+oc<rows)%nat -> wc_slot_liveb s g rows t n=true.
Proof.
  intros s g rows t n oc Oc Rows;unfold wc_slot_liveb,tg_active_batches.
  apply orb_true_iff;right;apply Nat.ltb_lt.
  set (b:=wc_slot_batch s g t n) in *;set (OC:=tg_out_channels s) in *.
  assert (b+1<=(rows+OC-1)/OC) by (apply Nat.div_le_lower_bound;lia).
  lia.
Qed.
Lemma wc_unit_b_at : forall s w oc k,0<wc_depth s -> k<wc_depth s ->
  wc_unit_b s w (wg_index (wc_unit_shape s) oc k)=if Nat.ltb k (tg_terms s) then w (tg_weight_index s oc k) else 0%Z.
Proof. intros s w oc k D K;destruct (wc_index_split s oc k D K) as [Q R];unfold wc_unit_b;rewrite Q,R;reflexivity. Qed.

Lemma wc_zero_valid : floating_raw_valid Binary32 0%Z.
Proof. unfold floating_raw_valid,floating_capacity;split;[lia|apply Z.pow_pos_nonneg;lia]. Qed.
Lemma wc_unit_a_valid : forall s g rows x t half,tc_words_valid x -> tc_words_valid (wc_unit_a s g rows x t half).
Proof.
  intros s g rows x t half Valid i;unfold wc_unit_a,wc_virtual_raw.
  destruct (wc_slot_liveb _ _ _ _ _);[|exact wc_zero_valid].
  destruct (_ && _);[apply Valid|exact wc_zero_valid].
Qed.
Lemma wc_unit_b_valid : forall s w,tc_words_valid w -> tc_words_valid (wc_unit_b s w).
Proof. intros s w Valid i;unfold wc_unit_b;destruct (Nat.ltb _ _);[apply Valid|exact wc_zero_valid]. Qed.

Lemma wc_unit_tile_origin : forall s,0<tg_out_channels s ->
  wg_tile_row (wc_unit_shape s) 0=0 /\ wg_tile_col (wc_unit_shape s) 0=0.
Proof.
  intros s Oc;unfold wg_tile_row,wg_tile_col;rewrite Nat.Div0.div_0_l,Nat.Div0.mod_0_l;lia.
Qed.

(** ** The exact terms of the unit instance are the declared terms *)
Open Scope Z_scope.
Lemma wc_rna_zero : tf32_rna_word 0=0.
Proof. vm_compute;reflexivity. Qed.
Lemma wc_units_zero : tc_units (tf32_rna_word 0)=0.
Proof. unfold tc_units;rewrite wc_rna_zero,(proj2 tc_zero_operand);reflexivity. Qed.


Lemma wc_term_identity : forall s g rows w x t half m oc k,tg_shape_validb s=true -> wc_slot_activeb s g t (64*half+m)=true ->
  wc_slot_liveb s g rows t (64*half+m)=true -> (k<wc_depth s)%nat ->
  wg_term_units (wc_unit_shape s) (wc_unit_a s g rows x t half) (wc_unit_b s w) m oc k=
  if Nat.ltb k (tg_terms s) then tg_term_units s w x (wc_slot_batch s g t (64*half+m)) oc (wc_slot_position s g t (64*half+m)) k else 0.
Proof.
  intros s g rows w x t half m oc k ShapeValid Active Live K;destruct (wc_depth_facts s ShapeValid) as [Pad [D _]].
  unfold wg_term_units;rewrite wc_unit_a_at,wc_unit_b_at by (try exact Live;lia).
  rewrite (wc_virtual_active s g t (64*half+m) x (wc_slot_batch s g t (64*half+m)) k ShapeValid Active).
  destruct (Nat.ltb_spec k (tg_terms s)) as [Kt|Kt];cbn [andb].
  - unfold tg_term_units,tg_weight_word,tg_input_word.
    destruct (tg_insideb s (wc_slot_position s g t (64*half+m)) k);[ring|rewrite wc_units_zero;ring].
  - rewrite wc_units_zero;ring.
Qed.
Lemma wc_padded_sum : forall s (f:nat->Z),tg_shape_validb s=true ->
  zsum (wc_depth s) (fun k=>if Nat.ltb k (tg_terms s) then f k else 0)=zsum (tg_terms s) f.
Proof.
  intros s f ShapeValid;destruct (wc_depth_facts s ShapeValid) as [Pad _].
  replace (wc_depth s) with (tg_terms s+(wc_depth s-tg_terms s))%nat by lia.
  rewrite zsum_add,(zsum_ext (wc_depth s-tg_terms s) _ (fun _=>0)).
  - rewrite zsum_zero,Z.add_0_r;apply zsum_ext;intros i I;apply Nat.ltb_lt in I;rewrite I;reflexivity.
  - intros i _;destruct (Nat.ltb_spec (tg_terms s+i) (tg_terms s));[lia|reflexivity].
Qed.
Lemma wc_ideal_identity : forall s g rows w x t half m oc,tg_shape_validb s=true -> wc_slot_activeb s g t (64*half+m)=true ->
  wc_slot_liveb s g rows t (64*half+m)=true ->
  wg_ideal (wc_unit_shape s) (wc_unit_a s g rows x t half) (wc_unit_b s w) m oc=
  tg_ideal s w x (wc_slot_batch s g t (64*half+m)) oc (wc_slot_position s g t (64*half+m)).
Proof.
  intros s g rows w x t half m oc ShapeValid Active Live;unfold wg_ideal,tg_ideal;change (wg_depth (wc_unit_shape s)) with (wc_depth s).
  rewrite <-(wc_padded_sum s _ ShapeValid);apply zsum_ext;intros k K;apply wc_term_identity;assumption.
Qed.
Lemma wc_norm_identity : forall s g rows w x t half m oc,tg_shape_validb s=true -> wc_slot_activeb s g t (64*half+m)=true ->
  wc_slot_liveb s g rows t (64*half+m)=true ->
  wg_norm (wc_unit_shape s) (wc_unit_a s g rows x t half) (wc_unit_b s w) m oc=
  tg_norm s w x (wc_slot_batch s g t (64*half+m)) oc (wc_slot_position s g t (64*half+m)).
Proof.
  intros s g rows w x t half m oc ShapeValid Active Live;unfold wg_norm,tg_norm;change (wg_depth (wc_unit_shape s)) with (wc_depth s).
  rewrite <-(wc_padded_sum s (fun k=>Z.abs (tg_term_units s w x (wc_slot_batch s g t (64*half+m)) oc (wc_slot_position s g t (64*half+m)) k))
    ShapeValid);apply zsum_ext;intros k K.
  rewrite wc_term_identity by assumption;destruct (Nat.ltb _ _);reflexivity.
Qed.

(** ** The guard of a unit makes the declared operands of its active outputs small *)
Lemma wc_guard_machine : forall s g rows w x t half,wc_guardb s g rows w x t half=true ->
  wg_guardb (wc_unit_shape s) (wc_unit_a s g rows x t half) (wc_unit_b s w) 0=true.
Proof. intros s g rows w x t half Guard;unfold wc_guardb in Guard;apply Bool.andb_true_iff in Guard as [Guard _];exact Guard. Qed.
Lemma wc_guard_inputs : forall s g rows w x t half m k,tg_shape_validb s=true -> wc_guardb s g rows w x t half=true ->
  (m<64)%nat -> wc_slot_activeb s g t (64*half+m)=true -> wc_slot_liveb s g rows t (64*half+m)=true -> (k<tg_terms s)%nat ->
  tg_insideb s (wc_slot_position s g t (64*half+m)) k=true ->
  tc_smallb (x (tg_input_index s (wc_slot_batch s g t (64*half+m)) (wc_slot_position s g t (64*half+m)) k))=true.
Proof.
  intros s g rows w x t half m k ShapeValid Guard Row Active Live K Inside.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (wc_depth_facts s ShapeValid) as [Pad [D _]].
  destruct (wc_unit_tile_origin s ltac:(pose proof (tgs_oc _ Shape);lia)) as [R0 C0].
  apply wc_guard_machine in Guard;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [Left _].
  rewrite forallb_forall in Left;specialize (Left m ltac:(apply in_seq;lia)).
  rewrite R0 in Left;change (wg_rows (wc_unit_shape s)) with 64%nat in Left.
  rewrite (proj2 (Nat.ltb_lt (0+m) 64) ltac:(lia)),forallb_forall in Left.
  specialize (Left k ltac:(apply in_seq;change (wg_depth (wc_unit_shape s)) with (wc_depth s);lia)).
  rewrite Nat.add_0_l,wc_unit_a_at,(wc_virtual_active s g t (64*half+m) x (wc_slot_batch s g t (64*half+m)) k ShapeValid Active)
    in Left by (try exact Live;lia).
  rewrite (proj2 (Nat.ltb_lt _ _) K),Inside in Left;cbn [andb] in Left.
  unfold wg_operand_okb in Left;apply Bool.andb_true_iff in Left as [Small _];exact Small.
Qed.
Lemma wc_guard_weights : forall s g rows w x t half oc k,tg_shape_validb s=true -> wc_guardb s g rows w x t half=true ->
  (oc<tg_out_channels s)%nat -> (k<tg_terms s)%nat -> tc_smallb (w (tg_weight_index s oc k))=true.
Proof.
  intros s g rows w x t half oc k ShapeValid Guard Col K.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (wc_depth_facts s ShapeValid) as [Pad [D _]].
  destruct (wc_unit_tile_origin s ltac:(pose proof (tgs_oc _ Shape);lia)) as [R0 C0].
  apply wc_guard_machine in Guard;unfold wg_guardb in Guard;apply Bool.andb_true_iff in Guard as [_ Right].
  rewrite forallb_forall in Right.
  specialize (Right oc ltac:(apply in_seq;change (wg_tile_n (wc_unit_shape s)) with (tg_out_channels s);lia)).
  rewrite C0 in Right;change (wg_cols (wc_unit_shape s)) with (tg_out_channels s) in Right.
  rewrite (proj2 (Nat.ltb_lt (0+oc) (tg_out_channels s)) ltac:(lia)),forallb_forall in Right.
  specialize (Right k ltac:(apply in_seq;change (wg_depth (wc_unit_shape s)) with (wc_depth s);lia)).
  rewrite Nat.add_0_l,wc_unit_b_at,(proj2 (Nat.ltb_lt k (tg_terms s)) K) in Right by lia.
  unfold wg_operand_okb in Right;apply Bool.andb_true_iff in Right as [Small _];exact Small.
Qed.

(** ** One guarded output: the native chain is within the [wgmma] budget of the exact ideal *)
Theorem wc_guarded_output_error_at : forall params,tc_profile_admissible params ->
  forall native s g rows plan w x t half m oc image_a image_b value,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wc_guardb s g rows w x t half=true ->
  (m<64)%nat -> (oc<tg_out_channels s)%nat -> wc_slot_activeb s g t (64*half+m)=true ->
  wc_slot_liveb s g rows t (64*half+m)=true ->
  wc_staged s g rows plan w x t half image_a image_b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc (seq 0 (tg_steps s)) 0 value ->
  let b:=wc_slot_batch s g t (64*half+m) in let p:=wc_slot_position s g t (64*half+m) in
  exists units,floating_finite_units Binary32 value=Some units /\
  Z.abs (mma_tf32_seed_scale*units-tg_ideal s w x b oc p)<=
    tc_budget params (tg_steps s*mma_tf32_rounding_allowances params) (tg_norm s w x b oc p).
Proof.
  intros params [Inner Within] native s g rows plan w x t half m oc image_a image_b value ShapeValid Wv Xv Guard Row Col Active Live
    Staged
    Conforming Chain b p.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  destruct (wc_depth_facts s ShapeValid) as [Pad [D [Depth [Steps Limit]]]].
  destruct (wc_unit_tile_origin s ltac:(pose proof (tgs_oc _ Shape);lia)) as [R0 C0].
  assert (Chain':wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc
    (seq 0 (wg_steps (wc_unit_shape s))) 0 value) by (rewrite Steps;exact Chain).
  assert (Small:(Z.of_nat (wc_depth s)<=18432)%Z) by (unfold wc_depth;unfold tc_chain_limit in Limit;lia).
  assert (NormLe:(Z.of_nat (wg_depth (wc_unit_shape s))*2^410<=tc_norm_limit)%Z).
  { change (wg_depth (wc_unit_shape s)) with (wc_depth s);unfold tc_norm_limit;change (3*2^423)%Z with (24576*2^410)%Z.
    apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;lia|lia]. }
  destruct (wg_guarded_output_error_within (wc_unit_shape s) (wc_unit_plan plan (wc_unit_tile t half)) (wc_unit_a s g rows x t half)
    (wc_unit_b s w) 0 m oc image_a image_b Depth (wc_unit_a_valid s g rows x t half Xv) (wc_unit_b_valid s w Wv)
    (wc_guard_machine s g rows w x t half Guard) Row
    ltac:(change (wg_tile_n (wc_unit_shape s)) with (tg_out_channels s);exact Col)
    ltac:(rewrite R0;change (wg_rows (wc_unit_shape s)) with 64%nat;lia)
    ltac:(rewrite C0;change (wg_cols (wc_unit_shape s)) with (tg_out_channels s);lia)
    Staged params tc_chain_limit tc_norm_limit Inner Within ltac:(rewrite Steps;exact Limit) NormLe native value Conforming Chain')
    as [units [Units Bound]].
  rewrite R0,C0,!Nat.add_0_l in Bound.
  rewrite (wc_ideal_identity s g rows w x t half m oc ShapeValid Active Live),
    (wc_norm_identity s g rows w x t half m oc ShapeValid Active Live),Steps
    in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.

(** ** The declared source chain of an output with small operands *)
Lemma wc_norm_small : forall s w x b oc p,tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  (forall k,(k<tg_terms s)%nat -> tc_smallb (w (tg_weight_index s oc k))=true) ->
  (forall k,(k<tg_terms s)%nat -> tg_insideb s p k=true -> tc_smallb (x (tg_input_index s b p k))=true) ->
  tg_norm s w x b oc p<=tc_norm_limit.
Proof.
  intros s w x b oc p ShapeValid Wv Xv WS XS.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape;pose proof (tgs_terms _ Shape) as Terms;unfold tg_term_limit in Terms.
  assert (Each:zsum (tg_terms s) (fun k=>Z.abs (tg_term_units s w x b oc p k))<=zsum (tg_terms s) (fun _=>2^410)).
  { apply zsum_le;intros k K;unfold tg_term_units,tg_weight_word,tg_input_word.
    destruct (tg_insideb s p k) eqn:Inside;[|cbv beta iota;rewrite Z.abs_0;apply Z.pow_nonneg;lia].
    destruct (tc_small_units _ (Wv _) (WS k K)) as [uw [Uw Bw]].
    destruct (tc_small_units _ (Xv _) (XS k K Inside)) as [ux [Ux Bx]].
    unfold tc_units;rewrite Uw,Ux,Z.abs_mul;change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia. }
  assert (Const:forall n,zsum n (fun _=>2^410)=Z.of_nat n*2^410) by (induction n;[reflexivity|rewrite zsum_succ,IHn;lia]).
  rewrite Const in Each;unfold tg_norm,tc_norm_limit.
  assert (Z.of_nat (tg_terms s)*2^410<=18432*2^410) by (apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg|];lia).
  change (3*2^423) with (24576*2^410);lia.
Qed.
Lemma wc_source_error : forall s w x b oc p,tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  (forall k,(k<tg_terms s)%nat -> tc_smallb (w (tg_weight_index s oc k))=true) ->
  (forall k,(k<tg_terms s)%nat -> tg_insideb s p k=true -> tc_smallb (x (tg_input_index s b p k))=true) ->
  exists us,floating_finite_units Binary32 (tg_source_chain s w x b oc p)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tg_ideal s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p).
Proof.
  intros s w x b oc p ShapeValid WeightsValid InputsValid WS XS.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape.
  set (keep:=fun k=>tg_insideb s p k).
  set (L:=filter keep (seq 0 (tg_terms s))).
  set (a:=fun i=>tg_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tg_input_word s x b p (nth i L 0%nat)).
  assert (Chain:tg_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
  { unfold tg_source_chain,tg_source_step,tf32_chain_word.
    rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tg_weight_index s oc k)))
      (tf32_rna_word (x (tg_input_index s b p k))) acc)).
    fold L;rewrite tg_fold_nth;reflexivity. }
  assert (Units:forall i,(i<List.length L)%nat ->
    floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
  { intros i I;destruct (tg_filter_member keep (tg_terms s) i I) as [K Inside];fold L in K,Inside.
    split.
    - unfold a,tg_weight_word;apply tc_small_word_units;[apply WeightsValid|apply WS;exact K].
    - unfold c,tg_input_word;apply tc_small_word_units;[apply InputsValid|apply XS;[exact K|exact Inside]]. }
  assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tg_ideal s w x b oc p).
  { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k))).
    unfold tg_ideal,tg_term_units;reflexivity. }
  assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tg_norm s w x b oc p).
  { rewrite tg_prefix_abs_sum;unfold a,c,L.
    rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tg_weight_word s w oc k)*tc_units (tg_input_word s x b p k)))).
    unfold tg_norm,tg_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tg_insideb s p k);reflexivity. }
  assert (Len:(List.length L<=tg_terms s)%nat) by (unfold L;rewrite <-(length_seq (tg_terms s) 0) at 2;apply filter_length_le).
  assert (Norm:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)<=tf32_source_norm_limit).
  { rewrite Abs;pose proof (wc_norm_small s w x b oc p ShapeValid WeightsValid InputsValid WS XS) as Bound.
    unfold tf32_source_norm_limit,tc_norm_limit in *;exact Bound. }
  destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
    ltac:(pose proof (tgs_terms _ Shape);unfold tf32_source_step_limit,tg_term_limit in *;lia) Norm) as [us [Units' Bound]].
  exists us;rewrite Chain;split;[exact Units'|].
  rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
  assert (Steps:tf32_source_budget (List.length L) (tg_norm s w x b oc p)<=tf32_source_budget (tg_terms s) (tg_norm s w x b oc p)).
  { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
    unfold tg_norm;rewrite <-(zsum_zero (tg_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
  lia.
Qed.

(** ** A guarded output is related to its source chain by the conv budget at the profile *)
Theorem wc_guarded_output_related_at : forall params,tc_profile_admissible params ->
  forall native s g rows plan w x t half m oc image_a image_b value,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wc_guardb s g rows w x t half=true ->
  (m<64)%nat -> (oc<tg_out_channels s)%nat -> wc_slot_activeb s g t (64*half+m)=true ->
  wc_slot_liveb s g rows t (64*half+m)=true ->
  wc_staged s g rows plan w x t half image_a image_b ->
  wgmma_tf32_numerical_conformance params native ->
  wg_native_chain native (wc_unit_plan plan (wc_unit_tile t half)) 0 image_a image_b m oc (seq 0 (tg_steps s)) 0 value ->
  let b:=wc_slot_batch s g t (64*half+m) in let p:=wc_slot_position s g t (64*half+m) in
  tc_output_related (tg_output_budget_at params s w x b oc p) (tg_source_chain s w x b oc p) value.
Proof.
  intros params Admissible native s g rows plan w x t half m oc image_a image_b value ShapeValid Wv Xv Guard Row Col Active Live
    Staged Conforming Chain b p;right.
  destruct (wc_guarded_output_error_at params Admissible native s g rows plan w x t half m oc image_a image_b value ShapeValid Wv Xv
    Guard Row Col Active Live Staged Conforming Chain) as [un [Un NativeBound]].
  destruct (wc_source_error s w x b oc p ShapeValid Wv Xv (fun k K=>wc_guard_weights s g rows w x t half oc k ShapeValid Guard Col K)
    (fun k K Inside=>wc_guard_inputs s g rows w x t half m k ShapeValid Guard Row Active Live K Inside)) as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tg_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

(** ** Runs
    Every word a run publishes is at an active output and related to that output's source chain. *)
Definition wc_published_related params s w x rows (idx:nat) (word:Z) : Prop :=
  (idx<rows*tg_out_plane s)%nat /\
  let r:=(idx/tg_out_plane s)%nat in let b:=(r/tg_out_channels s)%nat in let oc:=(r mod tg_out_channels s)%nat in
  let j:=(idx mod tg_out_plane s)%nat in
  tc_output_related (tg_output_budget_at params s w x b oc j) (tg_source_chain s w x b oc j) word.

Lemma wc_unit_outputs_related : forall params,tc_profile_admissible params ->
  forall native s g rows plan w x t half image_a image_b value,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wgmma_tf32_numerical_conformance params native ->
  wc_staged s g rows plan w x t half image_a image_b ->
  wc_unit_values native s g rows plan w x t half image_a image_b value ->
  forall idx word,In (idx,word) (wc_unit_outputs s g rows t half value) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s g rows plan w x t half image_a image_b value ShapeValid Wv Xv Conforming Staged Values idx word
    Member.
  pose proof (tg_shape_validb_facts s ShapeValid) as Shape;pose proof (tgs_oc _ Shape) as Oc.
  unfold wc_unit_outputs in Member;apply in_flat_map in Member as [m [Hm Member]];apply in_seq in Hm.
  apply in_flat_map in Member as [oc [Hoc Member]];apply in_seq in Hoc.
  set (b:=wc_slot_batch s g t (64*half+m)) in *;set (r:=(b*tg_out_channels s+oc)%nat) in *.
  destruct (wc_slot_activeb s g t (64*half+m) && Nat.ltb r rows) eqn:Pub;[|contradiction].
  apply Bool.andb_true_iff in Pub as [Active Rows];apply Nat.ltb_lt in Rows.
  destruct Member as [E|[]].
  pose proof (f_equal fst E) as E1;pose proof (f_equal snd E) as E2;cbn [fst snd] in E1,E2;subst idx word;clear E.
  destruct (wc_slot_coordinates s g t (64*half+m) ShapeValid Active) as [_ [_ [_ P]]].
  set (p:=wc_slot_position s g t (64*half+m)) in *.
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
  specialize (Values m oc ltac:(lia) ltac:(lia) Active Rows);cbv zeta in Values;fold b p in Values.
  destruct (wc_guardb s g rows w x t half) eqn:Guard.
  - exact (wc_guarded_output_related_at params Admissible native s g rows plan w x t half m oc image_a image_b _ ShapeValid Wv Xv
      Guard ltac:(lia) ltac:(lia) Active (wc_slot_live_published s g rows t (64*half+m) oc ltac:(lia) Rows) Staged Conforming
      Values).
  - left;exact Values.
Qed.
Theorem wc_run_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native s g rows plan grid w x actions state final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wgmma_tf32_numerical_conformance params native ->
  (forall idx word,In (idx,word) (wc_log state) -> wc_published_related params s w x rows idx word) ->
  wc_run native s g rows plan grid w x actions state final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s g rows plan grid w x actions state final ShapeValid Wv Xv Conforming Prior Run.
  induction Run as [state|action actions state middle final Step Run IH];[exact Prior|apply IH].
  destruct Step as [unit state image_a image_b value Unit t half Tile Staged Values].
  intros idx word Member;cbn [wc_log] in Member;apply in_app_or in Member as [New|Old];[|exact (Prior idx word Old)].
  apply in_rev in New.
  exact (wc_unit_outputs_related params Admissible native s g rows plan w x t half image_a image_b value ShapeValid Wv Xv Conforming
    Staged Values idx word New).
Qed.
Theorem wc_initial_run_outputs_related_at : forall params,tc_profile_admissible params ->
  forall native s g rows plan grid w x actions final,
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x -> wgmma_tf32_numerical_conformance params native ->
  wc_run native s g rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related params s w x rows idx word.
Proof.
  intros params Admissible native s g rows plan grid w x actions final ShapeValid Wv Xv Conforming Run.
  exact (wc_run_outputs_related_at params Admissible native s g rows plan grid w x actions wc_initial final ShapeValid Wv Xv
    Conforming (fun idx word Member=>False_ind _ Member) Run).
Qed.
(** The documented-derived H100 instance. *)
Theorem wc_initial_run_outputs_related_documented : forall native s g rows plan grid w x actions final,
  h100_wgmma_tf32_documented_conformance native ->
  tg_shape_validb s=true -> tc_words_valid w -> tc_words_valid x ->
  wc_run native s g rows plan grid w x actions wc_initial final ->
  forall idx word,In (idx,word) (wc_log final) -> wc_published_related wgmma_tf32_documented_parameters s w x rows idx word.
Proof.
  intros native s g rows plan grid w x actions final Conforming ShapeValid Wv Xv Run.
  exact (wc_initial_run_outputs_related_at _ wgmma_documented_admissible native s g rows plan grid w x actions final ShapeValid Wv Xv
    Conforming Run).
Qed.
