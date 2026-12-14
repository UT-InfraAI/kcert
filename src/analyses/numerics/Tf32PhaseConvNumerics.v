(** * Output relation of the TF32 phase machine (#442).
    For a guarded tile, the native chain of an output's [ceil(|terms(phase)|/8)] instructions and the
    declared source chain (the FP32 FMAs of the present terms) meet at the same exact ideal of TF32
    products, so their FP32 words are within [tq_output_budget] units of [2^-149]. A tile that fails
    the guard publishes the source word itself. The device premise
    [a100_mma_tf32_numerical_conformance] is an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape Tf32PhaseOutput Tf32PhaseRuns.
Import ListNotations.
Open Scope Z_scope.

(** Per-output budget in FP32 units of [2^-149]: the sequential budget of [K] FMAs plus the chained
    instructions of the output's phase class. *)
Definition tq_output_budget s w x b oc p :=
  budget_ceil (tf32_source_budget (tq_terms s) (tq_norm s w x b oc p)+
    tc_a100_budget (tq_phase_steps s (tq_pos_phase s p)*10) (tq_norm s w x b oc p)) mma_tf32_seed_scale.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The budget of a TF32 m16n8k8 profile (#561); the A100 budget above is its A100 instance. *)
Definition tq_output_budget_at params s w x b oc p :=
  budget_ceil (tf32_source_budget (tq_terms s) (tq_norm s w x b oc p)+
    tc_budget params (tq_phase_steps s (tq_pos_phase s p)*mma_tf32_rounding_allowances params) (tq_norm s w x b oc p)) mma_tf32_seed_scale.
Lemma tq_output_budget_profile : forall s w x b oc p,
  tq_output_budget s w x b oc p=tq_output_budget_at a100_mma_tf32_envelope_parameters s w x b oc p.
Proof. reflexivity. Qed.

(** The source chain of a guarded output is finite and within the sequential budget. *)
Lemma tq_guarded_source_error : forall s gm w x,tq_shape_validb s=true -> tq_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x ->
  forall tile oc n,tq_guardb s gm w x tile=true -> (oc<tq_out_channels s)%nat -> (n<tg_slots gm)%nat ->
  tq_slot_activeb s gm tile n=true ->
  let b:=tq_tile_batch s gm tile in let p:=tq_slot_position s gm tile n in
  exists us,floating_finite_units Binary32 (tq_source_chain s w x b oc p)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tq_ideal s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p).
Proof.
  intros s gm w x ShapeValid GeometryValid WeightsValid InputsValid tile oc n Guard Oc N A b p.
  pose proof (tq_shape_validb_facts s ShapeValid) as Shape.
  assert (En:(8*(n/8)+n mod 8)%nat=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
  assert (Eoc:(oc+0)%nat=oc) by lia.
  set (keep:=fun k=>tq_insideb s p k).
  set (L:=filter keep (seq 0 (tq_terms s))).
  set (a:=fun i=>tq_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tq_input_word s x b p (nth i L 0%nat)).
  assert (Chain:tq_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
  { unfold tq_source_chain,tq_source_step,tf32_chain_word.
    rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tq_weight_index s oc k)))
      (tf32_rna_word (x (tq_input_index s b p k))) acc)).
    fold L;rewrite tg_fold_nth;reflexivity. }
  assert (Weights:forall index,(index<tq_out_channels s*tq_terms s)%nat -> tc_smallb (w index)=true).
  { intros index Bound;exact (tq_guard_weights s gm w x tile oc (8*(n/8)) 0 (n mod 8) Guard ltac:(lia)
      ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite Nat.add_0_r;exact Oc) ltac:(rewrite En;exact N)
      ltac:(rewrite En;reflexivity) index Bound). }
  assert (Inputs:forall k,(k<tq_terms s)%nat -> tq_insideb s p k=true -> tc_smallb (x (tq_input_index s b p k))=true).
  { intros k K Inside.
    pose proof (tq_guard_inputs s gm w x tile oc (8*(n/8)) 0 (n mod 8) ShapeValid Guard
      ltac:(lia) ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite Nat.add_0_r;exact Oc) ltac:(rewrite En;exact N)
      ltac:(rewrite En;exact A) ltac:(rewrite En;reflexivity) k K) as G.
    rewrite En in G;apply G;exact Inside. }
  assert (Units:forall i,(i<List.length L)%nat ->
    floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
  { intros i I;destruct (tg_filter_member keep (tq_terms s) i I) as [K Inside];fold L in K,Inside.
    split.
    - unfold a,tq_weight_word;apply tc_small_word_units;[apply WeightsValid|].
      apply Weights,(tq_weight_index_bound s Shape);lia.
    - unfold c,tq_input_word;apply tc_small_word_units;[apply InputsValid|].
      apply Inputs;[lia|exact Inside]. }
  assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tq_ideal s w x b oc p).
  { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k))).
    unfold tq_ideal,tq_term_units;reflexivity. }
  assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tq_norm s w x b oc p).
  { rewrite tg_prefix_abs_sum;unfold a,c,L.
    rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k)))).
    unfold tq_norm,tq_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tq_insideb s p k);reflexivity. }
  assert (Len:(List.length L<=tq_terms s)%nat) by (unfold L;rewrite <-(length_seq (tq_terms s) 0) at 2;apply filter_length_le).
  assert (Norm:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)<=tf32_source_norm_limit).
  { rewrite Abs.
    pose proof (tq_norm_bound s gm w x tile oc (8*(n/8)) 0 (n mod 8) ShapeValid WeightsValid InputsValid Guard
      ltac:(lia) ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite Nat.add_0_r;exact Oc)
      ltac:(rewrite En;exact N) ltac:(rewrite En;exact A) ltac:(rewrite En;reflexivity)) as Bound.
    rewrite Nat.add_0_r,En in Bound;unfold tf32_source_norm_limit,tc_norm_limit in *;exact Bound. }
  destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
    ltac:(pose proof (tqs_terms _ Shape);unfold tf32_source_step_limit;lia) Norm) as [us [Units' Bound]].
  exists us;rewrite Chain;split;[exact Units'|].
  rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
  assert (Steps:tf32_source_budget (List.length L) (tq_norm s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p)).
  { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
    unfold tq_norm;rewrite <-(zsum_zero (tq_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
  lia.
Qed.

(** Guarded outputs: the native chain is within the output budget of the source chain. *)
Theorem tq_guarded_output_related_at : forall params,tc_profile_admissible params -> forall s gm w x,tq_shape_validb s=true -> tq_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x -> 
  forall native tile oc n value,tq_guardb s gm w x tile=true -> (oc<tq_out_channels s)%nat -> (n<tg_slots gm)%nat ->
  tq_slot_activeb s gm tile n=true ->
  mma_tf32_numerical_conformance params native ->
  tq_native_chain native s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tq_slot_steps s gm tile n)) 0 value ->
  tc_output_related (tq_output_budget_at params s w x (tq_tile_batch s gm tile) oc (tq_slot_position s gm tile n))
    (tq_source_chain s w x (tq_tile_batch s gm tile) oc (tq_slot_position s gm tile n)) value.
Proof.
  intros params Admissible s gm w x ShapeValid GeometryValid WeightsValid InputsValid native tile oc n value Guard Oc N A Conforming Chain;right.
  pose proof (tq_shape_validb_facts s ShapeValid) as Shape.
  assert (Eoc:(16*(oc/16)+oc mod 16)%nat=oc) by (pose proof (Nat.div_mod oc 16 ltac:(lia));lia).
  assert (En:(8*(n/8)+n mod 8)%nat=n) by (pose proof (Nat.div_mod n 8 ltac:(lia));lia).
  unfold tq_slot_steps in Chain.
  destruct (tq_guarded_output_error_at s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) ShapeValid GeometryValid
    WeightsValid InputsValid Guard ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia)
    ltac:(rewrite Eoc;exact Oc) ltac:(rewrite En;exact N) ltac:(rewrite En;exact A) ltac:(rewrite En;reflexivity)
    params Admissible native value Conforming ltac:(rewrite En;exact Chain)) as [un [Un NativeBound]].
  rewrite Eoc,En in NativeBound.
  destruct (tq_guarded_source_error s gm w x ShapeValid GeometryValid WeightsValid InputsValid tile oc n Guard Oc N A)
    as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tq_output_budget_at.
  rewrite (tq_active_slot_phase s gm tile n Shape A).
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.
Theorem tq_guarded_output_related : forall s gm w x,tq_shape_validb s=true -> tq_geometry_validb s gm=true ->
  tc_words_valid w -> tc_words_valid x -> 
  forall native tile oc n value,tq_guardb s gm w x tile=true -> (oc<tq_out_channels s)%nat -> (n<tg_slots gm)%nat ->
  tq_slot_activeb s gm tile n=true ->
  a100_mma_tf32_numerical_conformance native ->
  tq_native_chain native s gm w x tile (16*(oc/16)) (8*(n/8)) (oc mod 16) (n mod 8) (seq 0 (tq_slot_steps s gm tile n)) 0 value ->
  tc_output_related (tq_output_budget s w x (tq_tile_batch s gm tile) oc (tq_slot_position s gm tile n))
    (tq_source_chain s w x (tq_tile_batch s gm tile) oc (tq_slot_position s gm tile n)) value.
Proof. exact (tq_guarded_output_related_at _ a100_tc_profile_admissible). Qed.

(** A finished reachable state publishes exactly one word per output: a native chain related to the
    source chain, or the source chain itself. *)
Theorem tq_finished_outputs_related_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x state,
  mma_tf32_numerical_conformance params native -> tq_shape_validb s=true -> tq_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tq_run_inv native s g rows grid w x state -> tq_finished s g rows grid state ->
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget_at params s w x b oc j) (tq_source_chain s w x b oc j) v.
Proof.
  intros params Admissible native s g rows grid w x state Conforming ShapeValid GeometryValid GridPositive WeightsValid InputsValid Inv Done idx Bound
    r b oc j.
  pose proof (tq_shape_validb_facts s ShapeValid) as Shape.
  pose proof (tq_finished_permutation native s g rows grid w x ShapeValid GeometryValid GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (tg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  exists v;split;[exact (tc_log_word_in _ _ _ (tqi_nodup _ _ _ _ _ _ _ _ Inv) Member)|].
  destruct (tqi_sound _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  set (t:=tq_out_tile s g idx) in *.
  destruct (tq_tile_outputs_complete s g rows grid ShapeValid GeometryValid GridPositive idx V Bound) as [Tile Out].
  fold t in Tile,Out.
  destruct (tq_tile_outputs_member s g rows grid GridPositive _ _ _ _ Out) as [m [n [M [N [A [Ar [Idx Val]]]]]]].
  rewrite Val.
  pose proof (tq_tile_channel_bound s g grid ShapeValid GeometryValid GridPositive t m M) as Ch.
  set (bt:=tq_tile_batch s g t) in *;set (ch:=tq_tile_channel s g t m) in *;set (p:=tq_slot_position s g t n) in *.
  destruct (tq_slot_recovery s g rows grid ShapeValid GeometryValid GridPositive t n Tile N A) as [Pp _];fold p in Pp.
  pose proof (tq_out_plane_positive s Shape) as OP0.
  unfold tq_output_index in Idx.
  assert (R:r=(bt*tq_out_channels s+ch)%nat) by (unfold r;rewrite Idx;apply (tc_div_eq _ _ _ p);lia).
  assert (J:j=p) by (unfold j;rewrite Idx;apply (tc_mod_eq _ _ (bt*tq_out_channels s+ch));lia).
  assert (B:b=bt) by (unfold b;rewrite R;apply (tc_div_eq _ _ bt ch);lia).
  assert (O:oc=ch) by (unfold oc;rewrite R;apply (tc_mod_eq _ _ bt);lia).
  rewrite B,O,J.
  specialize (Values m n M N A Ar);cbv zeta in Values;fold bt ch p in Values.
  destruct (tq_guardb s g w x t) eqn:Guard.
  - exact (tq_guarded_output_related_at params Admissible s g w x ShapeValid GeometryValid WeightsValid InputsValid native t ch n (V m n) Guard Ch N A
      Conforming Values).
  - rewrite Values;left;reflexivity.
Qed.
Theorem tq_finished_outputs_related : forall native s g rows grid w x state,
  a100_mma_tf32_numerical_conformance native -> tq_shape_validb s=true -> tq_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> 
  tq_run_inv native s g rows grid w x state -> tq_finished s g rows grid state ->
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget s w x b oc j) (tq_source_chain s w x b oc j) v.
Proof. exact (tq_finished_outputs_related_at _ a100_tc_profile_admissible). Qed.
