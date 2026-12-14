(** * Output relation of the block-tap TF32 phase machine (spec/machine/Tf32PhaseBlockTapContraction.v).
    The native chain of an output of phase [ph] ([tb_steps s ph = tq_phase_steps s ph] chained
    [mma.sync.m16n8k8] in block-tap term order) and the declared source chain
    [tq_source_chain s (tb_weight_view s w) x b oc p] (the FP32 FMAs of the present terms in source
    order) meet at the same exact ideal of TF32 products: the block-tap indices are a permutation of the
    phase's terms (Tf32PhaseBlockTapTerms). So their FP32 words are within the existing per-output
    budget [tq_output_budget_at] (Tf32PhaseConvNumerics) units of [2^-149]. There is no guard: the
    caller's value premises on the packed weights [w] and the input [x] (every word valid, below
    [tc_limit] and zero or normal: [tc_words_valid], [tc_words_small], [tc_words_normal], i.e.
    [tc_okb] on every word) and the device premise are hypotheses.

    Final theorems:
    - [tb_finished_outputs_related_at : forall params, tc_profile_admissible params ->
         forall native s g rows grid w x state,
         mma_tf32_numerical_conformance params native -> tb_shape_validb s=true ->
         tb_geometry_validb s g=true -> 0<grid ->
         tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
         tc_words_normal w -> tc_words_normal x ->
         tb_run_inv native s g rows grid w x state -> tb_finished s g rows grid state ->
         forall idx, idx<rows*tq_out_plane s ->
         let r:=idx/tq_out_plane s in let b:=r/tq_out_channels s in let oc:=r mod tq_out_channels s in
         let j:=idx mod tq_out_plane s in
         exists v, tc_log_word (tg_log state) idx=Some v /\
           tc_output_related (tq_output_budget_at params s (tb_weight_view s w) x b oc j)
             (tq_source_chain s (tb_weight_view s w) x b oc j) v]
      (and [tb_finished_outputs_related], its A100 instance with [tq_output_budget]);
    - [tb_blocktap_machine_related_at : forall params, tc_profile_admissible params ->
         forall native s g rows grid w x,
         mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
         tb_shape_validb s=true -> tb_geometry_validb s g=true -> 0<grid ->
         tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
         tc_words_normal w -> tc_words_normal x ->
         (exists actions state, tb_run native s g rows grid w x actions tg_initial state /\
            tb_finished s g rows grid state) /\
         (forall actions state, tb_run native s g rows grid w x actions tg_initial state ->
            (forall action next, ~tb_step native s g rows grid w x action state next) ->
            tb_finished s g rows grid state /\
            forall idx, idx<rows*tq_out_plane s -> (let r, b, oc, j as above)
            exists v, tc_log_word (tg_log state) idx=Some v /\
              tc_output_related (tq_output_budget_at params s (tb_weight_view s w) x b oc j)
                (tq_source_chain s (tb_weight_view s w) x b oc j) v)]
      (and [tb_blocktap_machine_related], its A100 instance). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction
  Tf32PhaseBlockTapContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics Tf32PhaseConvNumerics.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseShape Tf32PhaseOutput Tf32PhaseBlockTapTerms Tf32PhaseBlockTapRuns.
Import ListNotations.
Open Scope Z_scope.

(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

(** ** The declared source chain under the value premises *)
Lemma tb_premised_norm_bound : forall s w x b oc p,tq_shape_validb s=true ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  tq_norm s w x b oc p<=tc_norm_limit.
Proof.
  intros s w x b oc p ShapeValid Wv Xv Ws Xs.
  pose proof (tqs_terms _ (tq_shape_validb_facts s ShapeValid)) as Terms.
  assert (Term:forall k,Z.abs (tq_term_units s w x b oc p k)<=2^410).
  { intros k;unfold tq_term_units,tq_weight_word,tq_input_word.
    destruct (tq_insideb s p k);[|cbn;lia].
    destruct (tc_small_units _ (Wv (tq_weight_index s oc k)) (Ws _)) as [uw [Uw Bw]].
    destruct (tc_small_units _ (Xv (tq_input_index s b p k)) (Xs _)) as [ux [Ux Bx]].
    unfold tc_units;rewrite Uw,Ux,Z.abs_mul.
    change (2^410) with (2^205*2^205);apply Z.mul_le_mono_nonneg;lia. }
  unfold tq_norm.
  assert (Each:zsum (tq_terms s) (fun k=>Z.abs (tq_term_units s w x b oc p k))<=zsum (tq_terms s) (fun _=>2^410))
    by (apply zsum_le;intros k _;apply Term).
  assert (Const:forall q,zsum q (fun _=>2^410)=Z.of_nat q*2^410) by (induction q;[reflexivity|rewrite zsum_succ,IHq;lia]).
  rewrite Const in Each;unfold tc_norm_limit.
  assert (Z.of_nat (tq_terms s)*2^410<=4096*2^410) by (apply Z.mul_le_mono_nonneg_r;lia).
  change (2^423) with (8192*2^410);lia.
Qed.

(** The source chain is finite and within the sequential budget (no guard: the premises hold on
    every word). *)
Lemma tb_source_error : forall s w x b oc p,tq_shape_validb s=true ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  exists us,floating_finite_units Binary32 (tq_source_chain s w x b oc p)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tq_ideal s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p).
Proof.
  intros s w x b oc p ShapeValid Wv Xv Ws Xs.
  pose proof (tq_shape_validb_facts s ShapeValid) as Shape.
  set (keep:=fun k=>tq_insideb s p k).
  set (L:=filter keep (seq 0 (tq_terms s))).
  set (a:=fun i=>tq_weight_word s w oc (nth i L 0%nat));set (c:=fun i=>tq_input_word s x b p (nth i L 0%nat)).
  assert (Chain:tq_source_chain s w x b oc p=tf32_chain_word a c (List.length L)).
  { unfold tq_source_chain,tq_source_step,tf32_chain_word.
    rewrite (tg_fold_filter keep (fun acc k=>fp32_fma_word (tf32_rna_word (w (tq_weight_index s oc k)))
      (tf32_rna_word (x (tq_input_index s b p k))) acc)).
    fold L;rewrite tg_fold_nth;reflexivity. }
  assert (Units:forall i,(i<List.length L)%nat ->
    floating_finite_units Binary32 (a i)=Some (tc_units (a i)) /\ floating_finite_units Binary32 (c i)=Some (tc_units (c i))).
  { intros i I;split;[unfold a,tq_weight_word|unfold c,tq_input_word];apply tc_small_word_units;
      (apply Wv||apply Xv||apply Ws||apply Xs). }
  assert (Sum:tf32_prefix_sum (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tq_ideal s w x b oc p).
  { unfold a,c,L;rewrite (tg_prefix_filter keep (fun k=>tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k))).
    unfold tq_ideal,tq_term_units;reflexivity. }
  assert (Abs:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)=tq_norm s w x b oc p).
  { rewrite tg_prefix_abs_sum;unfold a,c,L.
    rewrite (tg_prefix_filter keep (fun k=>Z.abs (tc_units (tq_weight_word s w oc k)*tc_units (tq_input_word s x b p k)))).
    unfold tq_norm,tq_term_units;apply zsum_ext;intros k _;unfold keep;destruct (tq_insideb s p k);reflexivity. }
  assert (Len:(List.length L<=tq_terms s)%nat) by (unfold L;rewrite <-(length_seq (tq_terms s) 0) at 2;apply filter_length_le).
  assert (Norm:tf32_prefix_abs (fun i=>tc_units (a i)*tc_units (c i)) (List.length L)<=tf32_source_norm_limit).
  { rewrite Abs;pose proof (tb_premised_norm_bound s w x b oc p ShapeValid Wv Xv Ws Xs) as Bound.
    unfold tf32_source_norm_limit,tc_norm_limit in *;exact Bound. }
  destruct (tf32_chain_error a c (fun i=>tc_units (a i)) (fun i=>tc_units (c i)) (List.length L) Units
    ltac:(pose proof (tqs_terms _ Shape);unfold tf32_source_step_limit;lia) Norm) as [us [Units' Bound]].
  exists us;rewrite Chain;split;[exact Units'|].
  rewrite Sum,Abs in Bound;unfold mma_tf32_seed_scale.
  assert (Steps:tf32_source_budget (List.length L) (tq_norm s w x b oc p)<=tf32_source_budget (tq_terms s) (tq_norm s w x b oc p)).
  { unfold tf32_source_budget;apply accumulation_steps_monotone;[exact Len|lia|lia|].
    unfold tq_norm;rewrite <-(zsum_zero (tq_terms s));apply zsum_le;intros;apply Z.abs_nonneg. }
  lia.
Qed.

(** ** One published output *)
Theorem tb_output_related_at : forall params,tc_profile_admissible params -> forall s g w x,
  tb_shape_validb s=true -> tb_geometry_validb s g=true ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  forall native t ph n m value,(ph<8)%nat -> (n<tb_slots s g)%nat -> (m<64)%nat ->
  mma_tf32_numerical_conformance params native ->
  tb_native_chain native s g w x t ph (16*(n/16)) (8*(m/8)) (n mod 16) (m mod 8) (seq 0 (tb_steps s ph)) 0 value ->
  tc_output_related
    (tq_output_budget_at params s (tb_weight_view s w) x (tb_tile_batch s g t) (tb_tile_channel s g t m) (tb_position s g t ph n))
    (tq_source_chain s (tb_weight_view s w) x (tb_tile_batch s g t) (tb_tile_channel s g t m) (tb_position s g t ph n)) value.
Proof.
  intros params Admissible s g w x ShapeValid GeometryValid Wv Xv Ws Xs Wn Xn native t ph n m value Ph N M Conforming Chain;right.
  pose proof (tbs_valid s (tb_shape_validb_facts s ShapeValid)) as QValid.
  assert (En:(16*(n/16)+n mod 16)%nat=n) by (pose proof (Nat.div_mod n 16 ltac:(lia));lia).
  assert (Em:(8*(m/8)+m mod 8)%nat=m) by (pose proof (Nat.div_mod m 8 ltac:(lia));lia).
  destruct (tb_output_error_at s g w x t ph (16*(n/16)) (8*(m/8)) (n mod 16) (m mod 8) ShapeValid GeometryValid
    Wv Xv Ws Xs Wn Xn Ph ltac:(apply Nat.mod_upper_bound;lia) ltac:(apply Nat.mod_upper_bound;lia) ltac:(rewrite En;exact N)
    params Admissible native value Conforming Chain) as [un [Un NativeBound]].
  rewrite En,Em,(tb_steps_eq s ph ShapeValid) in NativeBound.
  destruct (tb_source_error s (tb_weight_view s w) x (tb_tile_batch s g t) (tb_tile_channel s g t m) (tb_position s g t ph n)
    QValid (tb_view_valid s w Wv) Xv (tb_view_small s w Ws) Xs) as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tq_output_budget_at.
  rewrite (tb_position_phase s g ShapeValid GeometryValid t ph n Ph N).
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

(** ** Every published output of a finished state *)
Theorem tb_finished_outputs_related_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x state,
  mma_tf32_numerical_conformance params native -> tb_shape_validb s=true -> tb_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  tb_run_inv native s g rows grid w x state -> tb_finished s g rows grid state ->
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget_at params s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v.
Proof.
  intros params Admissible native s g rows grid w x state Conforming ShapeValid GeometryValid GridPositive Wv Xv Ws Xs Wn Xn Inv Done
    idx Bound r b oc j.
  pose proof (tb_finished_permutation native s g rows grid w x ShapeValid GeometryValid GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (tg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  exists v;split;[exact (tc_log_word_in _ _ _ (tbi_nodup _ _ _ _ _ _ _ _ Inv) Member)|].
  destruct (tbi_sound _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  destruct (tb_out_recover s g rows grid w x ShapeValid GeometryValid GridPositive idx Bound)
    as [_ [Ph [N [M [_ [Rl [Pos [Bt Ch]]]]]]]].
  set (t:=tb_out_tile s g idx) in *;set (ph:=tb_out_ph s idx) in *;set (n:=tb_out_n s g idx) in *;set (m:=tb_out_m s idx) in *.
  assert (B:b=tb_tile_batch s g t) by (rewrite <-Bt;reflexivity).
  assert (O:oc=tb_tile_channel s g t m) by (rewrite <-Ch;reflexivity).
  assert (J:j=tb_position s g t ph n) by (rewrite Pos;reflexivity).
  rewrite B,O,J.
  assert (Ar:(tb_tile_batch s g t*tq_out_channels s+tb_tile_channel s g t m<rows)%nat).
  { rewrite <-Bt,<-Ch;unfold tb_out_batch,tb_out_channel;cbv zeta.
    pose proof (Nat.div_mod (tb_out_row s idx) (tq_out_channels s)
      ltac:(pose proof (tqs_oc _ (tq_shape_validb_facts s (tbs_valid s (tb_shape_validb_facts s ShapeValid))));lia)).
    unfold tb_out_row in *;cbv zeta in *;lia. }
  exact (tb_output_related_at params Admissible s g w x ShapeValid GeometryValid Wv Xv Ws Xs Wn Xn native t ph n m _ Ph N M
    Conforming (Values ph n m Ph N M Ar)).
Qed.
Theorem tb_finished_outputs_related : forall native s g rows grid w x state,
  a100_mma_tf32_numerical_conformance native -> tb_shape_validb s=true -> tb_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  tb_run_inv native s g rows grid w x state -> tb_finished s g rows grid state ->
  forall idx,(idx<rows*tq_out_plane s)%nat ->
  let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
  let j:=(idx mod tq_out_plane s)%nat in
  exists v,tc_log_word (tg_log state) idx=Some v /\
    tc_output_related (tq_output_budget s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v.
Proof. exact (tb_finished_outputs_related_at _ a100_tc_profile_admissible). Qed.

(** ** The machine from the initial state *)
Theorem tb_blocktap_machine_related_at : forall params,tc_profile_admissible params -> forall native s g rows grid w x,
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  tb_shape_validb s=true -> tb_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  (exists actions state,tb_run native s g rows grid w x actions tg_initial state /\ tb_finished s g rows grid state) /\
  (forall actions state,tb_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tb_step native s g rows grid w x action state next) ->
    tb_finished s g rows grid state /\
    forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    exists v,tc_log_word (tg_log state) idx=Some v /\
      tc_output_related (tq_output_budget_at params s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v).
Proof.
  intros params Admissible native s g rows grid w x Conforming Responds ShapeValid GeometryValid GridPositive Wv Xv Ws Xs Wn Xn.
  split;[exact (tb_finished_run_exists_initial native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible
    Conforming Responds Wv Xv Ws Xs Wn Xn)|].
  intros actions state Run Stuck.
  pose proof (tb_run_inv_preserved native s g rows grid w x ShapeValid GeometryValid GridPositive actions tg_initial state
    ltac:(apply tb_initial_inv;assumption) Run) as Inv.
  pose proof (tb_maximal_finished_initial native s g rows grid w x ShapeValid GeometryValid GridPositive params Admissible
    Conforming Responds Wv Xv Ws Xs Wn Xn actions state Run Stuck) as Done.
  split;[exact Done|].
  exact (tb_finished_outputs_related_at params Admissible native s g rows grid w x state Conforming ShapeValid GeometryValid
    GridPositive Wv Xv Ws Xs Wn Xn Inv Done).
Qed.
Theorem tb_blocktap_machine_related : forall native s g rows grid w x,
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  tb_shape_validb s=true -> tb_geometry_validb s g=true -> (0<grid)%nat ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x -> tc_words_normal w -> tc_words_normal x ->
  (exists actions state,tb_run native s g rows grid w x actions tg_initial state /\ tb_finished s g rows grid state) /\
  (forall actions state,tb_run native s g rows grid w x actions tg_initial state ->
    (forall action next,~tb_step native s g rows grid w x action state next) ->
    tb_finished s g rows grid state /\
    forall idx,(idx<rows*tq_out_plane s)%nat ->
    let r:=(idx/tq_out_plane s)%nat in let b:=(r/tq_out_channels s)%nat in let oc:=(r mod tq_out_channels s)%nat in
    let j:=(idx mod tq_out_plane s)%nat in
    exists v,tc_log_word (tg_log state) idx=Some v /\
      tc_output_related (tq_output_budget s (tb_weight_view s w) x b oc j) (tq_source_chain s (tb_weight_view s w) x b oc j) v).
Proof. exact (tb_blocktap_machine_related_at _ a100_tc_profile_admissible). Qed.
