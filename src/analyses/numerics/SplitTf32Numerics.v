(** * Output relation of the split-TF32 GEMM machine (#433).
    For a guarded tile, the native chain of [3*ceil(kact/8)] instructions and
    the declared source chain of [3*kact] FMAs meet at the same exact ideal,
    the sum of the [3*kact] TF32 terms [lo a*hi b, hi a*lo b, hi a*hi b], so
    their FP32 words are within [sg_output_budget] units of [2^-149]. A tile
    that fails the guard publishes the source word itself. The device premise
    [a100_mma_tf32_numerical_conformance] is an explicit hypothesis. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics.
Import ListNotations.
Open Scope Z_scope.

(** The running bound of every accepted source chain stays inside the FP32
    range (#444): computed once. *)
Lemma sg_source_headroom : sg_norm_limit+tf32_source_budget sg_fma_limit sg_norm_limit<=2^425.
Proof. vm_compute;discriminate. Qed.

(** The source chain of a guarded output is finite and within the sequential budget. *)
Theorem sg_source_error : forall s A B kact r c,gt_arith s=GtSplitTf32 -> tc_words_valid A -> tc_words_valid B ->
  (forall k,(k<kact)%nat -> sg_smallb (A (gt_a_index s r k))=true /\ sg_smallb (B (gt_b_index s r k c))=true) ->
  (kact<=sg_kact_limit)%nat ->
  exists us,floating_finite_units Binary32 (gt_chain s A B kact r c)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-sg_ideal s A B kact r c)<=tf32_source_budget (3*kact) (sg_norm s A B kact r c).
Proof.
  intros s A B kact r c Split AValid BValid Small Limit.
  set (a:=sg_src_a s A r);set (b:=sg_src_b s B r c).
  assert (Units:forall t,(t<3*kact)%nat ->
    floating_finite_units Binary32 (a t)=Some (tc_units (a t)) /\ floating_finite_units Binary32 (b t)=Some (tc_units (b t))).
  { intros t T;destruct (sg_src_operands s A B kact r c Split AValid BValid Small Limit t T) as [Oa [_ [Ob _]]].
    split;apply tc_finite_units;assumption. }
  assert (Norm:tf32_prefix_abs (fun t=>(tc_units (a t)*tc_units (b t))%Z) (3*kact)<=sg_norm_limit).
  { rewrite tc_prefix_abs_zsum.
    pose proof (sg_norm_bound s A B kact r c Split AValid BValid Small Limit) as N;unfold sg_norm,sg_term in N.
    exact N. }
  destruct (tf32_chain_error_within sg_fma_limit sg_norm_limit ltac:(vm_compute;discriminate) sg_source_headroom
    a b (fun t=>tc_units (a t)) (fun t=>tc_units (b t)) (3*kact) Units
    ltac:(unfold sg_fma_limit;lia) Norm) as [us [Units' Bound]].
  exists us;split.
  - rewrite (sg_chain_terms s A B kact r c Split);exact Units'.
  - rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in Bound;unfold sg_ideal,sg_norm,sg_term.
    unfold mma_tf32_seed_scale;exact Bound.
Qed.
Theorem sg_guarded_source_error : forall s t A B kact tile rho gam,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  exists us,floating_finite_units Binary32 (gt_chain s A B kact r c)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-sg_ideal s A B kact r c)<=tf32_source_budget (3*kact) (sg_norm s A B kact r c).
Proof.
  intros s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit r c.
  exact (sg_source_error s A B kact r c (sg_split_arith_of s ShapeValid) AValid BValid
    (sg_source_small s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit) Limit).
Qed.

(** Per-output budget in FP32 units of [2^-149]: output [(r, c)] of the source. *)
Definition sg_output_budget s A B kact r c :=
  budget_ceil (tf32_source_budget (3*kact) (sg_norm s A B kact r c)+
    tc_a100_budget (sg_instructions kact*10) (sg_norm s A B kact r c)) mma_tf32_seed_scale.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The budget of a TF32 m16n8k8 profile (#561); the A100 budget above is its A100 instance. *)
Definition sg_output_budget_at params s A B kact r c :=
  budget_ceil (tf32_source_budget (3*kact) (sg_norm s A B kact r c)+
    tc_budget params (sg_instructions kact*mma_tf32_rounding_allowances params) (sg_norm s A B kact r c)) mma_tf32_seed_scale.
Lemma sg_output_budget_profile : forall s A B kact r c,
  sg_output_budget s A B kact r c=sg_output_budget_at a100_mma_tf32_envelope_parameters s A B kact r c.
Proof. reflexivity. Qed.

(** Guarded outputs: the native word is within the output budget of the source word. *)
Theorem sg_guarded_output_related_at : forall params,sg_profile_admissible params -> forall s t A B kact tile rho gam native value,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  mma_tf32_numerical_conformance params native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  tc_output_related (sg_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) value.
Proof.
  intros params Admissible s t A B kact tile rho gam native value ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit Conforming Chain r c;right.
  destruct (sg_guarded_output_error_at s t A B kact tile rho gam ShapeValid TileValid AValid BValid ASplit BSplit Guard Rho Gam Limit
    params Admissible native value Conforming Chain) as [un [Un NativeBound]].
  destruct (sg_guarded_source_error s t A B kact tile rho gam ShapeValid TileValid AValid BValid Guard Rho Gam Limit)
    as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold sg_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.
Theorem sg_guarded_output_related : forall s t A B kact tile rho gam native value,
  sg_shape_validb s=true -> sg_tile_validb s t=true -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B ->
  sg_guardb s t A B kact tile=true -> (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native ->
  sg_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (sg_instructions kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  tc_output_related (sg_output_budget s A B kact r c) (gt_chain s A B kact r c) value.
Proof. exact (sg_guarded_output_related_at _ a100_sg_profile_admissible). Qed.

(** A finished reachable state publishes exactly one word per active output,
    equal to the source word or within the output budget of it. *)
Theorem sg_finished_outputs_related_at : forall params,sg_profile_admissible params -> forall native s t A B rows kact grid state,
  mma_tf32_numerical_conformance params native -> sg_shape_validb s=true -> sg_tile_validb s t=true ->
  (rows<=gt_rows_cap s)%nat -> (0<grid)%nat -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (kact<=sg_kact_limit)%nat ->
  sg_run_inv native s t A B rows kact grid state -> sg_finished s t rows grid state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    tc_output_related (sg_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) v.
Proof.
  intros params Admissible native s t A B rows kact grid state Conforming ShapeValid TileValid RowsCap GridPositive AValid BValid ASplit BSplit Limit Inv Done
    idx Bound r c.
  pose proof (sg_finished_permutation native s t A B rows kact grid TileValid RowsCap GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (sg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  assert (Word:sg_log_word (sg_log state) idx=Some v).
  { pose proof (sgi_nodup _ _ _ _ _ _ _ _ _ Inv) as Distinct;clear -Distinct Member.
    induction (sg_log state) as [|[i u] log IH];[destruct Member|].
    cbn [map fst] in Distinct;apply NoDup_cons_iff in Distinct as [Fresh Distinct].
    cbn [sg_log_word];destruct Member as [Same|Member].
    - injection Same as -> ->;rewrite Nat.eqb_refl;reflexivity.
    - destruct (Nat.eqb_spec i idx) as [->|Other];[|exact (IH Member Distinct)].
      exfalso;apply Fresh,in_map_iff;exists (idx,v);split;[reflexivity|exact Member]. }
  exists v;split;[exact Word|].
  destruct (sgi_sound _ _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
  destruct (sg_tile_outputs_complete native s t A B rows kact grid TileValid RowsCap GridPositive idx V Bound) as [Tile [Rho [Gam Out]]].
  set (tile:=sg_out_tile s t idx) in *.
  set (rho:=sg_out_rho s t idx) in *;set (gam:=sg_out_gam s t idx) in *.
  destruct (sg_tile_outputs_member native s t A B rows kact grid TileValid RowsCap GridPositive _ _ _ _ Out) as [rho' [gam' [Rho' [Gam' [Owned [Idx Val]]]]]].
  pose proof (sg_n_positive native s t A B rows kact grid TileValid RowsCap GridPositive) as N0.
  destruct (gt_col_window s t (sg_geometry_of s t TileValid) tile) as [_ Cw].
  assert (Cl:(gt_col_base s t tile+gam'<gt_columns s)%nat) by lia.
  assert (Ed:(idx/gt_columns s*gt_columns s+idx mod gt_columns s=
    (gt_row_base s t tile+rho')*gt_columns s+(gt_col_base s t tile+gam'))%nat)
    by (rewrite <-Idx;pose proof (Nat.div_mod_eq idx (gt_columns s));lia).
  destruct (gt_rep (gt_columns s) _ _ _ _ (Nat.mod_upper_bound idx (gt_columns s) ltac:(lia)) Cl Ed) as [Rr Cc].
  fold r c in Rr,Cc.
  rewrite Val.
  specialize (Values rho' gam' Rho' Gam' Owned).
  rewrite Rr,Cc.
  destruct (sg_guardb s t A B kact tile) eqn:Guard.
  - exact (sg_guarded_output_related_at params Admissible s t A B kact tile rho' gam' native (V rho' gam') ShapeValid TileValid AValid BValid ASplit BSplit Guard
      Rho' Gam' Limit Conforming Values).
  - left;exact Values.
Qed.
Theorem sg_finished_outputs_related : forall native s t A B rows kact grid state,
  a100_mma_tf32_numerical_conformance native -> sg_shape_validb s=true -> sg_tile_validb s t=true ->
  (rows<=gt_rows_cap s)%nat -> (0<grid)%nat -> tc_words_valid A -> tc_words_valid B -> sg_words_split_ok A -> sg_words_split_ok B -> (kact<=sg_kact_limit)%nat ->
  sg_run_inv native s t A B rows kact grid state -> sg_finished s t rows grid state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    tc_output_related (sg_output_budget s A B kact r c) (gt_chain s A B kact r c) v.
Proof. exact (sg_finished_outputs_related_at _ a100_sg_profile_admissible). Qed.
