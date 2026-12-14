(** * Numerical relation of the single-pass TF32 GEMM under the input range (tf32-input-precondition).
    The proofs of Tf32MmaGemmNumerics.v at the limits of analyses/split_tf32/Tf32MmaGemmPremiseRange.v: the
    sequential source chain of up to [tm_free_kact_limit] K positions over words in range is finite and within its
    budget, so every published word of a finished run is within the output budget of the source word. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingBits FloatingValue FloatingCompute FloatingNumericalBudget AccumulationBudget
 RuntimeBinding RuntimeMemory.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm SplitTf32Gemm Tf32MmaGemm Tf32MmaGemmUnguarded.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses.tf32mma Require Import Tf32MmaLayout Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput Tf32MmaRuns
 Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRuns Tf32ConvDischarge.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry GemmSourceIteration.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output SplitTf32Runs Tf32MmaGemmOutput Tf32MmaGemmOrder Tf32MmaGemmRuns
 Tf32MmaGemmPremiseRange.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32MmaGemmNumerics.
Import ListNotations.
Open Scope Z_scope.
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].

(** The running bound of the longest premised source chain stays inside the FP32 range. *)
Lemma tmf_source_headroom : tmf_norm_limit+tf32_source_budget tm_free_kact_limit tmf_norm_limit<=2^425.
Proof. vm_compute;discriminate. Qed.

(** ** The source chain and the output relation under the input range *)
Theorem tmf_source_error : forall s A B kact r c,gt_arith s=GtTf32 -> tm_words_in_range A -> tm_words_in_range B ->
  (kact<=tm_free_kact_limit)%nat ->
  exists us,floating_finite_units Binary32 (gt_chain s A B kact r c)=Some us /\
  Z.abs (mma_tf32_seed_scale*us-tm_ideal s A B kact r c)<=tf32_source_budget kact (tm_norm s A B kact r c).
Proof.
  intros s A B kact r c Single Ar Br Limit.
  set (a:=tm_src_a s A r);set (b:=tm_src_b s B r c).
  assert (Units:forall t,(t<kact)%nat ->
    floating_finite_units Binary32 (a t)=Some (tc_units (a t)) /\ floating_finite_units Binary32 (b t)=Some (tc_units (b t))).
  { intros t T;split;apply tc_finite_units;unfold a,b,tm_src_a,tm_src_b;
      [exact (proj1 (proj2 (proj2 (tmf_rna_operand _ (Ar _)))))|exact (proj1 (proj2 (proj2 (tmf_rna_operand _ (Br _)))))]. }
  assert (Norm:tf32_prefix_abs (fun t=>(tc_units (a t)*tc_units (b t))%Z) kact<=tmf_norm_limit).
  { rewrite tc_prefix_abs_zsum.
    pose proof (tmf_norm_bound s A B kact r c Ar Br Limit) as N;unfold tm_norm,tm_term in N.
    exact N. }
  destruct (tf32_chain_error_within tm_free_kact_limit tmf_norm_limit ltac:(vm_compute;discriminate) tmf_source_headroom
    a b (fun t=>tc_units (a t)) (fun t=>tc_units (b t)) kact Units Limit Norm) as [us [Units' Bound]].
  exists us;split.
  - rewrite (tm_chain_terms s A B kact r c Single);exact Units'.
  - rewrite tc_prefix_sum_zsum,tc_prefix_abs_zsum in Bound;unfold tm_ideal,tm_norm,tm_term.
    unfold mma_tf32_seed_scale;exact Bound.
Qed.

Theorem tmf_output_related_at : forall params,tmf_profile_admissible params -> forall s t A B kact tile rho gam native value,
  tm_shape_validb s=true -> sg_tile_validb s t=true -> tm_words_in_range A -> tm_words_in_range B -> tc_words_normal A -> tc_words_normal B ->
  (rho<gt_bm t)%nat -> (gam<gt_bn t)%nat -> (kact<=tm_free_kact_limit)%nat ->
  mma_tf32_numerical_conformance params native ->
  tm_native_chain native s t A B kact tile (16*(rho/16)) (8*(gam/8)) (rho mod 16) (gam mod 8)
    (seq 0 (tm_steps kact)) 0 value ->
  let r:=(gt_row_base s t tile+rho)%nat in let c:=(gt_col_base s t tile+gam)%nat in
  tc_output_related (tm_output_budget_at params s A B kact r c) (gt_chain s A B kact r c) value.
Proof.
  intros params Admissible s t A B kact tile rho gam native value ShapeValid TileValid Ar Br ANormal BNormal Rho Gam Limit Conforming Chain r c;right.
  pose proof (tm_words_in_range_valid A Ar) as AValid;pose proof (tm_words_in_range_valid B Br) as BValid.
  pose proof (tm_guard_discharged s t A B kact tile Ar Br ANormal BNormal) as Guard.
  destruct (tmf_output_error_at s t A B kact tile rho gam ShapeValid TileValid AValid BValid ANormal BNormal Guard Rho Gam Limit Ar Br
    params Admissible native value Conforming Chain) as [un [Un NativeBound]].
  destruct (tmf_source_error s A B kact r c (tm_arith_of s ShapeValid) Ar Br Limit) as [us [Us SourceBound]].
  exists us,un;split;[exact Us|split;[exact Un|]].
  unfold tm_output_budget_at.
  exact (mma_tf32_source_endpoint_budget _ us un _ _ SourceBound NativeBound).
Qed.

(** A finished reachable state publishes exactly one word per active output, within the output budget of the
    source word ([gt_output]: +0 where a mask discards the output, #1334). *)
Theorem tmf_finished_outputs_related_at : forall params,tmf_profile_admissible params -> forall native s t A B rows kact grid state,
  mma_tf32_numerical_conformance params native -> tm_shape_validb s=true -> sg_tile_validb s t=true ->
  (rows<=gt_rows_cap s)%nat -> (0<grid)%nat -> tm_words_in_range A -> tm_words_in_range B -> tc_words_normal A -> tc_words_normal B -> (kact<=tm_free_kact_limit)%nat ->
  tm_run_inv native s t A B rows kact grid state -> sg_finished s t rows grid state ->
  forall idx,(idx<rows*gt_columns s)%nat ->
  let r:=(idx/gt_columns s)%nat in let c:=(idx mod gt_columns s)%nat in
  exists v,sg_log_word (sg_log state) idx=Some v /\
    tc_output_related (tm_output_budget_at params s A B kact r c) (gt_output s A B kact r c) v.
Proof.
  intros params Admissible native s t A B rows kact grid state Conforming ShapeValid TileValid RowsCap GridPositive Ar Br ANormal BNormal Limit Inv Done
    idx Bound r c.
  pose proof (tm_finished_permutation native s t A B rows kact grid TileValid RowsCap GridPositive state Inv Done) as Perm.
  assert (In idx (map fst (sg_log state))) as Listed by (apply (Permutation_in _ (Permutation_sym Perm)),in_seq;lia).
  apply in_map_iff in Listed as [[i v] [E Member]];cbn in E;subst i.
  assert (Word:sg_log_word (sg_log state) idx=Some v).
  { pose proof (tmi_nodup _ _ _ _ _ _ _ _ _ Inv) as Distinct;clear -Distinct Member.
    induction (sg_log state) as [|[i u] log IH];[destruct Member|].
    cbn [map fst] in Distinct;apply NoDup_cons_iff in Distinct as [Fresh Distinct].
    cbn [sg_log_word];destruct Member as [Same|Member].
    - injection Same as -> ->;rewrite Nat.eqb_refl;reflexivity.
    - destruct (Nat.eqb_spec i idx) as [->|Other];[|exact (IH Member Distinct)].
      exfalso;apply Fresh,in_map_iff;exists (idx,v);split;[reflexivity|exact Member]. }
  exists v;split;[exact Word|].
  destruct (tmi_sound _ _ _ _ _ _ _ _ _ Inv idx v Member) as [_ [_ [V [Values ->]]]].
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
  rewrite Rr,Cc,(tm_keepb_output s t A B kact rows tile rho' gam' Rho' Gam' Owned).
  destruct (tm_keepb s t tile rho' gam');[|left;exact Values].
  rewrite (tm_guard_discharged s t A B kact tile Ar Br ANormal BNormal) in Values.
  exact (tmf_output_related_at params Admissible s t A B kact tile rho' gam' native (V rho' gam') ShapeValid TileValid Ar Br ANormal BNormal
    Rho' Gam' Limit Conforming Values).
Qed.

