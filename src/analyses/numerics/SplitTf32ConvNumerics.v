From Kcert.Analyses.numerics Require Import SplitTf32ConvVirtual.
(** Native three-component convolution bounds. The virtual tile has the
    existing split-GEMM instruction semantics, so its product ideal, magnitude,
    headroom, finite output and progress bounds use the existing A100 profile.
    They are stated at every TF32 m16n8k8 profile the split chains accept too
    ([sg_profile_admissible], [*_at], #577); the A100 theorems are their A100
    instances, checked by conversion. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction OrderedTileGemm SplitTf32Gemm SplitTf32Conv.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput Tf32MmaChain.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.split_tf32 Require Import SplitTf32Output.
Import ListNotations.
Open Scope Z_scope.

Definition t3_ideal s g w x tile m n :=
  sg_ideal (t3_gemm_shape s g) (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) m n.
Definition t3_norm s g w x tile m n :=
  sg_norm (t3_gemm_shape s g) (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) m n.
Definition t3_native_budget s g w x tile m n :=
  tc_a100_budget (sg_instructions (tg_terms s)*10) (t3_norm s g w x tile m n).
Definition t3_native_related s g w x tile m n word :=
  exists units,floating_finite_units Binary32 word=Some units /\
    Z.abs (mma_tf32_seed_scale*units-t3_ideal s g w x tile m n)<=t3_native_budget s g w x tile m n.
(** The A100 instances below are checked by conversion against the profile theorems; the
    budget recursion is compared by its arguments, never unfolded (#561). *)
Local Strategy opaque [Kcert.Spec.ir.AccumulationBudget.accumulation_error_budget].
(** The native budget and relation at a TF32 m16n8k8 profile; the A100 ones above are their A100 instances. *)
Definition t3_native_budget_at params s g w x tile m n :=
  tc_budget params (sg_instructions (tg_terms s)*mma_tf32_rounding_allowances params) (t3_norm s g w x tile m n).
Definition t3_native_related_at params s g w x tile m n word :=
  exists units,floating_finite_units Binary32 word=Some units /\
    Z.abs (mma_tf32_seed_scale*units-t3_ideal s g w x tile m n)<=t3_native_budget_at params s g w x tile m n.
Lemma t3_native_related_profile : forall s g w x tile m n word,
  t3_native_related s g w x tile m n word=t3_native_related_at a100_mma_tf32_envelope_parameters s g w x tile m n word.
Proof. reflexivity. Qed.

Theorem t3_native_output_error_at : forall params,sg_profile_admissible params -> forall s g w x tile m n native word,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<64)%nat -> (n<tg_slots g)%nat -> (tg_terms s<=sg_kact_limit)%nat ->
  mma_tf32_numerical_conformance params native -> t3_native_chain native s g w x tile m n word ->
  t3_native_related_at params s g w x tile m n word.
Proof.
  intros params Admissible s g w x tile m n native word Geometry WV XV WS XS WN XN M N Limit Conforming Chain.
  pose proof (t3_virtual_tile_valid s g Geometry) as Tile.
  pose proof (t3_virtual_weights_valid s w WV) as AValid.
  pose proof (t3_virtual_inputs_valid s g x tile XV) as BValid.
  pose proof (t3_virtual_guard s g w x tile WV XV WS XS) as Guard.
  destruct (sg_guarded_output_error_at (t3_gemm_shape s g) (t3_gemm_tile g)
    (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) 0 m n
    (t3_virtual_shape_valid s g) Tile AValid BValid
    (sg_split_ok_of_normal _ (t3_virtual_weights_valid s w WV) (t3_virtual_weights_split s w WN))
    (sg_split_ok_of_normal _ (t3_virtual_inputs_valid s g x tile XV) (t3_virtual_inputs_split s g x tile XN)) Guard M N Limit params Admissible native word Conforming Chain)
    as [units [Units Bound]].
  destruct (t3_virtual_bases s g) as [Row Col].
  rewrite Row,Col,!Nat.add_0_l in Bound.
  exists units;split;[exact Units|exact Bound].
Qed.
Theorem t3_native_output_error : forall s g w x tile m n native word,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<64)%nat -> (n<tg_slots g)%nat -> (tg_terms s<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native -> t3_native_chain native s g w x tile m n word ->
  t3_native_related s g w x tile m n word.
Proof. exact (t3_native_output_error_at _ a100_sg_profile_admissible). Qed.

Theorem t3_native_output_exists_at : forall params,sg_profile_admissible params -> forall s g w x tile m n native,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<64)%nat -> (n<tg_slots g)%nat -> (tg_terms s<=sg_kact_limit)%nat ->
  mma_tf32_numerical_conformance params native -> mma_tf32_native_responds_at params native ->
  exists word,t3_native_chain native s g w x tile m n word.
Proof.
  intros params Admissible s g w x tile m n native Geometry WV XV WS XS WN XN M N Limit Conforming Responds.
  exact (sg_guarded_output_exists_at (t3_gemm_shape s g) (t3_gemm_tile g)
    (t3_virtual_weights s w) (t3_virtual_inputs s g x tile) (tg_terms s) 0 m n
    (t3_virtual_shape_valid s g) (t3_virtual_tile_valid s g Geometry)
    (t3_virtual_weights_valid s w WV) (t3_virtual_inputs_valid s g x tile XV)
    (sg_split_ok_of_normal _ (t3_virtual_weights_valid s w WV) (t3_virtual_weights_split s w WN))
    (sg_split_ok_of_normal _ (t3_virtual_inputs_valid s g x tile XV) (t3_virtual_inputs_split s g x tile XN))
    (t3_virtual_guard s g w x tile WV XV WS XS) M N Limit params Admissible native Conforming Responds).
Qed.
Theorem t3_native_output_exists : forall s g w x tile m n native,
  t3_geometryb g=true -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<64)%nat -> (n<tg_slots g)%nat -> (tg_terms s<=sg_kact_limit)%nat ->
  a100_mma_tf32_numerical_conformance native -> mma_tf32_native_responds native ->
  exists word,t3_native_chain native s g w x tile m n word.
Proof. exact (t3_native_output_exists_at _ a100_sg_profile_admissible). Qed.

(** The source budget includes the exact correction-product difference.
    The ordinary one-component budget is not reused for a corrected output. *)
From Kcert.Analyses.tf32conv Require Import Tf32ConvOutput.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics.
Definition t3_source_output_budget s g w x tile m n :=
  let batch:=tg_tile_batch s g tile in let position:=tg_slot_position s g tile n in
  budget_ceil ((tf32_source_budget (tg_terms s) (tg_norm s w x batch m position)+
    Z.abs (tg_ideal s w x batch m position-t3_ideal s g w x tile m n))+
    t3_native_budget s g w x tile m n) mma_tf32_seed_scale.
(** The source budget at a TF32 m16n8k8 profile; [t3_source_output_budget] is its A100 instance. *)
Definition t3_source_output_budget_at params s g w x tile m n :=
  let batch:=tg_tile_batch s g tile in let position:=tg_slot_position s g tile n in
  budget_ceil ((tf32_source_budget (tg_terms s) (tg_norm s w x batch m position)+
    Z.abs (tg_ideal s w x batch m position-t3_ideal s g w x tile m n))+
    t3_native_budget_at params s g w x tile m n) mma_tf32_seed_scale.
Lemma t3_source_output_budget_profile : forall s g w x tile m n,
  t3_source_output_budget s g w x tile m n=t3_source_output_budget_at a100_mma_tf32_envelope_parameters s g w x tile m n.
Proof. reflexivity. Qed.

Theorem t3_native_related_source_at : forall params s g w x tile m n word,
  tg_shape_validb s=true -> tg_geometry_validb s g=true ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<tg_out_channels s)%nat -> (n<tg_slots g)%nat -> tg_slot_activeb s g tile n=true ->
  t3_native_related_at params s g w x tile m n word ->
  tc_output_related (t3_source_output_budget_at params s g w x tile m n)
    (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) word.
Proof.
  intros params s g w x tile m n word Shape Geometry WV XV WS XS WN XN M N Active [un [Un Native]].
  assert (Wn:tc_words_normal w) by (intros i;exact (split_normal_premise_normal _ (WN i))).
  assert (Xn:tc_words_normal x) by (intros i;exact (split_normal_premise_normal _ (XN i))).
  destruct (tg_guarded_source_error s g w x Shape Geometry WV XV tile m n
    (tg_guard_discharged s g w x tile WS XS Wn Xn) M N Active
    (fun k _=>proj2 (Bool.andb_true_iff _ _) (conj (WS _) (Wn _)))) as [us [Us Source]].
  right;exists us,un;split;[exact Us|split;[exact Un|]].
  unfold t3_source_output_budget_at.
  apply (finite_outputs_budget mma_tf32_seed_scale _ _ (t3_ideal s g w x tile m n) us un);
    [vm_compute;reflexivity| |exact Native].
  replace (mma_tf32_seed_scale*us-t3_ideal s g w x tile m n) with
    ((mma_tf32_seed_scale*us-tg_ideal s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n))+
     (tg_ideal s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)-t3_ideal s g w x tile m n)) by ring.
  eapply Z.le_trans;[apply Z.abs_triangle|];lia.
Qed.
Theorem t3_native_related_source : forall s g w x tile m n word,
  tg_shape_validb s=true -> tg_geometry_validb s g=true ->
  tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
  sw_words_split_normal w -> sw_words_split_normal x ->
  (m<tg_out_channels s)%nat -> (n<tg_slots g)%nat -> tg_slot_activeb s g tile n=true ->
  t3_native_related s g w x tile m n word ->
  tc_output_related (t3_source_output_budget s g w x tile m n)
    (tg_source_chain s w x (tg_tile_batch s g tile) m (tg_slot_position s g tile n)) word.
Proof. exact (t3_native_related_source_at a100_mma_tf32_envelope_parameters). Qed.
