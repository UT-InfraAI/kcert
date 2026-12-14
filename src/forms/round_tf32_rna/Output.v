(** * Per-output relation of the ordered GEMM source before and after [round_tf32_rna] (#1618).

    The two sources differ only in their arithmetic: [GtFma] (one FP32 FMA of the loaded words) before, [GtTf32]
    (one FP32 FMA of their [tf32-rna/v1] roundings) after; form, dimensions and mask are the same. Under the
    input-range premise of the TF32 GEMM ([tm_words_in_range]: finite words below [2^54]) and at most
    [rna_premised_steps = 2^16] K positions, every output word of the rounded source is within
    [rna_gemm_budget] FP32 units ([2^-149]) of the FP32 source's word ([floating_budget_equiv]). An output the mask
    discards is [+0] in both. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingResult FloatingNumericalBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FloatingUnits.
From Kcert.Analyses.numerics Require Import Tf32SourceChain SplitTf32Words Tf32RnaChainRounding.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmPremiseRange.
Open Scope Z_scope.

(** The machine shape with a chosen arithmetic. *)
Definition rna_shape_with (s:gt_shape) arith : gt_shape :=
  {|gt_rows_cap:=gt_rows_cap s;gt_columns:=gt_columns s;gt_pitch:=gt_pitch s;gt_arith:=arith;
    gt_operands:=gt_operands s;gt_mask:=gt_mask s|}.
Definition rna_a_words s (A:nat->Z) r t := A (gt_a_index s r t).
Definition rna_b_words s (B:nat->Z) r c t := B (gt_b_index s r t c).
(** The per-output budget in FP32 units: the chain budget where the mask keeps the output, else [0]. *)
Definition rna_gemm_budget s (A B:nat->Z) kact (r c:nat) : Z :=
  if gt_keepb (gt_mask s) r c then rna_chain_budget (rna_a_words s A r) (rna_b_words s B r c) kact else 0.

Lemma rna_premise_word : forall raw,value_premise_wordb tm_premise_power raw=true ->
  floating_raw_valid Binary32 raw /\ tc_smallb raw=true /\ Z.abs (sw_units raw)<=rna_unit_limit.
Proof.
  intros raw Word.
  destruct (tmf_word_fields raw Word) as [Valid _];pose proof (tmf_word_small raw Word) as Small.
  split;[exact Valid|split;[exact Small|]].
  destruct (sw_rna_units raw Valid Small) as [p [j [Units _]]].
  unfold value_premise_wordb,tm_premise_power in Word;rewrite Units in Word;apply Z.ltb_lt in Word.
  unfold rna_unit_limit;lia.
Qed.

Lemma rna_gemm_budget_nonneg : forall s A B kact r c,0<=rna_gemm_budget s A B kact r c.
Proof. intros;unfold rna_gemm_budget;destruct (gt_keepb _ _ _);[apply rna_chain_budget_nonneg|lia]. Qed.

Theorem rna_gemm_output : forall s A B kact r c,
  tm_words_in_range A -> tm_words_in_range B -> (kact<=rna_premised_steps)%nat ->
  floating_budget_equiv Binary32 (rna_gemm_budget s A B kact r c)
    (gt_output (rna_shape_with s GtFma) A B kact r c) (gt_output (rna_shape_with s GtTf32) A B kact r c).
Proof.
  intros s A B kact r c Ar Br Steps.
  unfold gt_output,rna_gemm_budget;cbn [gt_mask rna_shape_with].
  destruct (gt_keepb (gt_mask s) r c).
  - rewrite (gt_chain_fma_word (rna_shape_with s GtFma)) by reflexivity.
    rewrite (gt_chain_tf32_word (rna_shape_with s GtTf32)) by reflexivity.
    change (fun t=>A (gt_a_index (rna_shape_with s GtFma) r t)) with (rna_a_words s A r).
    change (fun t=>B (gt_b_index (rna_shape_with s GtFma) r t c)) with (rna_b_words s B r c).
    change (fun t=>A (gt_a_index (rna_shape_with s GtTf32) r t)) with (rna_a_words s A r).
    change (fun t=>B (gt_b_index (rna_shape_with s GtTf32) r t c)) with (rna_b_words s B r c).
    assert (Words:forall t,(t<kact)%nat ->
      floating_raw_valid Binary32 (rna_a_words s A r t) /\ tc_smallb (rna_a_words s A r t)=true /\
      floating_raw_valid Binary32 (rna_b_words s B r c t) /\ tc_smallb (rna_b_words s B r c t)=true).
    { intros t _;destruct (rna_premise_word _ (Ar (gt_a_index s r t))) as [Va [Sa _]].
      destruct (rna_premise_word _ (Br (gt_b_index s r t c))) as [Vb [Sb _]].
      exact (conj Va (conj Sa (conj Vb Sb))). }
    assert (Room:rna_chain_roomb (rna_a_words s A r) (rna_b_words s B r c) kact=true).
    { apply rna_chain_room_premised;[exact Steps|].
      intros t _;split;[exact (proj2 (proj2 (rna_premise_word _ (Ar _))))|exact (proj2 (proj2 (rna_premise_word _ (Br _))))]. }
    destruct (rna_chain_rounding _ _ kact Words Room) as [x [y [X [Y Bound]]]].
    pose proof (rna_chain_budget_nonneg (rna_a_words s A r) (rna_b_words s B r c) kact) as B0.
    split;[exact B0|].
    split;[eapply finite_units_valid;exact X|].
    split;[eapply finite_units_valid;exact Y|].
    right;exists x,y;exact (conj X (conj Y Bound)).
  - apply floating_budget_exact;[lia|apply floating_result_equiv_refl;unfold floating_raw_valid;vm_compute;split;congruence].
Qed.
