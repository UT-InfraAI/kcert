(** Reusing the volumetric WGMMA numerical result after a compact launch
    changes the physical position of an output fragment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaConvContraction
  WgmmaConvVolume WgmmaTf32Contraction.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics WgmmaConvNumerics WgmmaConvRange WgmmaConvVolumeNumerics PhaseTailLayout.
From Kcert.Analyses.wgmma Require Import WgmmaConvImages WgmmaConvPlan.
Import ListNotations.
Local Open Scope nat_scope.

Lemma l49_native_chain_operands : forall native first second a b a' b' m m' oc steps seed result,
  (forall st acc, In st steps -> wg_step_input first 0 a b st acc m oc=
    wg_step_input second 0 a' b' st acc m' oc) ->
  wg_native_chain native first 0 a b m oc steps seed result ->
  wg_native_chain native second 0 a' b' m' oc steps seed result.
Proof.
  intros native first second a b a' b' m m' oc steps seed result Same Chain.
  induction Chain.
  - constructor.
  - econstructor.
    + rewrite <-Same by now left. eassumption.
    + apply IHChain. intros st' acc Member. apply Same; now right.
Qed.

Theorem l49_compact_wgmma_word_budget : forall params native shape rows weights inputs
    physical a b m channel batch position result,
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native ->
  tg_shape_validb shape=true -> tc_words_valid weights -> tc_words_valid inputs ->
  wcf_words_below (wcf_weight_words shape) weights -> wcf_words_below (wcf_input_words shape rows) inputs ->
  batch<tg_active_batches shape rows -> position<tg_out_plane shape -> channel<tg_out_channels shape ->
  (forall st k, st<tg_steps shape -> k<8 ->
    a st (wg_k_address (wg_plan_a physical 0 st) m k)=wcv_raw shape inputs batch position (8*st+k) /\
    b st (wg_k_address (wg_plan_b physical 0 st) channel k)=
      wc_unit_b shape weights (wg_index (wc_unit_shape shape) channel (8*st+k))) ->
  wg_native_chain native physical 0 a b m channel (seq 0 (tg_steps shape)) 0%Z result ->
  tc_output_related (tg_output_budget_at params shape weights inputs batch channel position)
    (tg_source_chain shape weights inputs batch channel position) result.
Proof.
  intros params native shape rows weights inputs physical a b m channel batch position result Admissible Doc Shape WV XV W X
    Active Local Channel Operands Chain.
  set (padded:=batch*tg_out_plane shape+position).
  set (tile:=padded/128). set (remainder:=padded mod 128).
  set (half:=remainder/64). set (row:=remainder mod 64).
  assert (Row:row<64) by (apply Nat.mod_upper_bound;lia).
  assert (Slot:wc_slot_pixel tile (64*half+row)=padded).
  { unfold wc_slot_pixel,tile,half,row. pose proof (Nat.div_mod_eq padded 128).
    pose proof (Nat.div_mod_eq remainder 64). fold remainder in H. lia. }
  destruct (pt_divmod batch (tg_out_plane shape) position Local) as [Batch Position].
  fold padded in Batch,Position.
  assert (Live:wcv_slot_liveb shape rows tile (64*half+row)=true).
  { unfold wcv_slot_liveb,wcv_batch. rewrite Slot,Batch. now apply Nat.ltb_lt. }
  set (plan:=wc_plan shape 1 0%Z).
  destruct (wc_raw_images shape 1 (wcv_unit_a shape rows inputs tile half) weights tile half)
    as [reference_a [reference_b Staged]]. fold plan in Staged.
  assert (Virtual:wg_native_chain native (wc_unit_plan plan (wc_unit_tile tile half)) 0
    reference_a reference_b row channel (seq 0 (tg_steps shape)) 0%Z result).
  { eapply l49_native_chain_operands; [|exact Chain]. intros st seed Member.
    apply in_seq in Member. unfold wg_step_input. f_equal; apply map_ext_in; intros k K;
      apply in_seq in K.
    - rewrite (proj1 (Operands st k ltac:(lia) ltac:(lia))).
      destruct (Staged st ltac:(lia)) as [A _]. rewrite A by lia.
      rewrite wcv_unit_a_at by (try exact Live; unfold wc_depth;lia).
      unfold wcv_batch,wcv_position. now rewrite Slot,Batch,Position.
    - rewrite (proj2 (Operands st k ltac:(lia) ltac:(lia))).
      destruct (Staged st ltac:(lia)) as [_ B]. now rewrite B by lia. }
  pose proof (wcv_output_related_at params Admissible native shape rows plan weights inputs tile half row channel
    reference_a reference_b result Shape WV XV W X Row Channel Live Staged Doc Virtual) as Result.
  cbv zeta in Result. unfold wcv_batch,wcv_position in Result. now rewrite Slot,Batch,Position in Result.
Qed.
