(** The ordered and TF32 native refinements publish an epilogue applied to the
    latest accumulator at each active index. Relate the two published logs at
    that index while retaining the exact chain or the existing TF32 budget. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import OrderedTileGemm SplitTf32Gemm.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueWord GemmLoggedTail.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32MmaGemmNumerics.
From Kcert.Numerics.output Require Import Tf32MmaGemmEpilogueNativeRefinement.
Import ListNotations.

Lemma tile_step_valid : forall s a b acc,floating_raw_valid Binary32 (gt_step s a b acc).
Proof.
 intros. assert (Z:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
 assert (F:forall a b c,floating_raw_valid Binary32 (gt_fma_word a b c)).
 { intros;unfold gt_fma_word;destruct (floating_compute_fma _ _ _ _ _) eqn:E;
   [eapply floating_compute_fma_valid;exact E|exact Z]. }
 assert (B:forall op a b,floating_raw_valid Binary32 (gt_binary_word op a b)).
 { intros;unfold gt_binary_word;destruct (floating_compute_binary _ _ _ _ _) eqn:E;
   [eapply floating_compute_binary_valid;exact E|exact Z]. }
 unfold gt_step;destruct (gt_arith s);first [apply F|apply B].
Qed.
Lemma tile_chain_valid : forall s A B k r c,floating_raw_valid Binary32 (gt_chain s A B k r c).
Proof.
 intros;unfold gt_chain;generalize (seq 0 k);intros ks.
 assert (Step:forall ks acc,floating_raw_valid Binary32 acc ->
  floating_raw_valid Binary32 (fold_left (fun v i=>gt_step s (A (gt_a_index s r i)) (B (gt_b_index s r i c)) v) ks acc)).
 { induction ks0;intros;cbn;[assumption|apply IHks0,tile_step_valid]. }
 apply Step;unfold floating_raw_valid;cbn;lia.
Qed.

Theorem tile_ordered_log_relu : forall s A B k idx log anchor fused,
 gt_log_word log idx=Some (gt_output s A B k (idx/gt_columns s) (idx mod gt_columns s)) ->
 (forall v,floating_raw_valid Binary32 v -> fused idx v=ge_relu_word (anchor idx v)) ->
 gt_log_word (ge_publish_log fused log) idx=
 gt_log_word (ge_publish_log (fun _=>ge_relu_word) (ge_publish_log anchor log)) idx.
Proof.
 intros s A B k idx log anchor fused Logged Refines.
 rewrite !ge_publish_lookup,Logged;cbn [option_map];f_equal;apply Refines.
 unfold gt_output;destruct (gt_keepb _ _ _);[apply tile_chain_valid|unfold floating_raw_valid;cbn;lia].
Qed.

Theorem tile_tf32_log_relu : forall params s A B rows k anchor fused state,
 te_outputs_published_at params s A B rows k anchor state ->
 (forall idx v,(idx<rows*gt_columns s)%nat -> floating_raw_valid Binary32 v -> fused idx v=ge_relu_word (anchor idx v)) ->
 te_outputs_published_at params s A B rows k fused state /\
 forall idx,(idx<rows*gt_columns s)%nat ->
 sg_log_word (ge_publish_log fused (sg_log state)) idx=
 sg_log_word (ge_publish_log (fun _=>ge_relu_word) (ge_publish_log anchor (sg_log state))) idx.
Proof.
 intros params s A B rows k anchor fused state Published Refines.
 assert (One:forall idx,(idx<rows*gt_columns s)%nat -> exists v,
   sg_log_word (sg_log state) idx=Some v /\
   tc_output_related (tm_output_budget_at params s A B k (idx/gt_columns s) (idx mod gt_columns s))
     (gt_chain s A B k (idx/gt_columns s) (idx mod gt_columns s)) v /\
   fused idx v=ge_relu_word (anchor idx v)).
 { intros idx Active;destruct (Published idx Active) as [v [Log [Related _]]].
   exists v;split;[exact Log|split;[exact Related|apply Refines;[exact Active|]]].
   destruct Related as [->|[left [right [_ [Finite _]]]]];[apply tile_chain_valid|].
   rewrite (floating_finite_units_ieee Binary32 eq_refl) in Finite;destruct (floating_raw_validb Binary32 v) eqn:Valid;try discriminate.
   apply floating_raw_validb_spec,Valid. }
 split;intros idx Active;destruct (One idx Active) as [v [Log [Related Value]]].
 - exists v;split;[exact Log|split;[exact Related|]];rewrite te_sg_log_word,ge_publish_lookup,<-te_sg_log_word,Log;reflexivity.
 - rewrite !te_sg_log_word,!ge_publish_lookup,<-te_sg_log_word,Log;cbn [option_map];congruence.
Qed.

From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns.
Theorem tile_ordered_completed_relu : forall s t A B rows k actions state r c anchor fused,
 gt_geometry s t -> (rows<=gt_rows_cap s)%nat -> gt_run s t A B rows k actions gt_initial state ->
 gt_finished s t state -> (r<rows)%nat -> (c<gt_columns s)%nat ->
 let idx:=(r*gt_columns s+c)%nat in
 (forall v,floating_raw_valid Binary32 v -> fused idx v=ge_relu_word (anchor idx v)) ->
 gt_log_word (ge_publish_log fused (gt_log state)) idx=Some (ge_relu_word (anchor idx (gt_output s A B k r c))).
Proof.
 intros s t A B rows k actions state r c anchor fused Geometry Rows Run Finished R C idx Projection.
 destruct (gt_finished_outputs_exact s t A B rows k Geometry Rows actions state Run Finished) as [_ [_ Outputs]].
 unfold idx;rewrite ge_publish_lookup,(Outputs _ _ R C);cbn [option_map];f_equal;apply Projection.
 unfold gt_output;destruct (gt_keepb _ _ _);[apply tile_chain_valid|unfold floating_raw_valid;cbn;lia].
Qed.
