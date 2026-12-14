(** * The ordered tiled GEMM candidate creates no views.
    Every instruction of [ots_structured_body plan] is admitted by the
    barrier-tolerant fixed-view invariant ([phase_fixed_views_region]), and
    flat FP32 views have injective layouts. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep RankedLayout PhaseAdmission FixedViews OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhaseViews ViewAccess.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsStructured.
Import ListNotations.
Open Scope Z_scope.

Lemma ots_block_views : forall instructions ending,
  phase_fixed_views_region (ots_s_block instructions ending) =
  forallb phase_fixed_views_instruction instructions && phase_fixed_views_region ending.
Proof.
  unfold ots_s_block; induction instructions as [|instruction instructions IH]; intros ending;
    [reflexivity | cbn [fold_right phase_fixed_views_region forallb]; rewrite IH, Bool.andb_assoc; reflexivity].
Qed.

Lemma ots_forallb_flat_map : forall (A B : Type) (p : B -> bool) (f : A -> list B) items,
  forallb p (flat_map f items) = forallb (fun item => forallb p (f item)) items.
Proof.
  intros A B p f items; induction items as [|item items IH]; [reflexivity | cbn; rewrite forallb_app, IH; reflexivity].
Qed.

Lemma ots_forallb_always : forall (A : Type) (p : A -> bool) items,
  (forall item, p item = true) -> forallb p items = true.
Proof.
  intros A p items All; apply forallb_forall; intros item _; apply All.
Qed.

Lemma ots_arith_step_views : forall arith id_mul id_acc a b acc_in,
  forallb phase_fixed_views_instruction (ots_s_arith_step arith id_mul id_acc a b acc_in) = true.
Proof. intros arith id_mul id_acc a b acc_in; destruct arith; reflexivity. Qed.

Lemma ots_setup_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_setup plan) = true.
Proof.
  intros plan; unfold ots_s_setup, ots_s_count_setup, ots_s_row_setup, ots_s_bidx_setup, ots_s_bt_consts,
    ots_s_b_split_rem, ots_s_b_split_div, ots_s_b_column_setup, ots_b_inner_id, ots_id_bp;
    destruct (ots_btr plan), (ots_conv plan), (gt_batch_rows (gt_operands (ots_shape plan))); reflexivity.
Qed.

Lemma ots_pro0_views : forall plan q,
  forallb phase_fixed_views_instruction (ots_s_pro0_item plan q) = true.
Proof.
  intros plan q; unfold ots_s_pro0_item, ots_s_b_address, ots_s_b_linear, ots_s_b_gather; destruct (Nat.ltb q (gt_a_count (ots_tile plan))), (ots_conv plan); reflexivity.
Qed.

Lemma ots_pro1_views : forall plan q,
  forallb phase_fixed_views_instruction (ots_s_pro1_item plan q) = true.
Proof.
  intros plan q; unfold ots_s_pro1_item, ots_s_b_address, ots_s_b_linear, ots_s_b_gather; destruct (Nat.ltb q (gt_a_count (ots_tile plan))), (ots_conv plan); reflexivity.
Qed.

Lemma ots_prologue_stage_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_prologue_stage plan) = true.
Proof.
  intros plan; unfold ots_s_prologue_stage; rewrite forallb_app, !ots_forallb_flat_map.
  rewrite (ots_forallb_always _ _ _ (ots_pro0_views plan)), (ots_forallb_always _ _ _ (ots_pro1_views plan)); reflexivity.
Qed.

Lemma ots_main_k_step_views : forall plan k,
  forallb phase_fixed_views_instruction (ots_s_main_k_step plan k) = true.
Proof.
  intros plan k; unfold ots_s_main_k_step; rewrite !forallb_app, !ots_forallb_flat_map.
  repeat rewrite Bool.andb_true_iff; repeat split.
  - apply ots_forallb_always; intros g; rewrite ots_forallb_flat_map; apply ots_forallb_always; intros l; reflexivity.
  - apply ots_forallb_always; intros g; rewrite ots_forallb_flat_map; apply ots_forallb_always; intros l; reflexivity.
  - apply ots_forallb_always; intros q; apply ots_arith_step_views.
Qed.

Lemma ots_k_steps_views : forall plan items,
  forallb phase_fixed_views_instruction (flat_map (ots_s_main_k_step plan) items) = true.
Proof. intros plan items; rewrite ots_forallb_flat_map; apply ots_forallb_always, ots_main_k_step_views. Qed.

Lemma ots_loop_order_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_loop_first plan) = true /\ forallb phase_fixed_views_instruction (ots_s_loop_last plan) = true.
Proof.
  intros plan; unfold ots_s_loop_first, ots_s_loop_last, ots_s_main_compute; destruct (ots_late plan); rewrite ?forallb_app, ?ots_k_steps_views; split; reflexivity.
Qed.

Lemma ots_main_store_held_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_main_store_held plan) = true.
Proof.
  intros plan; unfold ots_s_main_store_held; rewrite ots_forallb_flat_map.
  apply ots_forallb_always; intros q; unfold ots_s_main_store_item.
  destruct (Nat.ltb q (gt_a_count (ots_tile plan))); reflexivity.
Qed.

Lemma ots_main_fetch_item_views : forall plan q,
  forallb phase_fixed_views_instruction (ots_s_main_fetch_item plan q) = true.
Proof.
  intros plan q; unfold ots_s_main_fetch_item, ots_s_b_address, ots_s_b_linear, ots_s_b_gather; destruct (Nat.ltb q (gt_a_count (ots_tile plan))), (ots_conv plan); reflexivity.
Qed.

Lemma ots_main_fetch_next_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_main_fetch_next plan) = true.
Proof.
  intros plan; unfold ots_s_main_fetch_next; rewrite forallb_app, ots_forallb_flat_map.
  rewrite (ots_forallb_always _ _ _ (ots_main_fetch_item_views plan)); reflexivity.
Qed.

Lemma ots_main_loop_views : forall plan,
  phase_fixed_views_instruction (ots_s_main_loop plan) = true.
Proof.
  intros plan; unfold ots_s_main_loop; cbn [phase_fixed_views_instruction].
  destruct (ots_loop_order_views plan) as [First Last].
  rewrite ots_block_views, !forallb_app, First, Last, ots_main_store_held_views, ots_main_fetch_next_views.
  reflexivity.
Qed.

Lemma ots_main_fetch_plain_item_views : forall plan q,
  forallb phase_fixed_views_instruction (ots_s_main_fetch_plain_item plan q) = true.
Proof.
  intros plan q; unfold ots_s_main_fetch_plain_item, ots_s_b_address, ots_s_b_linear, ots_s_b_gather, ots_s_b_term; destruct (Nat.ltb q (gt_a_count (ots_tile plan))), (ots_conv plan); reflexivity.
Qed.

Lemma ots_main_fetch_next_plain_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_main_fetch_next_plain plan) = true.
Proof.
  intros plan; unfold ots_s_main_fetch_next_plain; rewrite forallb_app, ots_forallb_flat_map.
  rewrite (ots_forallb_always _ _ _ (ots_main_fetch_plain_item_views plan)); reflexivity.
Qed.

Lemma ots_steady_loop_views : forall plan,
  phase_fixed_views_instruction (ots_s_steady_loop plan) = true.
Proof.
  intros plan; unfold ots_s_steady_loop; cbn [phase_fixed_views_instruction].
  destruct (ots_loop_order_views plan) as [First Last].
  rewrite ots_block_views, !forallb_app, First, Last, ots_main_store_held_views, ots_main_fetch_next_plain_views.
  reflexivity.
Qed.

Lemma ots_tail_loop_views : forall plan,
  phase_fixed_views_instruction (ots_s_tail_loop plan) = true.
Proof.
  intros plan; unfold ots_s_tail_loop; cbn [phase_fixed_views_instruction].
  rewrite ots_block_views; unfold ots_s_tail_body; rewrite !forallb_app, !ots_forallb_flat_map.
  repeat rewrite Bool.andb_true_iff; repeat split; try reflexivity.
  - apply ots_forallb_always; intros g; rewrite ots_forallb_flat_map; apply ots_forallb_always; intros l; reflexivity.
  - apply ots_forallb_always; intros g; rewrite ots_forallb_flat_map; apply ots_forallb_always; intros l; reflexivity.
  - apply ots_forallb_always; intros q; apply ots_arith_step_views.
Qed.

Lemma ots_ep_code_views : forall plan i j k ops,
  forallb phase_fixed_views_instruction (ots_s_ep_code plan i j k ops) = true.
Proof.
  intros plan i j k ops; revert k; induction ops as [|op rest IH]; intros k; [reflexivity|].
  cbn [ots_s_ep_code forallb]; rewrite IH; destruct op; reflexivity.
Qed.

Lemma ots_epilogue_publish_views : forall plan i j idx,
  forallb phase_fixed_views_instruction (ots_s_epilogue_publish plan i j idx) = true.
Proof.
  intros plan i j idx; unfold ots_s_epilogue_publish; rewrite forallb_app.
  destruct (ots_ep_on plan) as [[ep cs]|]; [rewrite ots_ep_code_views|]; reflexivity.
Qed.

Lemma ots_epilogue_col_views : forall plan i rb j,
  forallb phase_fixed_views_instruction (ots_s_epilogue_col plan i rb j) = true.
Proof.
  intros plan i rb j; unfold ots_s_epilogue_col; cbn [forallb phase_fixed_views_instruction].
  rewrite ots_block_views; cbn [forallb phase_fixed_views_instruction phase_fixed_views_region].
  rewrite ots_epilogue_publish_views; reflexivity.
Qed.

Lemma ots_epilogue_row_setup_views : forall plan i,
  forallb phase_fixed_views_instruction (ots_s_epilogue_row_setup plan i) = true.
Proof. intros plan i; unfold ots_s_epilogue_row_setup; destruct (ots_ep_on plan); reflexivity. Qed.

Lemma ots_epilogue_lits_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_epilogue_lits plan) = true.
Proof.
  intros plan; unfold ots_s_epilogue_lits; destruct (ots_ep_on plan) as [[ep cs]|]; [|reflexivity].
  apply forallb_forall; intros x Hx; apply in_map_iff in Hx as [k [<- _]]; reflexivity.
Qed.

Lemma ots_epilogue_row_views : forall plan i,
  forallb phase_fixed_views_instruction (ots_s_epilogue_row plan i) = true.
Proof.
  intros plan i; unfold ots_s_epilogue_row; cbn [forallb phase_fixed_views_instruction].
  rewrite ots_block_views; cbn [forallb phase_fixed_views_instruction phase_fixed_views_region].
  rewrite forallb_app, ots_epilogue_row_setup_views.
  rewrite ots_forallb_flat_map, (ots_forallb_always _ _ _ (ots_epilogue_col_views plan i _)); reflexivity.
Qed.

Lemma ots_epilogue_views : forall plan,
  forallb phase_fixed_views_instruction (ots_s_epilogue plan) = true.
Proof.
  intros plan; unfold ots_s_epilogue; rewrite !forallb_app, ots_epilogue_lits_views, ots_forallb_flat_map.
  rewrite (ots_forallb_always _ _ _ (ots_epilogue_row_views plan)); reflexivity.
Qed.

Theorem ots_body_views : forall plan,
  phase_fixed_views_region (ots_structured_body plan) = true.
Proof.
  intros plan; unfold ots_structured_body; rewrite ots_block_views, !forallb_app.
  rewrite ots_setup_views, ots_prologue_stage_views.
  cbn [forallb phase_fixed_views_region].
  rewrite ots_steady_loop_views, ots_main_loop_views, ots_tail_loop_views, ots_epilogue_views; reflexivity.
Qed.

Lemma ots_flat_injective : forall descriptor extent,
  flat_view descriptor extent -> descriptor_injective descriptor.
Proof.
  intros descriptor extent [_ [Offset [Extents Strides]]]; apply identity_descriptor_injective.
  unfold row_major_layout; rewrite Offset, Extents, Strides; split; reflexivity.
Qed.

Theorem ots_phase_run_views : forall P iw cfg context control memory steps next next_memory,
  phase_run iw cfg context control memory steps next next_memory ->
  phase_control_views P control -> phase_control_views P next.
Proof.
  intros P iw cfg context control memory steps next next_memory Run; induction Run; intros Views; [exact Views|].
  apply IHRun; eapply phase_step_thread_views; eassumption.
Qed.
