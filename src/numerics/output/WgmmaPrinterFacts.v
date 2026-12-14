(** Instantiate the output cover on the printer's geometry choices and the
    pipeline's actual memory logs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32ConvContraction WgmmaTf32Contraction
  WgmmaPresplitContraction WgmmaConvContraction WgmmaConvVolume.
From Kcert.Analyses.wgmma Require Import WgmmaConvPlan WgmmaConvPhaseLayout WgmmaPresplitPlan
  WgmmaConvImages WgmmaStridedBox.
From Kcert.Analyses.tf32conv Require Import WgmmaPhaseStoreRecipe WgmmaConvFoldRecipe Tf32ConvRecipe Tf32ConvEpilogueTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import WgmmaConvFoldPlan WgmmaPhaseStorePrinter WgmmaConvEpiloguePrinter
 WgmmaPresplitEpiloguePrinter.
From Kcert.Analyses.numerics Require Import WgmmaConvPremised WgmmaFoldMachine.
From Kcert.Emit Require Import WgmmaConvPrinter WgmmaPresplitGemmPrinter.
Import ListNotations.
Open Scope nat_scope.

Lemma wc_selected_geometry_valid s : wc_geometry_validb (wc_select_geometry s)=true.
Proof.
  unfold wc_select_geometry. destruct (wc_tapreuseb s).
  - unfold wc_tr_th,wc_tr_tw. destruct (Nat.ltb _ _);reflexivity.
  - destruct (wc_im2colb s), (wc_pixel_alignedb s);try reflexivity. destruct (wc_storesb s);
    cbn [fold_left];repeat match goal with |- context [if ?b then _ else _] => destruct b end;reflexivity.
Qed.

(** The selector implies every alignment hypothesis of the rectangular
    producer's word theorem. The weight map is direct KRSC. *)
Theorem wc_selected_rect_input s x b oh ow kh j c :
  wc_shape_gateb s=true ->
  kh<tg_kernel_h s -> j*wc_chunk s+c<tg_kernel_w s -> c<wc_chunk s ->
  wc_rect_input s x b oh ow kh j c =
  wc_virtual_raw s x b oh ow (kh*tg_kernel_w s+(j*wc_chunk s+c)).
Proof.
  intros Gate KH KW C;unfold wc_shape_gateb in Gate;repeat rewrite andb_true_iff in Gate.
  apply wc_rect_input_source;try assumption;try (apply Nat.eqb_eq;tauto);try (apply Nat.ltb_lt;tauto).
  - clear;unfold wc_chunk;destruct (Nat.eqb (wc_ic s mod 32) 0);apply Nat.lt_0_succ.
  - unfold wc_chunk;destruct (Nat.eqb_spec (wc_ic s mod 32) 0);[assumption|apply Nat.eqb_eq;tauto].
Qed.

Lemma wc_printed_channels s : wc_printedb s=true -> 0<tg_out_channels s.
Proof.
  unfold wc_printedb,wc_shape_gateb,wc3_volumeb,wc_oc_printedb.
  intros V;apply orb_true_iff in V as [V|V];repeat rewrite andb_true_iff in V;
  assert (C: (tg_out_channels s =? 32) || (tg_out_channels s =? 64) || (tg_out_channels s =? 128) ||
       ((tg_out_channels s =? 256) && (wc_chunk s =? 32))=true) by tauto;
    rewrite !orb_true_iff,andb_true_iff,!Nat.eqb_eq in C;lia.
Qed.

Lemma wc_printed_plane s : wc_printedb s=true -> wc3_volumeb s=false ->
  tg_out_plane s=tg_out_h s*tg_out_w s.
Proof.
  unfold wc_printedb;intros V Vol;rewrite Vol,orb_false_r in V.
  unfold wc_shape_gateb in V;repeat rewrite andb_true_iff in V.
  assert (D:(tg_depth s =? 1)=true) by tauto.
  assert (K:(tg_kernel_d s =? 1)=true) by tauto.
  assert (P:(tg_pad_d s =? 0)=true) by tauto.
  apply Nat.eqb_eq in D,K,P. unfold tg_out_plane,tg_out_d,tg_axis_out at 1.
  rewrite D,K,P. replace (1+2*0-tg_dilation_d s*(1-1)-1) with 0 by lia.
  destruct (tg_stride_d s) as [|d];[cbn;lia|rewrite Nat.div_0_l by lia;lia].
Qed.

(** The three GEMM selectors all check the launch grid before constructing
    the plan passed to [wp_presplit_finished_covers]. *)
Local Ltac unpack_selector :=
  repeat match goal with
  | H:ex _ |- _ => destruct H
  | H:_ /\ _ |- _ => destruct H
  end.

Lemma wp_selected_grid origin bits flags sites f plan :
  wp_native_plan_of origin bits flags sites f=Some plan -> 0<wpp_grid plan.
Proof. intros P;pose proof (wp_native_plan_requires_recipe _ _ _ _ _ _ P);unpack_selector;lia. Qed.

Lemma wpi_selected_grid origin bits flags sites f plan :
  wpi_native_plan_of origin bits flags sites f=Some plan -> 0<wpip_grid plan.
Proof. intros P;pose proof (wpi_native_plan_requires_recipe _ _ _ _ _ _ P);unpack_selector;lia. Qed.

Lemma wpe_selected_grid origin bits flags sites f plan :
  wpe_native_plan_of origin bits flags sites f=Some plan -> 0<wpp_grid (wpep_gemm plan).
Proof. intros P;pose proof (wpe_native_plan_requires_recipe _ _ _ _ _ _ P);unpack_selector;lia. Qed.

Lemma wc_machine_grid_positive s launch : (0<launch)%Z -> 0<wc_machine_grid s (Z.to_nat launch).
Proof. intros G;unfold wc_machine_grid;destruct (wc_im2colb s);lia. Qed.

Lemma wce_selected_geometry origin bits flags sites f plan :
  wce_native_plan_of origin bits flags sites f=Some plan -> let c:=wcep_conv plan in
  wc_shape_gateb (wcp_shape c)=true /\ wcp_geometry c=wc_select_geometry (wcp_shape c) /\ 0<wcp_grid c.
Proof.
  intros P;pose proof (wce_native_plan_requires_recipe _ _ _ _ _ _ P);unpack_selector.
  cbv zeta. match goal with S: wcp_shape _=_ |- _ => rewrite S end.
  repeat split;try assumption. match goal with G:wcp_grid _=_ |- _ => rewrite G end.
  apply wc_machine_grid_positive;assumption.
Qed.

(** Recover the grid and shape gates of both specialized stores directly
    from the successful selectors, including the crop map of the recipe. *)
Lemma wci_selected_geometry original bits flags sites f plan r :
  wci_native_plan_of (Some original) bits flags sites f=Some (plan,r) ->
  let c:=wcep_conv (wcip_ep plan) in let s:=wcp_shape c in
  wc_shape_gateb s=true /\ wcp_geometry c=wc_select_geometry s /\
  0<wcp_grid c /\ wci_map_validb s (wcir_map r)=true.
Proof.
  intro P. pose proof (wci_plan_sound _ _ _ _ _ _ _ P) as [R _].
  pose proof (wci_check_recipe_sound _ _ R) as [_ [_ [_ [_ [Map _]]]]].
  unfold wci_native_plan_of in P.
  destruct (wci_request f);[|discriminate]. destruct (wf_launch_dimensions f) as [[block grid]|];[|discriminate].
  rewrite R in P. destruct (_ && negb _) eqn:Gate;[|discriminate].
  repeat match type of P with (match ?e with _ => _ end)=_ =>
    destruct e;try discriminate end.
  injection P as <-. cbv zeta. repeat rewrite andb_true_iff in Gate.
  split;[change (wc_shape_gateb (tgr_shape (tger_conv (wcir_ep r)))=true);tauto|]. split;[reflexivity|]. split;[|exact Map].
  apply wc_machine_grid_positive,Z.ltb_lt;tauto.
Qed.

Lemma wcm_selected_geometry original bits flags sites f plan r :
  wcm_native_plan_of (Some original) bits flags sites f=Some (plan,r) ->
  let c:=wcmp_conv plan in wc_linear (wcp_geometry c)=true /\
  (tg_out_channels (wcp_shape c)=64 \/ tg_out_channels (wcp_shape c)=128) /\ 0<wcp_grid c.
Proof.
  unfold wcm_native_plan_of. destruct (wcm_request f);[|discriminate].
  destruct (wf_launch_dimensions f) as [[block grid]|];[|discriminate].
  destruct (wcm_check_recipe f) as [found|];[|discriminate].
  destruct (_ && (_ || _)) eqn:Gate;[|discriminate].
  intro P. repeat match type of P with (match ?e with _ => _ end)=_ =>
    destruct e;try discriminate end.
  injection P as <- <-. cbv zeta. repeat rewrite andb_true_iff in Gate.
  split;[reflexivity|]. split.
  - change (tg_out_channels (wcm_shape found)=64 \/ tg_out_channels (wcm_shape found)=128).
    assert (Channels:wcm_channelsb (tg_out_channels (wcm_shape found)) (wcm_groups (wcm_syntax found))=true)
      by tauto.
    apply wcm_channelsb_sound in Channels as [Full|[Half _]];auto.
  - apply wc_machine_grid_positive,Z.ltb_lt;tauto.
Qed.

Lemma wc_checked_channels s : wc_printedb s=true ->
  (tg_out_channels s=32 \/ tg_out_channels s=64 \/ tg_out_channels s=128) \/
  (tg_out_channels s=256 /\ wc_chunk s=32).
Proof.
  unfold wc_printedb,wc_shape_gateb,wc3_volumeb,wc_oc_printedb.
  intros V;apply orb_true_iff in V as [V|V];repeat rewrite andb_true_iff in V;
  assert (C: (tg_out_channels s =? 32) || (tg_out_channels s =? 64) || (tg_out_channels s =? 128) ||
       ((tg_out_channels s =? 256) && (wc_chunk s =? 32))=true) by tauto;
    rewrite !orb_true_iff,andb_true_iff,!Nat.eqb_eq in C;tauto.
Qed.

(** The 256-channel tiled kernel uses four 48 KiB stages. Its 32-word
    consumer chunks keep the complete descriptor ring within 18 address bits. *)
Lemma wc_checked_zero_base s : wc_printedb s=true -> wc_base_validb s 0=true.
Proof.
  intros P;destruct (wc_checked_channels s P) as [Small|[OC Ch]].
  - apply wc_printed_zero_base;exact Small.
  - assert (I:wc_im2colb s=false).
    { unfold wc_im2colb;rewrite OC.
      change ((256 =? 128) || (256 =? 64) || (256 =? 32)) with false; rewrite Bool.andb_false_r; reflexivity. }
    unfold wc_base_validb,wc_ring_bytes,wc_stages,wc_blocks,wc_stage_bytes,
      wc_sub_bytes,wc_chunks_per_stage,wc_row_bytes,wc_a_rows.
    change (wc_tapreuseb s) with false;change (wc_storesb s) with false.
    rewrite OC,I,Ch;reflexivity.
Qed.

Lemma wc_selected_geometry origin bits flags sites f plan :
  wc_native_plan_of origin bits flags sites f=Some plan -> let s:=wcp_shape plan in
  wc_printedb s=true /\ wcp_geometry plan=wc_select_geometry s /\ 0<wcp_grid plan.
Proof.
  intros P;pose proof (wc_native_plan_requires_recipe _ _ _ _ _ _ P);unpack_selector.
  cbv zeta;match goal with S: wcp_shape _=_ |- _ => rewrite S end.
  repeat split;try assumption. match goal with G:wcp_grid _=_ |- _ => rewrite G end.
  apply wc_print_grid_positive;lia.
Qed.

Lemma wci_selected_shape original bits flags sites f plan r :
  wci_native_plan_of (Some original) bits flags sites f=Some (plan,r) ->
  wcp_shape (wcep_conv (wcip_ep plan))=tgr_shape (tger_conv (wcir_ep r)).
Proof.
  intros P. destruct (wci_plan_sound _ _ _ _ _ _ _ P) as [_ [_ [_ Selected]]].
  destruct Selected as [grid [block [pp [ie [we [oe [upper [views [-> _]]]]]]]]].
  reflexivity.
Qed.

Lemma wc_gate_geometry s : wc_shape_gateb s=true ->
  tg_out_plane s=tg_out_h s*tg_out_w s /\ 0<tg_out_channels s /\ wc_base_validb s 0=true.
Proof.
  intros Gate. assert (Printed:wc_printedb s=true) by (unfold wc_printedb;rewrite Gate;reflexivity).
  assert (D:tg_depth s=1) by (unfold wc_shape_gateb in Gate;apply Nat.eqb_eq;repeat rewrite andb_true_iff in Gate;tauto).
  split;[apply wc_printed_plane;[exact Printed|apply wc3_volume_planar;exact D]|].
  split;[apply wc_printed_channels;exact Printed|apply wc_checked_zero_base;exact Printed].
Qed.
