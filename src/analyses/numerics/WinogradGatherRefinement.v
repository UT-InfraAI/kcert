(** The select-guarded direct convolution word [xq_chain] of #453 and the
    fused word [wg_value] of #466 read the same caller buffers. This bridge
    accounts for the actual reversed taps, batch strides and padding mask. *)
From Stdlib Require Import Reals.Reals Arith.PeanoNat Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction OrderedPhaseConv WinogradConv.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Analyses.winograd Require Import DirectShape.
From Kcert.Analyses.numerics Require Import DirectWinograd.
Open Scope nat_scope.

Lemma direct_axis_inside : forall pad extent coordinate, 0<extent ->
  tq_axis_inb pad 1 extent coordinate =
  ((pad <=? coordinate) && (coordinate <? pad+extent))%bool.
Proof.
  intros. unfold tq_axis_inb. rewrite Nat.mod_1_r, Bool.andb_true_r.
  destruct (Nat.leb_spec coordinate (pad+1*(extent-1))),
    (Nat.ltb_spec coordinate (pad+extent)); try lia; reflexivity.
Qed.

Lemma direct_gather_operands : forall s W X batch oc pos k,
  wg_shape_validb s=true -> oc<wg_oc s -> pos<wg_out_plane s ->
  let shape := winograd_gather_shape s in let q := xq_group shape in
  let oh := pos/wg_out_w s in let ow := pos mod wg_out_w s in
  let d := wg_patch s X batch (oh/2) (ow/2) in let g := wg_filter s W oc in
  W (xq_weight_index shape oc k) = direct_filter_word g k /\
  direct_patch_word d (oh mod 2) (ow mod 2) k =
    (if tq_insideb q pos k then X (xq_input_index shape batch oc pos k) else 0%Z).
Proof.
  intros s W X batch oc pos k Valid Oc Pos shape q oh ow d g.
  pose proof Valid as V. unfold wg_shape_validb in V.
  repeat rewrite Bool.andb_true_iff in V.
  repeat match type of V with _ /\ _ => destruct V as [V ?] end.
  repeat match goal with H: Nat.ltb _ _=true |- _ => apply Nat.ltb_lt in H end.
  assert (OW : 0<wg_out_w s) by (unfold wg_out_w; lia).
  assert (OH : 0<wg_out_h s) by (unfold wg_out_h; lia).
  assert (Hr : oh<wg_out_h s).
  { unfold oh. apply Nat.Div0.div_lt_upper_bound. unfold wg_out_plane in Pos; lia. }
  assert (T : k mod 9 < 9) by (apply Nat.mod_upper_bound; lia).
  assert (Tr : k mod 9 / 3 < 3) by (apply Nat.Div0.div_lt_upper_bound; lia).
  assert (Col : k mod 9 mod 3 = k mod 3).
  { change 9 with (3*3). rewrite Nat.Div0.mod_mul_r, Nat.mul_comm, Nat.Div0.mod_add, Nat.Div0.mod_mod. reflexivity. }
  assert (Flat : 3*(k mod 9/3)+k mod 3=k mod 9).
  { rewrite <-Col. pose proof (Nat.div_mod (k mod 9) 3 ltac:(lia)); lia. }
  assert (Group : oc/wg_oc s=0) by (apply Nat.div_small; lia).
  assert (Channel : oc mod wg_oc s=oc) by (apply Nat.mod_small; lia).
  split.
  - unfold xq_weight_index, xq_icg, xq_ocg, xq_taps, tq_weight_index,
      tq_term_channel, tq_taps, direct_filter_word, g, wg_filter, shape, winograd_gather_shape.
    cbn [xq_group tq_out_channels tq_in_channels tq_kernel_d tq_kernel_h tq_kernel_w wg_ic wg_oc].
    change (1*3*3) with 9. rewrite Group, Channel, Flat. f_equal; nia.
  - unfold tq_insideb, xq_input_index, tq_input_index, tq_input_at,
      tq_spread_d, tq_spread_h, tq_spread_w, tq_pos_d, tq_pos_h, tq_pos_w,
      tq_term_kd, tq_term_kh, tq_term_kw, tq_term_channel, tq_taps,
      tq_axis_coord, xq_ocg, tq_plane, q, shape, winograd_gather_shape.
    cbn [xq_group xq_groups tq_depth tq_height tq_width tq_pad_d tq_pad_h tq_pad_w
      tq_step_d tq_step_h tq_step_w tq_dilation_d tq_dilation_h tq_dilation_w
      tq_kernel_d tq_kernel_h tq_kernel_w tq_out_h tq_out_w tq_out_channels tq_in_channels].
    change (1*3*3) with 9. fold oh ow. rewrite Group, Col.
    rewrite (Nat.mod_small oh _ Hr), (Nat.div_small oh _ Hr), (Nat.mod_small _ _ Tr).
    rewrite (Nat.div_small _ _ Tr). cbn [tq_axis_inb].
    repeat rewrite Nat.mul_1_r. repeat rewrite Nat.mul_1_l. repeat rewrite Nat.add_0_r.
    repeat rewrite Nat.div_1_r.
    unfold direct_patch_word, d, wg_patch, wg_input_at.
    replace (2*(oh/2)+(oh mod 2+k mod 9/3)) with (oh+k mod 9/3)
      by (pose proof (Nat.div_mod oh 2 ltac:(lia)); lia).
    replace (2*(ow/2)+(ow mod 2+k mod 3)) with (ow+k mod 3)
      by (pose proof (Nat.div_mod ow 2 ltac:(lia)); lia).
    rewrite !direct_axis_inside by lia.
    rewrite !Bool.andb_assoc. destruct (_ && _ && _ && _)%bool; [|reflexivity].
    f_equal. unfold wg_plane. cbn; nia.
Qed.

Lemma direct_gather_fold : forall (step:nat->Z->Z) n,
  fold_left (fun acc k=>step k acc) (seq 0 n) 0%Z = policy_fold step 0%Z n.
Proof.
  intros step n. induction n as [|n IH]; [reflexivity|].
  rewrite seq_S, fold_left_app. cbn [fold_left policy_fold]. rewrite IH. reflexivity.
Qed.

Theorem checked_gather_winograd_error : forall rank shape s W X idx,
  winograd_check_shape rank shape=inl s ->
  let row := idx/wg_out_plane s in let pos := idx mod wg_out_plane s in
  let oh := pos/wg_out_w s in let ow := pos mod wg_out_w s in
  let p := oh mod 2 in let q := ow mod 2 in
  let d := wg_patch s X (row/wg_oc s) (oh/2) (ow/2) in
  let g := wg_filter s W (row mod wg_oc s) in
  (forall ic, ic<wg_ic s -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
  policy_finite (xq_chain shape W X row pos) /\ policy_finite (wg_value s W X idx) /\
  (Rabs (fp32_word_real (wg_value s W X idx)-fp32_word_real (xq_chain shape W X row pos))
    <=winograd_error_budget d g (wg_ic s) p q + direct_error_budget d g (wg_ic s) p q)%R.
Proof.
  intros rank shape s W X idx Checked row pos oh ow p q d g Words.
  destruct (winograd_check_shape_sound _ _ _ Checked) as [_ [-> [Valid [Channels _]]]].
  pose proof Valid as V. unfold wg_shape_validb in V.
  repeat rewrite Bool.andb_true_iff in V.
  repeat match type of V with _ /\ _ => destruct V as [V ?] end.
  repeat match goal with H: Nat.ltb _ _=true |- _ => apply Nat.ltb_lt in H end.
  assert (Pos : pos<wg_out_plane s).
  { unfold pos. apply Nat.mod_upper_bound. unfold wg_out_plane, wg_out_h, wg_out_w; nia. }
  assert (Oc : row mod wg_oc s < wg_oc s) by (apply Nat.mod_upper_bound; lia).
  set (shape := winograd_gather_shape s).
  set (present := tq_insideb (xq_group shape) pos).
  assert (Operands := direct_gather_operands s W X (row/wg_oc s) (row mod wg_oc s) pos).
  assert (Ops : forall k,
    W (xq_weight_index shape (row mod wg_oc s) k) = direct_filter_word g k /\
    direct_patch_word d p q k =
      (if present k then X (xq_input_index shape (row/wg_oc s) (row mod wg_oc s) pos k) else 0%Z)).
  { intros k; exact (Operands k Valid Oc Pos). }
  assert (Word : xq_chain shape W X row pos = direct_word d g present (wg_ic s) p q).
  { unfold xq_chain. change (xq_oc shape) with (1*wg_oc s). rewrite Nat.mul_1_l.
    change (xq_terms shape) with (wg_ic s*9).
    rewrite (direct_gather_fold (fun k acc=>xq_step shape W X (row/wg_oc s) (row mod wg_oc s) pos acc k)).
    unfold direct_word. generalize (wg_ic s*9) as count. induction count as [|k IH]; [reflexivity|].
    cbn [policy_fold]. rewrite IH. unfold xq_step. fold (present k).
    destruct (Ops k) as [Filter Patch]. rewrite Filter, Patch.
    destruct (present k); reflexivity. }
  change (wg_value s W X idx) with (wg_output d g (wg_ic s) p q). rewrite Word.
  apply direct_winograd_error; [apply Nat.mod_upper_bound; lia|apply Nat.mod_upper_bound; lia| |exact Words|].
  - unfold wg_L. rewrite INR_IZR_INZ. change (IZR (Z.of_nat (wg_ic s)) <= IZR 1048576)%R.
    apply IZR_le. lia.
  - intros k K Skip. rewrite (proj2 (Ops k)), Skip. exact (proj2 policy_zero_finite).
Qed.
