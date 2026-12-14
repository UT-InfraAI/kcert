(** The #434 forward chain and the #466 consumer of a packed filter.
    [Packed] is the per-tap word equation established by the gather producer. *)
From Stdlib Require Import Reals.Reals Arith.PeanoNat Lists.List ZArith.ZArith Lia.
From Kcert.Spec.machine Require Import OrderedTileConv WinogradConv OrderedPhaseConv Tf32PhaseConvContraction.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations PolicyChains PolicyWinograd.
From Kcert.Analyses.winograd Require Import DirectShape.
From Kcert.Analyses.numerics Require Import DirectWinograd WinogradGatherRefinement.
Open Scope nat_scope.

Definition winograd_forward_word s (W:nat->Z) oc ic k l :=
  W ((oc*wg_ic s+ic)*9+3*k+l).
Definition winograd_forward_shape s :=
  {|oc_out_channels:=wg_oc s;oc_in_channels:=wg_ic s;oc_depth:=1;oc_height:=wg_height s;
    oc_width:=wg_width s;oc_kernel_d:=1;oc_kernel_h:=3;oc_kernel_w:=3|}.

Lemma winograd_forward_shape_sound : forall rank shape s,
  winograd_check_shape rank (winograd_forward_geometry shape)=inl s ->
  shape=winograd_forward_shape s /\ wg_pad_h s=0 /\ wg_pad_w s=0.
Proof.
  intros rank shape s H. destruct (winograd_check_shape_sound _ _ _ H) as [_ [E _]].
  destruct shape,s. inversion E; subst; repeat split.
Qed.

Lemma winograd_forward_operands : forall s W P X batch oc pos k,
  wg_shape_validb s=true -> wg_pad_h s=0 -> wg_pad_w s=0 -> pos<wg_out_plane s ->
  (forall ic row col, ic<wg_ic s -> row<3 -> col<3 ->
     wg_filter s P oc ic row col=winograd_forward_word s W oc ic row col) ->
  k<wg_ic s*9 ->
  let shape:=winograd_forward_shape s in let oh:=pos/wg_out_w s in let ow:=pos mod wg_out_w s in
  let d:=wg_patch s X batch (oh/2) (ow/2) in
  direct_filter_word (wg_filter s P oc) k=W (oc_weight_index shape oc k) /\
  direct_patch_word d (oh mod 2) (ow mod 2) k=X (oc_input_index shape batch pos k).
Proof.
  intros s W P X batch oc pos k Valid Ph Pw Pos Packed K shape oh ow d.
  unfold wg_shape_validb in Valid. repeat rewrite Bool.andb_true_iff in Valid.
  repeat match type of Valid with _ /\ _ => destruct Valid as [Valid ?] end.
  repeat match goal with H: Nat.ltb _ _=true |- _ => apply Nat.ltb_lt in H end.
  assert (Hgt:2<wg_height s) by lia. assert (Wgt:2<wg_width s) by lia.
  assert (OW : wg_out_w s=wg_width s-2) by (unfold wg_out_w; lia).
  assert (OH : wg_out_h s=wg_height s-2) by (unfold wg_out_h; lia).
  assert (RowBound:oh<wg_out_h s) by (unfold oh; apply Nat.Div0.div_lt_upper_bound; unfold wg_out_plane in Pos; nia).
  assert (V:ow<wg_out_w s) by (unfold ow; apply Nat.mod_upper_bound; lia).
  assert (T:k mod 9<9) by (apply Nat.mod_upper_bound;lia).
  assert (Tr:k mod 9/3<3) by (apply Nat.Div0.div_lt_upper_bound;lia).
  assert (Tc:k mod 3<3) by (apply Nat.mod_upper_bound;lia).
  assert (C:k mod 9 mod 3=k mod 3).
  { change 9 with (3*3). rewrite Nat.Div0.mod_mul_r,Nat.mul_comm,Nat.Div0.mod_add,Nat.Div0.mod_mod. reflexivity. }
  assert (Flat:3*(k mod 9/3)+k mod 3=k mod 9) by (rewrite <-C; pose proof (Nat.div_mod (k mod 9) 3 ltac:(lia));lia).
  split.
  - unfold direct_filter_word. rewrite Packed by (try assumption;apply Nat.Div0.div_lt_upper_bound;lia).
    unfold winograd_forward_word,oc_weight_index. change (oc_terms shape) with (wg_ic s*9).
    f_equal. pose proof (Nat.div_mod k 9 ltac:(lia)). nia.
  - unfold direct_patch_word,d,wg_patch,wg_input_at.
    replace (2*(oh/2)+(oh mod 2+k mod 9/3)) with (oh+k mod 9/3) by (pose proof (Nat.div_mod oh 2 ltac:(lia));lia).
    replace (2*(ow/2)+(ow mod 2+k mod 3)) with (ow+k mod 3) by (pose proof (Nat.div_mod ow 2 ltac:(lia));lia).
    rewrite Ph,Pw,!Nat.add_0_l,!Nat.sub_0_r. cbn [Nat.leb andb].
    assert (IR: (oh+k mod 9/3 <? wg_height s)=true) by (apply Nat.ltb_lt;lia).
    assert (IC: (ow+k mod 3 <? wg_width s)=true) by (apply Nat.ltb_lt;lia). rewrite IR,IC. cbn [andb].
    unfold oc_input_index,oc_pos_d,oc_pos_h,oc_pos_w,oc_term_kd,oc_term_kh,oc_term_kw,oc_term_channel.
    change (oc_taps shape) with 9. change (oc_kernel_w shape) with 3. change (oc_kernel_h shape) with 3.
    replace (oc_out_w shape) with (wg_out_w s) by (unfold oc_out_w,shape,winograd_forward_shape; cbn;lia).
    replace (oc_out_h shape) with (wg_out_h s) by (unfold oc_out_h,shape,winograd_forward_shape; cbn;lia).
    fold oh ow. rewrite (Nat.div_small oh), (Nat.mod_small oh), (Nat.div_small (k mod 9/3)),
      (Nat.mod_small (k mod 9/3)), C by lia.
    f_equal. unfold wg_plane,oc_plane,shape,winograd_forward_shape;cbn;nia.
Qed.

Theorem checked_forward_winograd_error : forall rank shape s W P X idx,
  winograd_check_shape rank (winograd_forward_geometry shape)=inl s ->
  let row:=idx/wg_out_plane s in let pos:=idx mod wg_out_plane s in
  let oh:=pos/wg_out_w s in let ow:=pos mod wg_out_w s in let p:=oh mod 2 in let q:=ow mod 2 in
  let d:=wg_patch s X (row/wg_oc s) (oh/2) (ow/2) in let g:=wg_filter s P (row mod wg_oc s) in
  (forall ic k l, ic<wg_ic s -> k<3 -> l<3 -> g ic k l=winograd_forward_word s W (row mod wg_oc s) ic k l) ->
  (forall ic, ic<wg_ic s -> wg_word_bounded (d ic) 4 4 /\ wg_word_bounded (g ic) 3 3) ->
  policy_finite (oc_chain shape W X row pos) /\ policy_finite (wg_value s P X idx) /\
  (Rabs (fp32_word_real (wg_value s P X idx)-fp32_word_real (oc_chain shape W X row pos))
   <=winograd_error_budget d g (wg_ic s) p q+direct_error_budget d g (wg_ic s) p q)%R.
Proof.
  intros rank shape s W P X idx Check row pos oh ow p q d g Packed Words.
  destruct (winograd_check_shape_sound _ _ _ Check) as [_ [_ [Valid [Channels _]]]].
  destruct (winograd_forward_shape_sound _ _ _ Check) as [-> [Ph Pw]].
  assert (Pos:pos<wg_out_plane s).
  { unfold pos. apply Nat.mod_upper_bound. unfold wg_shape_validb in Valid. repeat rewrite Bool.andb_true_iff in Valid.
    repeat match type of Valid with _ /\ _=> destruct Valid as [Valid ?] end.
    repeat match goal with H:Nat.ltb _ _=true |- _=>apply Nat.ltb_lt in H end.
    unfold wg_out_plane,wg_out_h,wg_out_w;nia. }
  assert (Word:oc_chain (winograd_forward_shape s) W X row pos=direct_word d g (fun _=>true) (wg_ic s) p q).
  { unfold oc_chain,direct_word. change (oc_terms (winograd_forward_shape s)) with (wg_ic s*9).
    rewrite direct_gather_fold. generalize (Nat.le_refl (wg_ic s*9)). generalize (wg_ic s*9) at 1 3 4.
    intros n. induction n as [|k IH]; intros K; [reflexivity|]. cbn [policy_fold]. rewrite IH by lia.
    destruct (winograd_forward_operands s W P X (row/wg_oc s) (row mod wg_oc s) pos k Valid Ph Pw Pos Packed ltac:(lia))
      as [F D]. unfold d,p,q,g,oh,ow. rewrite F,D. reflexivity. }
  change (wg_value s P X idx) with (wg_output d g (wg_ic s) p q). rewrite Word.
  apply direct_winograd_error; [apply Nat.mod_upper_bound;lia|apply Nat.mod_upper_bound;lia| |exact Words|discriminate].
  unfold wg_L. rewrite INR_IZR_INZ. change (IZR (Z.of_nat (wg_ic s))<=IZR 1048576)%R.
  apply IZR_le;lia.
Qed.
