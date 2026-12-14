(** Geometry shared by a direct 2-D correlation and the Winograd tile.
    [tq_pad_h] and [tq_pad_w] are low padding in gather coordinates.
    For transposed convolution the source has already converted p to 2-p.
    Check both declared output extents before accepting a whole-tile rewrite. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction OrderedPhaseConv WinogradConv.
Open Scope nat_scope.

Inductive winograd_rejection :=
  | WinogradSource | WinogradRank | WinogradStride | WinogradFilter | WinogradGroups
  | WinogradDilation | WinogradPadding | WinogradChannels | WinogradOutput | WinogradTail.

Definition winograd_gather_shape s : xq_shape :=
  {| xq_groups := 1; xq_group := {|
    tq_out_channels := wg_oc s; tq_in_channels := wg_ic s;
    tq_depth := 1; tq_height := wg_height s; tq_width := wg_width s;
    tq_kernel_d := 1; tq_kernel_h := 3; tq_kernel_w := 3;
    tq_step_d := 1; tq_step_h := 1; tq_step_w := 1;
    tq_dilation_d := 1; tq_dilation_h := 1; tq_dilation_w := 1;
    tq_pad_d := 0; tq_pad_h := wg_pad_h s; tq_pad_w := wg_pad_w s;
    tq_out_d := 1; tq_out_h := wg_out_h s; tq_out_w := wg_out_w s |} |}.

Definition winograd_check_shape rank shape : (wg_shape + winograd_rejection)%type :=
  let q := xq_group shape in
  let s := {|wg_oc := tq_out_channels q; wg_ic := tq_in_channels q;
    wg_height := tq_height q; wg_width := tq_width q;
    wg_pad_h := tq_pad_h q; wg_pad_w := tq_pad_w q|} in
  if negb ((rank =? 2) && (tq_depth q =? 1) && (tq_out_d q =? 1)) then inr WinogradRank else
  if negb ((tq_step_d q =? 1) && (tq_step_h q =? 1) && (tq_step_w q =? 1)) then inr WinogradStride else
  if negb ((tq_kernel_d q =? 1) && (tq_kernel_h q =? 3) && (tq_kernel_w q =? 3)) then inr WinogradFilter else
  if negb (xq_groups shape =? 1) then inr WinogradGroups else
  if negb ((tq_dilation_d q =? 1) && (tq_dilation_h q =? 1) && (tq_dilation_w q =? 1)) then inr WinogradDilation else
  if negb ((0 <? wg_ic s) && (0 <? wg_oc s) && (N.of_nat (wg_ic s) <=? 1048576)%N) then inr WinogradChannels else
  if negb ((tq_pad_d q =? 0) && (wg_pad_h s <=? 2) && (wg_pad_w s <=? 2) &&
           (wg_pad_h s <=? wg_height s) && (wg_pad_w s <=? wg_width s)) then inr WinogradPadding else
  if negb (wg_shape_validb s && (tq_out_h q =? wg_out_h s) && (tq_out_w q =? wg_out_w s)) then inr WinogradOutput else
  if Nat.even (wg_out_h s) && Nat.even (wg_out_w s) then inl s else inr WinogradTail.

Theorem winograd_check_shape_sound : forall rank shape s,
  winograd_check_shape rank shape = inl s ->
  rank=2 /\ shape=winograd_gather_shape s /\ wg_shape_validb s=true /\
  (N.of_nat (wg_ic s) <= 1048576)%N /\ Nat.even (wg_out_h s)=true /\ Nat.even (wg_out_w s)=true.
Proof.
  intros rank [groups q] s. destruct q. unfold winograd_check_shape. cbn -[wg_shape_validb wg_out_h wg_out_w].
  repeat match goal with |- context [if ?b then _ else _] =>
    destruct b eqn:?; [try discriminate|try discriminate] end.
  intro Equal; inversion Equal; subst s.
  repeat match goal with H: negb _ = false |- _ => apply negb_false_iff in H end.
  repeat match goal with H: _ && _ = true |- _ => apply andb_true_iff in H; destruct H end.
  repeat match goal with H: Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H end.
  repeat match goal with H: N.leb _ _ = true |- _ => apply N.leb_le in H end.
  subst. repeat split; try assumption; reflexivity.
Qed.

From Kcert.Spec.machine Require Import OrderedTileConv.

(** The #434 direct convolution computes valid windows with a contiguous
    [OC,IC,K...] filter and no padding. Its decoded window extents determine
    the shape of the packed Winograd consumer. *)
Definition winograd_forward_geometry s :=
  {|xq_groups:=1;xq_group:={|
    tq_out_channels:=oc_out_channels s;tq_in_channels:=oc_in_channels s;
    tq_depth:=oc_depth s;tq_height:=oc_height s;tq_width:=oc_width s;
    tq_kernel_d:=oc_kernel_d s;tq_kernel_h:=oc_kernel_h s;tq_kernel_w:=oc_kernel_w s;
    tq_step_d:=1;tq_step_h:=1;tq_step_w:=1;tq_dilation_d:=1;tq_dilation_h:=1;tq_dilation_w:=1;
    tq_pad_d:=0;tq_pad_h:=0;tq_pad_w:=0;tq_out_d:=oc_out_d s;tq_out_h:=oc_out_h s;tq_out_w:=oc_out_w s|}|}.
