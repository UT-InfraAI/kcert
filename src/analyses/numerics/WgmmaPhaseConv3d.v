(** * The 3D phase route: a stride-2 3D transposed convolution as eight direct volumetric wgmma convolutions
    (study/compiler_requests/tf32-wgmma-conv3d-l2; bench/problems/kernelbench_l2_common/wgmma_volume.py)

    A stride-2 3D transposed convolution of an [IC]-channel [D x H x W] input [x] and an [[IC, OC, KD, KH, KW]]
    weight [w] with paddings [(PD, PH, PW)],

      [y[b, oc, od, oh, ow] = sum over ic, td, th, tw with 2 id - PD + td = od, 2 ih - PH + th = oh and
       2 iw - PW + tw = ow of x[b, ic, id, ih, iw] w[ic, oc, td, th, tw]],

    splits on every axis into the two output phases [o = 2u + a] of analyses/numerics/WgmmaPhaseConv.v, so into
    eight phases [(ad, ah, aw)]. Phase [(ad, ah, aw)] is the stride-1 direct convolution over the original input of
    kernel [(TD, TH, TW)] ([wpc_taps]) with symmetric padding [(TD - 1, TH - 1, TW - 1)] and the flipped taps
    [wpc_tap]: its output [(ud + off_d, uh + off_h, uw + off_w)] is the transposed output
    [(2 ud + ad, 2 uh + ah, 2 uw + aw)]. Each phase is unit stride, so the pipeline runs it as the volumetric conv
    stage (WgmmaConv3dIm2col, WgmmaConvVolume, Tf32PipelineStage.wc_mixed_stage_sound), whose relation every
    published phase word carries.

    This file states the term correspondence on the three axes, the 3D counterpart of [wpc_axis_sum]:
    - [wp3_phase_terms]: the transposed sum over the [KD x KH x KW] taps at [(2 ud + ad, 2 uh + ah, 2 uw + aw)] is the
      phase sum over its [TD x TH x TW] flipped taps at [(ud + off_d, uh + off_h, uw + off_w)], each term present
      exactly when the phase input is inside ([wpc_inside]), for any term function [f];
    - [wp3_zero_extension]: the extended form of #38 (wgmma_volume.extend): a one-tap width axis read as a two-tap
      axis whose tap 0 is a zero word has the same sum (the zero tap's term is [x * 0 = 0]; the other tap reads the
      same input, inside under the same condition);
    - [wp3_covers]: every output of the three axes is one phase word when each axis is covered ([wpc_coversb]);
      [wp3_covers_l2]: the axes of #20 and #38 ([16, 32, 32], k 3, p 1, op 1) and #34 ([16, 32, 32], k 4, p 1, op 0).
    The rounding relation of the phase words is the stage's; the composition with the package tails is checked
    numerically by the runners (wgmma_volume.placement_check). No hardware premise is added, and nothing here is
    trusted. *)
From Stdlib Require Import Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra.
From Kcert.Spec.numerics Require Import PolicySums.
From Kcert.Analyses.numerics Require Import WgmmaPhaseConv.
Import ListNotations.
Open Scope R_scope.

(** The transposed sum at padded output coordinates [(sd, sh, sw) = (od + PD, oh + PH, ow + PW)]: the taps that hit. *)
Definition wp3_transposed_sum nd nh nw kd kh kw sd sh sw (f:nat->nat->nat->R) : R :=
 policy_sum kd (fun td=>if wpc_hit nd sd td then
  policy_sum kh (fun th=>if wpc_hit nh sh th then
   policy_sum kw (fun tw=>if wpc_hit nw sw tw then f td th tw else 0) else 0) else 0).

(** The phase sum of phase [(ad, ah, aw)] at its output [(ud + off_d, uh + off_h, uw + off_w)]: the flipped taps
    whose input is inside. *)
Definition wp3_phase_sum nd nh nw kd kh kw pd ph pw ad ah aw ud uh uw (f:nat->nat->nat->R) : R :=
 policy_sum (wpc_taps kd ad pd) (fun jd=>if wpc_inside nd (wpc_taps kd ad pd) (ud+wpc_offset ad pd) jd then
  policy_sum (wpc_taps kh ah ph) (fun jh=>if wpc_inside nh (wpc_taps kh ah ph) (uh+wpc_offset ah ph) jh then
   policy_sum (wpc_taps kw aw pw) (fun jw=>if wpc_inside nw (wpc_taps kw aw pw) (uw+wpc_offset aw pw) jw then
    f (wpc_tap kd ad pd jd) (wpc_tap kh ah ph jh) (wpc_tap kw aw pw jw) else 0) else 0) else 0).

(** The term correspondence on three axes: [wpc_axis_sum] on each axis, outermost first. *)
Theorem wp3_phase_terms : forall nd nh nw kd kh kw pd ph pw ad ah aw ud uh uw f,
 wp3_transposed_sum nd nh nw kd kh kw (2*ud+ad+pd) (2*uh+ah+ph) (2*uw+aw+pw) f=
 wp3_phase_sum nd nh nw kd kh kw pd ph pw ad ah aw ud uh uw f.
Proof.
 intros nd nh nw kd kh kw pd ph pw ad ah aw ud uh uw f;unfold wp3_transposed_sum,wp3_phase_sum.
 rewrite (wpc_axis_sum nd kd ad pd ud).
 apply policy_sum_ext;intros jd _.
 destruct (wpc_inside nd (wpc_taps kd ad pd) (ud+wpc_offset ad pd) jd);[|reflexivity].
 rewrite (wpc_axis_sum nh kh ah ph uh).
 apply policy_sum_ext;intros jh _.
 destruct (wpc_inside nh (wpc_taps kh ah ph) (uh+wpc_offset ah ph) jh);[|reflexivity].
 rewrite (wpc_axis_sum nw kw aw pw uw).
 reflexivity.
Qed.

(** The extended form: a one-tap axis read as two taps with padding 1, the first a zero word. *)
Lemma wp3_zero_extension : forall n q (g:R),
 policy_sum 2 (fun j=>if wpc_inside n 2 q j then (if Nat.eqb j 0 then 0 else g) else 0)=
 policy_sum 1 (fun j=>if wpc_inside n 1 q j then g else 0).
Proof.
 intros n q g;cbn [policy_sum Nat.eqb].
 assert (Z:forall b:bool,(if b then 0 else 0)=0) by (intros [|];reflexivity).
 rewrite Z;unfold wpc_inside.
 replace (q+1)%nat with (S q) by lia;replace (q+0)%nat with q by lia.
 replace (2-1)%nat with 1%nat by lia;replace (1-1)%nat with 0%nat by lia.
 destruct (Nat.leb_spec 1 (S q)),(Nat.ltb_spec (S q) (1+n)),(Nat.leb_spec 0 q),(Nat.ltb_spec q (0+n));
   cbn [andb];lra||lia.
Qed.

(** Every output of the three axes is one phase word. *)
Open Scope nat_scope.
Lemma wp3_covers : forall nd nh nw kd kh kw pd ph pw qd qh qw od oh ow,
 wpc_coversb nd kd pd qd=true -> wpc_coversb nh kh ph qh=true -> wpc_coversb nw kw pw qw=true ->
 od<wpc_out nd kd pd qd -> oh<wpc_out nh kh ph qh -> ow<wpc_out nw kw pw qw ->
 (0<wpc_taps kd (od mod 2) pd /\ od/2+wpc_offset (od mod 2) pd<nd+wpc_taps kd (od mod 2) pd-1) /\
 (0<wpc_taps kh (oh mod 2) ph /\ oh/2+wpc_offset (oh mod 2) ph<nh+wpc_taps kh (oh mod 2) ph-1) /\
 (0<wpc_taps kw (ow mod 2) pw /\ ow/2+wpc_offset (ow mod 2) pw<nw+wpc_taps kw (ow mod 2) pw-1) /\
 od=2*(od/2)+od mod 2 /\ oh=2*(oh/2)+oh mod 2 /\ ow=2*(ow/2)+ow mod 2.
Proof.
 intros nd nh nw kd kh kw pd ph pw qd qh qw od oh ow Cd Ch Cw Od Oh Ow.
 repeat split;try apply Nat.div_mod_eq;
   [apply (wpc_coversb_sound _ _ _ _ Cd od Od)|apply (wpc_coversb_sound _ _ _ _ Cd od Od)
   |apply (wpc_coversb_sound _ _ _ _ Ch oh Oh)|apply (wpc_coversb_sound _ _ _ _ Ch oh Oh)
   |apply (wpc_coversb_sound _ _ _ _ Cw ow Ow)|apply (wpc_coversb_sound _ _ _ _ Cw ow Ow)].
Qed.

(** The selected phase address in a packed channel row. The phase
    extents may include padding or the extended phase's spare output. *)
Definition wp3_packed_address row cd ch cw pd ph pw od oh ow :=
  let d:=od/2+wpc_offset (od mod 2) pd in
  let h:=oh/2+wpc_offset (oh mod 2) ph in
  let w:=ow/2+wpc_offset (ow mod 2) pw in
  ((row*cd+d)*ch+h)*cw+w.

Theorem wp3_packed_phase_address_in_bounds :
  forall nd nh nw kd kh kw pd ph pw qd qh qw od oh ow rows row cd ch cw,
  wpc_coversb nd kd pd qd=true -> wpc_coversb nh kh ph qh=true -> wpc_coversb nw kw pw qw=true ->
  od<wpc_out nd kd pd qd -> oh<wpc_out nh kh ph qh -> ow<wpc_out nw kw pw qw ->
  nd+wpc_taps kd (od mod 2) pd-1<=cd ->
  nh+wpc_taps kh (oh mod 2) ph-1<=ch ->
  nw+wpc_taps kw (ow mod 2) pw-1<=cw ->
  row<rows ->
  let address:=wp3_packed_address row cd ch cw pd ph pw od oh ow in
  address<rows*cd*ch*cw /\ address mod (rows*cd*ch*cw)=address.
Proof.
  intros nd nh nw kd kh kw pd ph pw qd qh qw od oh ow rows row cd ch cw
    CoverD CoverH CoverW Depth Height Width PitchD PitchH PitchW Row address.
  pose proof (wp3_covers _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    CoverD CoverH CoverW Depth Height Width) as [[_ FitD] [[_ FitH] [[_ FitW] _]]].
  set (d:=od/2+wpc_offset (od mod 2) pd) in *.
  set (h:=oh/2+wpc_offset (oh mod 2) ph) in *.
  set (w:=ow/2+wpc_offset (ow mod 2) pw) in *.
  assert (Extend:forall r n pitch coordinate,
    r<n -> coordinate<pitch -> r*pitch+coordinate<n*pitch).
  { intros r n pitch coordinate R Coordinate.
    apply Nat.lt_le_trans with (m:=(S r)*pitch).
    - rewrite Nat.mul_succ_l;lia.
    - apply Nat.mul_le_mono_r;lia. }
  assert (Bound:address<rows*cd*ch*cw).
  { unfold address,wp3_packed_address;fold d h w.
    repeat apply Extend;lia. }
  split;[exact Bound|now apply Nat.mod_small].
Qed.

(** #20 and #38: input [16, 32, 32], k 3, p 1, op 1; #34: input [16, 32, 32], k 4, p 1, op 0. *)
Lemma wp3_covers_l2 :
 wpc_coversb 16 3 1 1=true /\ wpc_coversb 32 3 1 1=true /\ wpc_coversb 16 4 1 0=true /\ wpc_coversb 32 4 1 0=true /\
 wpc_out 16 3 1 1=32 /\ wpc_out 32 3 1 1=64 /\ wpc_out 16 4 1 0=32 /\ wpc_out 32 4 1 0=64.
Proof. repeat split;vm_compute;reflexivity. Qed.
