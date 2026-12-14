(** * The sub-pixel form: both W phases of an H phase as one direct wgmma convolution (issue #1083).

    The phase route (WgmmaPhaseConv.v) runs a stride-2 transposed convolution as four direct convolutions, one per
    output parity [(ah, aw)]. For a W axis of kernel 3 and padding 1 (#2, #16, #36), the two W phases of an H
    phase [ah] read the input columns [u] and [u + 1] only:
    - output [2u] (W parity 0) is tap 1 at column [u];
    - output [2u + 1] (W parity 1) is tap 2 at column [u] plus tap 0 at column [u + 1].
    So both are channels of one direct convolution with a 2-column window, padding [(TH - 1, 1)] and [2 * OC]
    output channels [o2 = 2c + b]: its output column [u + 1] is output [2u + b] of channel [c]. Its weight is

      [wk[((o2*TH + jh)*2 + jw)*IC + i] = wt[((i*OC + c)*KH + wpc_tap KH ah PH jh)*3 + wpc_tap 3 b 1 jw]]
      when [wsp_validb b jw], else [+0] (parity 0's second column).

    The two W words of a channel are adjacent channels of the convolution, so the register pair of a wgmma
    accumulator fragment holds output words [2u] and [2u + 1] (the fold store, WgmmaConvPhaseLayout
    [wc_fold_store]).

    This file composes the stage relation of that convolution into the transposed convolution's:
    - [wsp_terms]: the folded convolution's exact sum at [(QH, u + 1)], channel [o2], over any term function [F]
      with [F +0 _ = 0], is the transposed convolution's at [(2 uh + ah, 2u + b)], channel [c]: a [+0] weight word
      adds nothing;
    - [wsp_exact_subpixel]: the exact sum and the magnitude;
    - [wsp_published_transposed]: every published folded word is within
      [wpc_exact_factor allowances (TH*(2*IC)) * magnitude + 2^-60] of the transposed convolution's exact sum;
      [wsp_published_transposed_wgmma] at [wgmma_tf32_documented_parameters];
    - [wsp_output_transposed]: every output [(oh, ow)] of the transposed convolution is the word the folded
      convolution of H phase [oh mod 2] publishes at [(oh/2 + off_h, ow/2 + 1)], channel [2c + ow mod 2].
    No hardware premise is added: the device premise enters through the stage relation. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.profiles.a100_v0 Require Import MmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingExpInput PolicySums PolicyOperations
 PolicyChains.
From Kcert.Analyses.tf32mma Require Import Tf32MmaTerms Tf32MmaChain Tf32MmaOperands Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvShape Tf32ConvOutput Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32SourceChain Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact Tf32ConvExactAt
 WgmmaPhaseConv.
Import ListNotations.

Open Scope nat_scope.
(** Window column [jw] of W parity [b] carries a tap unless [b = 0] and [jw = 1]. *)
Definition wsp_validb b jw := (0<?b) || (jw=?0).

(** One term of a [TH x TW] phase-form convolution whose weight words are any function [Wf] of the tap and
    channel (WgmmaPhaseConv [wpc_term] with the KRSC words left abstract). *)
Lemma wsp_term : forall IC OC2 H W TH TW QH QW (x wk xn:nat->Z) b o2 (Wf:nat->nat->nat->Z),
 0<IC -> 0<H -> 0<W -> 0<TH -> 0<TW -> QH<H+TH-1 -> QW<W+TW-1 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((b*H+ih)*W+iw)*IC+c)=x (((b*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<TW -> c<IC -> wk (((o2*TH+jh)*TW+jw)*IC+c)=Wf jh jw c) ->
 forall (F:Z->Z->R) jh jw c,jh<TH -> jw<TW -> c<IC ->
 (if tg_insideb (wpc_shape IC OC2 H W TH TW) (QH*(W+TW-1)+QW) (jh*(TW*IC)+(jw*IC+c)) then
    F (wk (tg_weight_index (wpc_shape IC OC2 H W TH TW) o2 (jh*(TW*IC)+(jw*IC+c))))
      (xn (tg_input_index (wpc_shape IC OC2 H W TH TW) b (QH*(W+TW-1)+QW) (jh*(TW*IC)+(jw*IC+c))))
  else 0%R)=
 if wpc_inside H TH QH jh && wpc_inside W TW QW jw then
   F (Wf jh jw c) (x (((b*IC+c)*H+(QH+jh-(TH-1)))*W+(QW+jw-(TW-1))))
 else 0%R.
Proof.
 intros IC OC2 H W TH TW QH QW x wk xn b o2 Wf Ic Hp Wp Th Tw Qh Qw Nhwc Krsc F jh jw c J1 J2 C.
 set (S:=wpc_shape IC OC2 H W TH TW);set (P:=QH*(W+TW-1)+QW).
 assert (STaps:tg_taps S=TH*(TW*IC)) by apply wpc_shape_taps.
 assert (STerms:tg_terms S=TH*(TW*IC)) by apply wpc_shape_terms.
 assert (SOw:tg_out_w S=W+TW-1) by (apply wpc_shape_out_w;assumption).
 assert (SOh:tg_out_h S=H+TH-1) by (apply wpc_shape_out_h;assumption).
 set (k:=jh*(TW*IC)+(jw*IC+c)).
 assert (Inner:jw*IC+c<TW*IC) by nia.
 assert (Kt:k<TH*(TW*IC)) by (unfold k;nia).
 destruct (wpc_divmod jh (TW*IC) (jw*IC+c) Inner) as [Kdiv Kmod];fold k in Kdiv,Kmod.
 assert (Ch:tg_term_channel S k=0) by (unfold tg_term_channel;rewrite STaps;apply Nat.div_small;exact Kt).
 assert (Kw:tg_term_kw S k=jw*IC+c).
 { unfold tg_term_kw;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w];exact Kmod. }
 assert (Kh:tg_term_kh S k=jh).
 { unfold tg_term_kh;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.mod_small;exact J1. }
 assert (Kd:tg_term_kd S k=0).
 { unfold tg_term_kd;rewrite STaps,(Nat.mod_small k) by exact Kt.
   unfold S,wpc_shape;cbn [tg_kernel_w tg_kernel_h];rewrite Kdiv;apply Nat.div_small;exact J1. }
 destruct (wpc_divmod QH (W+TW-1) QW Qw) as [Pdiv Pmod];fold P in Pdiv,Pmod.
 assert (Pw:tg_pos_w S P=QW) by (unfold tg_pos_w;rewrite SOw;exact Pmod).
 assert (Ph:tg_pos_h S P=QH) by (unfold tg_pos_h;rewrite SOw,SOh,Pdiv;apply Nat.mod_small;exact Qh).
 assert (Pd:tg_pos_d S P=0) by (unfold tg_pos_d;rewrite SOw,SOh,Pdiv;apply Nat.div_small;exact Qh).
 assert (Sd:tg_spread_d S P k=0) by (unfold tg_spread_d;rewrite Pd,Kd;reflexivity).
 assert (Sh:tg_spread_h S P k=QH+jh) by (unfold tg_spread_h;rewrite Ph,Kh;unfold S,wpc_shape;cbn [tg_stride_h tg_dilation_h];lia).
 assert (Sw:tg_spread_w S P k=(QW+jw)*IC+c) by (unfold tg_spread_w;rewrite Pw,Kw;unfold S,wpc_shape;cbn [tg_stride_w tg_dilation_w];lia).
 assert (Inside:tg_insideb S P k=wpc_inside H TH QH jh && wpc_inside W TW QW jw).
 { unfold tg_insideb,tg_axis_inb;rewrite Sd,Sh,Sw.
   unfold S,wpc_shape;cbn [tg_pad_d tg_depth tg_pad_h tg_height tg_pad_w tg_width].
   rewrite (wpc_scaled_leb (TW-1) (QW+jw) c IC C).
   replace ((TW-1)*IC+W*IC) with ((TW-1+W)*IC) by lia.
   rewrite (wpc_scaled_ltb (TW-1+W) (QW+jw) c IC C).
   change (0<=?0) with true;change (0<?0+1) with true;cbn [andb].
   reflexivity. }
 rewrite Inside.
 destruct (wpc_inside H TH QH jh) eqn:InH;[|reflexivity].
 destruct (wpc_inside W TW QW jw) eqn:InW;[|reflexivity].
 unfold wpc_inside in InH,InW;apply andb_true_iff in InH as [H1 H2];apply andb_true_iff in InW as [W1 W2].
 apply Nat.leb_le in H1;apply Nat.ltb_lt in H2;apply Nat.leb_le in W1;apply Nat.ltb_lt in W2.
 cbn [andb];f_equal.
 - unfold tg_weight_index;change (tg_weight_flipped S) with false;cbv iota;rewrite STerms.
   rewrite <-Krsc by assumption;f_equal;unfold k;ring.
 - unfold tg_input_index;rewrite Ch,Sd,Sh,Sw;unfold tg_input_at,tg_plane;unfold S,wpc_shape;
   cbn [tg_in_channels tg_depth tg_height tg_width tg_pad_d tg_pad_h tg_pad_w].
   rewrite <-Nhwc by lia;f_equal.
   assert (M:(TW-1)*IC<=(QW+jw)*IC) by (apply Nat.mul_le_mono_r;lia).
   replace ((QW+jw)*IC+c-(TW-1)*IC) with ((QW+jw-(TW-1))*IC+c) by (rewrite Nat.mul_sub_distr_r;lia).
   set (ih:=QH+jh-(TH-1));set (iw:=QW+jw-(TW-1)).
   change (0-0) with 0;ring.
Qed.

(** The exact-sum shape of the folded convolution's output [QH*(W+1) + (u+1)], channel [o2] of W parity [b], is
    the transposed convolution's at [(2 uh + ah, 2u + b)], channel [o], for any term function [F] with
    [F +0 _ = 0]. *)
Theorem wsp_terms : forall IC OC OC2 H W KH PH ah b (wt x wk xn:nat->Z) bb o o2 uh u,
 let TH:=wpc_taps KH ah PH in let QH:=uh+wpc_offset ah PH in
 0<IC -> 0<H -> 0<W -> 0<TH -> QH<H+TH-1 -> u<W -> b<2 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((bb*H+ih)*W+iw)*IC+c)=x (((bb*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<2 -> c<IC ->
   wk (((o2*TH+jh)*2+jw)*IC+c)=
   if wsp_validb b jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 b 1 jw) else 0%Z) ->
 forall F:Z->Z->R,(forall v,F 0%Z v=0%R) ->
 policy_sum (tg_terms (wpc_shape IC OC2 H W TH 2)) (fun k=>
   if tg_insideb (wpc_shape IC OC2 H W TH 2) (QH*(W+2-1)+(u+1)) k then
     F (wk (tg_weight_index (wpc_shape IC OC2 H W TH 2) o2 k))
       (xn (tg_input_index (wpc_shape IC OC2 H W TH 2) bb (QH*(W+2-1)+(u+1)) k))
   else 0%R)=
 wpc_sum IC OC H W KH 3 PH 1 F wt x bb o (2*uh+ah) (2*u+b).
Proof.
 intros IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u TH QH Ic Hp Wp Th Qh U B Nhwc Krsc F Zero.
 set (Wf:=fun jh jw c=>if wsp_validb b jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 b 1 jw) else 0%Z).
 pose proof (wsp_term IC OC2 H W TH 2 QH (u+1) x wk xn bb o2 Wf Ic Hp Wp Th ltac:(lia) Qh ltac:(lia) Nhwc Krsc)
   as Term.
 set (G:=fun th tw=>policy_sum IC (fun c=>F (wt (((c*OC+o)*KH+th)*3+tw))
   (x (((bb*IC+c)*H+(2*uh+ah+PH-th)/2)*W+(2*u+b+1-tw)/2)))).
 (* the transposed side: the channel sum innermost, then the two axis identities *)
 transitivity (policy_sum KH (fun th=>if wpc_hit H (2*uh+ah+PH) th then policy_sum 3 (fun tw=>
   if wpc_hit W (2*u+b+1) tw then G th tw else 0%R) else 0%R)).
 2:{ unfold wpc_sum;rewrite policy_sum_swap;apply policy_sum_ext;intros th _.
     destruct (wpc_hit H (2*uh+ah+PH) th);cbn [andb].
     - rewrite policy_sum_swap;apply policy_sum_ext;intros tw _.
       destruct (wpc_hit W (2*u+b+1) tw);[reflexivity|symmetry;apply wpc_sum_zero].
     - symmetry;rewrite (policy_sum_ext IC _ (fun _=>0%R)) by (intros;apply wpc_sum_zero);apply wpc_sum_zero. }
 etransitivity;[|symmetry;apply (wpc_axis_sum H KH ah PH uh (fun th=>policy_sum 3 (fun tw=>
   if wpc_hit W (2*u+b+1) tw then G th tw else 0%R)))].
 cbv beta;fold TH QH.
 rewrite wpc_shape_terms,policy_sum_split.
 apply policy_sum_ext;intros jh J1.
 rewrite policy_sum_split.
 destruct (wpc_inside H TH QH jh) eqn:InH.
 2:{ rewrite (policy_sum_ext 2 _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros jw J2;rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros c C;rewrite (Term F jh jw c J1 J2 C),InH;reflexivity. }
 rewrite (wpc_axis_sum W 3 b 1 u (fun tw=>G (wpc_tap KH ah PH jh) tw)).
 pose proof InH as InH';unfold wpc_inside in InH';apply andb_true_iff in InH' as [H1 _];apply Nat.leb_le in H1.
 assert (Eh:2*uh+ah+PH=2*QH+wpc_residue ah PH) by (unfold QH;pose proof (wpc_padded ah PH uh);lia).
 assert (Row:(2*uh+ah+PH-wpc_tap KH ah PH jh)/2=QH+jh-(TH-1)).
 { rewrite Eh;unfold wpc_tap;fold TH;apply wpc_tap_input;assumption. }
 (* one window column of the fold against one tap of the W phase *)
 assert (Column:forall jw tw iw,jw<2 -> wsp_validb b jw=true -> wpc_tap 3 b 1 jw=tw -> u+1+jw-(2-1)=iw ->
   (2*u+b+1-tw)/2=iw ->
   policy_sum IC (fun c=>if tg_insideb (wpc_shape IC OC2 H W TH 2) (QH*(W+2-1)+(u+1)) (jh*(2*IC)+(jw*IC+c)) then
     F (wk (tg_weight_index (wpc_shape IC OC2 H W TH 2) o2 (jh*(2*IC)+(jw*IC+c))))
       (xn (tg_input_index (wpc_shape IC OC2 H W TH 2) bb (QH*(W+2-1)+(u+1)) (jh*(2*IC)+(jw*IC+c))))
     else 0%R)=
   if wpc_inside W 2 (u+1) jw then G (wpc_tap KH ah PH jh) tw else 0%R).
 { intros jw tw iw J2 V Tap Iw Iw'.
   destruct (wpc_inside W 2 (u+1) jw) eqn:InW.
   - unfold G;apply policy_sum_ext;intros c C.
     rewrite (Term F jh jw c J1 J2 C),InH,InW;cbn [andb].
     unfold Wf;rewrite V,Tap,Row,Iw'.
     rewrite <-Iw;reflexivity.
   - rewrite (policy_sum_ext IC _ (fun _=>0%R));[apply wpc_sum_zero|].
     intros c C;rewrite (Term F jh jw c J1 J2 C),InH,InW;reflexivity. }
 destruct b as [|[|b']];[| |lia].
 - (* parity 0: tap 1 at column u; the second window column is a +0 word *)
   change (wpc_taps 3 0 1) with 1;change (wpc_offset 0 1) with 0.
   cbn [policy_sum];rewrite !Rplus_0_l.
   match goal with |- (_+policy_sum IC ?g)%R=_ =>
     rewrite (policy_sum_ext IC g (fun _=>0%R)) end.
   2:{ intros c C;cbv beta;rewrite (Term F jh 1 c J1 ltac:(lia) C),InH.
       unfold Wf;cbn [wsp_validb Nat.ltb Nat.leb Nat.eqb orb];rewrite Zero.
       destruct (wpc_inside W 2 (u+1) 1);reflexivity. }
   rewrite wpc_sum_zero,Rplus_0_r.
   rewrite (Column 0 1 u ltac:(lia) eq_refl eq_refl ltac:(lia)).
   2:{ replace (2*u+0+1-1) with (u*2) by lia;apply Nat.div_mul;lia. }
   replace (wpc_inside W 2 (u+1) 0) with true;[replace (wpc_inside W 1 (u+0) 0) with true;[reflexivity|]|];
   symmetry;unfold wpc_inside;apply andb_true_iff;split;(apply Nat.leb_le||apply Nat.ltb_lt);lia.
 - (* parity 1: taps 2 and 0 at columns u and u + 1 *)
   change (wpc_taps 3 1 1) with 2;change (wpc_offset 1 1) with 1.
   apply policy_sum_ext;intros jw J2.
   apply (Column jw (wpc_tap 3 1 1 jw) (u+jw) J2 eq_refl eq_refl ltac:(lia)).
   unfold wpc_tap;change (wpc_residue 1 1) with 0;change (wpc_taps 3 1 1) with 2.
   replace (2*u+1+1-(0+2*(2-1-jw))) with ((u+jw)*2) by lia;apply Nat.div_mul;lia.
Qed.

Open Scope R_scope.
Lemma wsp_exact_zero : forall v,fp32_word_real 0%Z*fp32_word_real v=0.
Proof. intros v;change (fp32_word_real 0%Z) with 0;ring. Qed.
Lemma wsp_magnitude_zero : forall v,Rabs (fp32_word_real 0%Z)*Rabs (fp32_word_real v)=0.
Proof. intros v;change (fp32_word_real 0%Z) with 0;rewrite Rabs_R0;ring. Qed.
Open Scope nat_scope.

Theorem wsp_exact_subpixel : forall IC OC OC2 H W KH PH ah b (wt x wk xn:nat->Z) bb o o2 uh u,
 let TH:=wpc_taps KH ah PH in let QH:=uh+wpc_offset ah PH in
 0<IC -> 0<H -> 0<W -> 0<TH -> QH<H+TH-1 -> u<W -> b<2 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((bb*H+ih)*W+iw)*IC+c)=x (((bb*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<2 -> c<IC ->
   wk (((o2*TH+jh)*2+jw)*IC+c)=
   if wsp_validb b jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 b 1 jw) else 0%Z) ->
 tg_exact (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1))=
   wpc_exact IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b) /\
 tg_magnitude (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1))=
   wpc_magnitude IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b).
Proof.
 intros IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u TH QH Ic Hp Wp Th Qh U B Nhwc Krsc.
 split;[unfold tg_exact,wpc_exact|unfold tg_magnitude,wpc_magnitude].
 - exact (wsp_terms IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u Ic Hp Wp Th Qh U B Nhwc Krsc
     (fun a c=>(fp32_word_real a*fp32_word_real c)%R) wsp_exact_zero).
 - exact (wsp_terms IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u Ic Hp Wp Th Qh U B Nhwc Krsc
     (fun a c=>(Rabs (fp32_word_real a)*Rabs (fp32_word_real c))%R) wsp_magnitude_zero).
Qed.

(** Every published folded word at output [QH*(W+1) + (u+1)], channel [o2] of W parity [b], is within the
    closed-form envelope of the transposed convolution's exact sum at [(2 uh + ah, 2u + b)], channel [o]. *)
Theorem wsp_published_transposed : forall IC OC OC2 H W KH PH ah b (wt x wk xn:nat->Z) bb o o2 uh u,
 let TH:=wpc_taps KH ah PH in let QH:=uh+wpc_offset ah PH in
 0<IC -> 0<H -> 0<W -> 0<TH -> QH<H+TH-1 -> u<W -> b<2 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((bb*H+ih)*W+iw)*IC+c)=x (((bb*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<2 -> c<IC ->
   wk (((o2*TH+jh)*2+jw)*IC+c)=
   if wsp_validb b jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 b 1 jw) else 0%Z) ->
 forall params,wpc_profile params -> forall v,
 TH*(2*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related (tg_output_budget_at params (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1)))
   (tg_source_chain (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1))) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b))<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (TH*(2*IC))*
   wpc_magnitude IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b)+bpow radix2 (-60))%R.
Proof.
 intros IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u TH QH Ic Hp Wp Th Qh U B Nhwc Krsc params Profile v Terms
   WV XV WS XS Related.
 destruct (wpc_published_exact_at params Profile (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1)) v
   ltac:(rewrite wpc_shape_terms;exact Terms) WV XV WS XS Related) as [F E].
 destruct (wsp_exact_subpixel IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u Ic Hp Wp Th Qh U B Nhwc Krsc)
   as [Ex Mag].
 fold TH QH in Ex,Mag.
 rewrite wpc_shape_terms,Ex,Mag in E;exact (conj F E).
Qed.

(** At the wgmma envelope: 20 allowances per k8 instruction. *)
Corollary wsp_published_transposed_wgmma : forall IC OC OC2 H W KH PH ah b (wt x wk xn:nat->Z) bb o o2 uh u,
 let TH:=wpc_taps KH ah PH in let QH:=uh+wpc_offset ah PH in
 0<IC -> 0<H -> 0<W -> 0<TH -> QH<H+TH-1 -> u<W -> b<2 ->
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((bb*H+ih)*W+iw)*IC+c)=x (((bb*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<2 -> c<IC ->
   wk (((o2*TH+jh)*2+jw)*IC+c)=
   if wsp_validb b jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 b 1 jw) else 0%Z) ->
 forall v,
 TH*(2*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 tc_output_related (tg_output_budget_at wgmma_tf32_documented_parameters (wpc_shape IC OC2 H W TH 2) wk xn bb o2
   (QH*(W+2-1)+(u+1))) (tg_source_chain (wpc_shape IC OC2 H W TH 2) wk xn bb o2 (QH*(W+2-1)+(u+1))) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b))<=
  wpc_exact_factor 20 (TH*(2*IC))*wpc_magnitude IC OC H W KH 3 PH 1 wt x bb o (2*uh+ah) (2*u+b)+bpow radix2 (-60))%R.
Proof.
 intros IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u TH QH Ic Hp Wp Th Qh U B Nhwc Krsc.
 exact (wsp_published_transposed IC OC OC2 H W KH PH ah b wt x wk xn bb o o2 uh u Ic Hp Wp Th Qh U B Nhwc Krsc
   wgmma_tf32_documented_parameters wpc_profile_wgmma).
Qed.

(** ** Every output of the transposed convolution is one folded word
    Output [(oh, ow)], [ow < 2W], is the word the folded convolution of H phase [oh mod 2] publishes at
    [(oh/2 + off_h, ow/2 + 1)], channel [o2] of W parity [ow mod 2] (#2: [o2 = 2o + ow mod 2]). *)
Theorem wsp_output_transposed : forall params,wpc_profile params ->
 forall IC OC OC2 H W KH PH OPH (wt x wk xn:nat->Z) bb o o2 oh ow v,
 0<IC -> 0<H -> 0<W -> wpc_coversb H KH PH OPH=true -> oh<wpc_out H KH PH OPH -> ow<2*W ->
 let ah:=oh mod 2 in let TH:=wpc_taps KH ah PH in
 (forall ih iw c,ih<H -> iw<W -> c<IC -> xn (((bb*H+ih)*W+iw)*IC+c)=x (((bb*IC+c)*H+ih)*W+iw)) ->
 (forall jh jw c,jh<TH -> jw<2 -> c<IC ->
   wk (((o2*TH+jh)*2+jw)*IC+c)=
   if wsp_validb (ow mod 2) jw then wt (((c*OC+o)*KH+wpc_tap KH ah PH jh)*3+wpc_tap 3 (ow mod 2) 1 jw) else 0%Z) ->
 TH*(2*IC)<=tg_term_limit ->
 tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
 let s:=wpc_shape IC OC2 H W TH 2 in
 let pos:=(oh/2+wpc_offset ah PH)*(W+2-1)+(ow/2+1) in
 tc_output_related (tg_output_budget_at params s wk xn bb o2 pos) (tg_source_chain s wk xn bb o2 pos) v ->
 policy_finite v /\
 (Rabs (fp32_word_real v-wpc_exact IC OC H W KH 3 PH 1 wt x bb o oh ow)<=
  wpc_exact_factor (mma_tf32_rounding_allowances params) (TH*(2*IC))*
   wpc_magnitude IC OC H W KH 3 PH 1 wt x bb o oh ow+bpow radix2 (-60))%R.
Proof.
 intros params Profile IC OC OC2 H W KH PH OPH wt x wk xn bb o o2 oh ow v Ic Hp Wp CH OH OW ah TH
   Nhwc Krsc Terms WV XV WS XS s pos Related.
 destruct (wpc_coversb_sound _ _ _ _ CH oh OH) as [Th Qh].
 assert (Eh:oh=2*(oh/2)+ah) by (unfold ah;apply Nat.div_mod_eq).
 assert (Ew:ow=2*(ow/2)+ow mod 2) by apply Nat.div_mod_eq.
 assert (B:ow mod 2<2) by (apply Nat.mod_upper_bound;lia).
 assert (U:ow/2<W) by (apply Nat.Div0.div_lt_upper_bound;lia).
 pose proof (wsp_published_transposed IC OC OC2 H W KH PH ah (ow mod 2) wt x wk xn bb o o2 (oh/2) (ow/2)
   Ic Hp Wp Th Qh U B Nhwc Krsc params Profile v Terms WV XV WS XS Related) as R.
 rewrite <-Eh,<-Ew in R;exact R.
Qed.

(** #2's folded convolutions: [IC = 64], [2 * OC = 128] channels, [128 x 128] input; [TH*(2*IC)] terms are
    [128] (even H) and [256] (odd H). *)
Lemma wsp_l2_2 : wpc_taps 3 0 1=1 /\ wpc_taps 3 1 1=2 /\ wpc_offset 0 1=0 /\ wpc_offset 1 1=1 /\
 1*(2*64)<=tg_term_limit /\ 2*(2*64)<=tg_term_limit /\ wpc_out 128 3 1 1=2*128.
Proof. unfold tg_term_limit;repeat split;cbv;lia. Qed.
