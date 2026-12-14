(** End-to-end real-Model bounds for the TF32 phase activation chains #5 and #16, and for #2 on the
    aligned #16 row-run pipeline. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicyOperations PolicyTransport PolicyActivations PolicySums.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32PhaseConvNumerics Tf32ConvNumerics Tf32ConvExact Tf32PhaseConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_lse_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_activation_conv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
Open Scope R_scope.

(** On each axis, with stride 2 and pad 1, the Model scatters input i at
    tap t to 2*i+t-1. The source gathers with flipped tap K-1-t and
    equivalent padding K-2. Output padding changes the output extent. *)
Lemma l2ph_transposed_axis : forall o i t K:Z,
 (0<=t<K)%Z ->
 ((o=2*i+t-1)%Z <->
  ((o+(K-1-t)-(K-2)) mod 2=0 /\ (o+(K-1-t)-(K-2))/2=i)%Z).
Proof.
 intros o i t K T;split.
 - intros ->;replace (2*i+t-1+(K-1-t)-(K-2))%Z with (i*2)%Z by ring.
   rewrite Z.mod_mul,Z.div_mul by lia;auto.
 - intros [R D];pose proof (Z.div_mod (o+(K-1-t)-(K-2)) 2 ltac:(lia));lia.
Qed.

Lemma l2ph_channel_index : forall b channels plane c p,
 (0<channels)%nat -> (0<plane)%nat -> (c<channels)%nat -> (p<plane)%nat ->
 ((((b*channels+c)*plane+p)/plane) mod channels=c)%nat.
Proof.
 intros b channels plane c p C P Cc Pp.
 rewrite Nat.div_add_l by lia;rewrite (Nat.div_small p plane Pp),Nat.add_0_r.
 rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia.
 rewrite (Nat.mod_small c channels Cc),Nat.add_0_l,(Nat.mod_small c channels Cc);reflexivity.
Qed.

Definition l2ph5_word c bias offset := l2_tanh_word (l2ac_shift c bias offset).
Definition l2ph5_exact X bias offset := tanh (X+fp32_word_real bias-fp32_word_real offset).
Definition l2ph5_bound c bias offset E :=
 l2ac_shift_bound c bias offset E+l2_tanh_own (fp32_word_real (l2ac_shift c bias offset)).
Definition l2ph5_room c bias offset :=
 policy_finite bias /\ policy_finite offset /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c bias)-fp32_word_real offset)<=policy_overflow /\
 Rabs (fp32_word_real (l2ac_shift c bias offset))<=bpow radix2 60.

Lemma l2ph5_tail : forall c bias offset X E,
 policy_finite c -> l2ph5_room c bias offset -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2ph5_word c bias offset) /\
 Rabs (fp32_word_real (l2ph5_word c bias offset)-l2ph5_exact X bias offset)<=l2ph5_bound c bias offset E.
Proof.
 intros c bias offset X E CF [BF [OF [Add [Sub Room]]]] Close.
 destruct (l2ac_shift_error _ _ _ _ _ CF BF OF Add Sub Close) as [SF SE].
 exact (l2a_tanh_error _ _ _ SF Room SE).
Qed.

Theorem l2ph5_original : forall s w x b oc p c bias offset,
 (tq_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tq_output_budget s w x b oc p) (tq_source_chain s w x b oc p) c ->
 l2ph5_room c bias offset ->
 policy_finite (l2ph5_word c bias offset) /\
 Rabs (fp32_word_real (l2ph5_word c bias offset)-l2ph5_exact (tq_exact s w x b oc p) bias offset)<=
 l2ph5_bound c bias offset (tg_exact_factor (tq_terms s)*tq_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
 intros s w x b oc p c bias offset K WV XV WS XS Related Room.
 destruct (tq_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2ph5_tail _ _ _ _ _ CF Room Close).
Qed.

Definition l2ph16_mish c bias := l2g_mish_word (policy_add c bias).
Definition l2ph16_clamped c bias := l2a_clamp (policy_add (l2ph16_mish c bias) l2_half).
Definition l2ph16_word c bias := policy_multiply (l2ph16_clamped c bias) l2_two.
Definition l2ph16_exact X bias := l2a_real_clamp (policy_mish (X+fp32_word_real bias)+1/2)*2.
Definition l2ph16_bound c bias E :=
 let v:=policy_add c bias in
 let e:=8/5*l2a_biased_bound c bias E+l2a_mish_own v+
        fp32_u*Rabs (fp32_word_real (l2ph16_mish c bias)+1/2) in
 2*e+fp32_u*Rabs (fp32_word_real (l2ph16_clamped c bias)*2)+policy_tiny.
Definition l2ph16_room c bias :=
 policy_finite bias /\
 Rabs (fp32_word_real c+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c bias))<=80 /\
 Rabs (fp32_word_real (l2ph16_mish c bias)+1/2)<=policy_overflow /\
 Rabs (fp32_word_real (l2ph16_clamped c bias)*2)<=policy_overflow.

Lemma l2ph16_tail : forall c bias X E,
 policy_finite c -> l2ph16_room c bias -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2ph16_word c bias) /\
 Rabs (fp32_word_real (l2ph16_word c bias)-l2ph16_exact X bias)<=l2ph16_bound c bias E.
Proof.
 intros c bias X E CF [BF [Add [Mish [Half Scale]]]] Close.
 destruct l2_half_value as [HF HV];destruct l2_two_value as [TF TV].
 destruct (policy_transport_add_word _ _ _ _ CF BF Add Close) as [VF VE].
 destruct (l2a_mish_error _ _ _ VF Mish VE) as [MF ME].
 destruct (policy_transport_add_word _ l2_half _ _ MF HF ltac:(rewrite HV;exact Half) ME) as [AF AE].
 rewrite HV in AE.
 destruct (l2a_clamp_error _ _ _ AF AE) as [KF KE].
 destruct (policy_transport_scale _ l2_two _ _ KF TF ltac:(rewrite TV;exact Scale) KE) as [OF OE].
 rewrite TV,(Rabs_pos_eq 2) in OE by lra.
 exact (conj OF OE).
Qed.

Theorem l2ph16_original : forall s w x b oc p c bias,
 (tq_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tq_output_budget s w x b oc p) (tq_source_chain s w x b oc p) c ->
 l2ph16_room c bias ->
 policy_finite (l2ph16_word c bias) /\
 Rabs (fp32_word_real (l2ph16_word c bias)-l2ph16_exact (tq_exact s w x b oc p) bias)<=
 l2ph16_bound c bias (tg_exact_factor (tq_terms s)*tq_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
 intros s w x b oc p c bias K WV XV WS XS Related Room.
 destruct (tq_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2ph16_tail _ _ _ _ CF Room Close).
Qed.

(** For #16 each live axis is at output 2*q+r. The aligned direct window
    uses input q+k, t=1+r-2*k, and a +0 input border. *)
Lemma l2ph16_aligned_axis : forall q r i t:Z,
 (0<=r<2)%Z -> (0<=t<3)%Z ->
 ((2*i+t-1=2*q+r)%Z <-> (0<=i-q<=r /\ t=1+r-2*(i-q))%Z).
Proof. intros;split;intros;lia. Qed.

Definition l2ph16_tap r k := ((1+r+k) mod 3)%nat.
Definition l2ph16_live r t := Nat.eqb ((t+1) mod 2) r.

Lemma l2ph16_height_sum : forall r (f:nat->R),(r<2)%nat ->
 policy_sum 3 (fun t=>if l2ph16_live r (2-t)%nat then f (2-t)%nat else 0)=
 policy_sum (S r) (fun k=>f (l2ph16_tap r k)).
Proof.
 intros [|[|r]] f R;try lia.
 - change (0+0+f 1%nat+0=0+f 1%nat);ring.
 - change (0+f 2%nat+0+f 0%nat=0+f 2%nat+f 0%nat);ring.
Qed.

Lemma l2ph16_width_sum : forall r (f:nat->R),(r<2)%nat ->
 policy_sum 3 (fun t=>if l2ph16_live r (2-t)%nat then f (2-t)%nat else 0)=
 policy_sum 2 (fun k=>if Nat.leb k r then f (l2ph16_tap r k) else 0).
Proof.
 intros [|[|r]] f R;try lia.
 - change (0+0+f 1%nat+0=0+f 1%nat+0);ring.
 - change (0+f 2%nat+0+f 0%nat=0+f 2%nat+f 0%nat);ring.
Qed.

Theorem l2ph16_aligned_terms : forall C h w (term:nat->nat->nat->R),
 (h<2)%nat -> (w<2)%nat ->
 policy_sum C (fun c=>policy_sum 3 (fun th=>if l2ph16_live h (2-th)%nat then
    policy_sum 3 (fun tw=>if l2ph16_live w (2-tw)%nat then term c (2-th)%nat (2-tw)%nat else 0)
    else 0)) =
 policy_sum (S h) (fun kh=>policy_sum 2 (fun kw=>if Nat.leb kw w then
    policy_sum C (fun c=>term c (l2ph16_tap h kh) (l2ph16_tap w kw)) else 0)).
Proof.
 intros C h w term H W.
 transitivity (policy_sum C (fun c=>policy_sum (S h) (fun kh=>policy_sum 2 (fun kw=>
   if Nat.leb kw w then term c (l2ph16_tap h kh) (l2ph16_tap w kw) else 0)))).
 - apply policy_sum_ext;intros c _.
   transitivity (policy_sum (S h) (fun kh=>policy_sum 3 (fun tw=>
     if l2ph16_live w (2-tw)%nat then term c (l2ph16_tap h kh) (2-tw)%nat else 0))).
   + exact (l2ph16_height_sum h (fun th=>policy_sum 3 (fun tw=>
       if l2ph16_live w (2-tw)%nat then term c th (2-tw)%nat else 0)) H).
   + apply policy_sum_ext;intros kh _.
     exact (l2ph16_width_sum w (fun tw=>term c (l2ph16_tap h kh) tw) W).
 - rewrite policy_sum_swap;apply policy_sum_ext;intros kh _.
   rewrite policy_sum_swap;apply policy_sum_ext;intros kw _;destruct (Nat.leb kw w);[reflexivity|].
   rewrite policy_sum_const;ring.
Qed.

Lemma l2ph16_paired_row : forall b w c C,
 (b*(2*C)+w*C+c=((b*2+w)*C+c))%nat.
Proof. intros;ring. Qed.

Theorem l2ph16_aligned_original : forall s w x b oc p c bias X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l2ph16_room c bias ->
 policy_finite (l2ph16_word c bias) /\
 Rabs (fp32_word_real (l2ph16_word c bias)-l2ph16_exact X bias)<=
 l2ph16_bound c bias (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)).
Proof.
 intros s w x b oc p c bias X K WV XV WS XS Related <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2ph16_tail _ _ _ _ CF Room Close).
Qed.

(** #2 reuses the aligned #16 layout, its phase/tap reindexing [l2ph16_aligned_terms] and the
    direct TF32 envelope. Its tail is the word chain [l2t_out2] of kernelbench_l2_tconv: + b0, + bias,
    torch.clamp(0, 1), * 2, torch.clamp(0, 1), / 2. The tail lemma carries any envelope [E] of the
    published convolution word through the clamp, scale and divide transport lemmas; the bound is
    [l2t_bound2] with that envelope. *)
Definition l2ph2_room c b0 bias :=
 policy_finite b0 /\ policy_finite bias /\
 Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c b0)+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (l2t_a2 c b0 bias)*2)<=policy_overflow /\
 Rabs (fp32_word_real (l2t_b2 c b0 bias)/2)<=policy_overflow.

Lemma l2ph2_tail : forall c b0 bias X E,
 policy_finite c -> l2ph2_room c b0 bias -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2t_out2 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out2 c b0 bias)-l2t_exact2 X (fp32_word_real b0) (fp32_word_real bias))<=
 l2t_bound2 E c b0 bias.
Proof.
 intros c b0 bias X E CF [B0 [B1 [R1 [R2 [R3 R4]]]]] Conv.
 destruct l2_two_value as [TF TV];destruct policy_one_finite as [OF OV];destruct policy_zero_finite as [ZF ZV].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [AF Add].
 destruct (policy_transport_add_word _ bias _ _ AF B1 R2 Add) as [AF2 Add2].
 destruct (l2t_low_transport 0%Z _ _ _ ZF AF2 Add2) as [LF Low];rewrite ZV in Low.
 destruct (l2t_high_transport policy_one _ _ _ OF LF Low) as [HF High];rewrite OV in High.
 destruct (policy_transport_scale _ l2_two _ _ HF TF ltac:(rewrite TV;exact R3) High) as [MF Mul].
 rewrite TV,(Rabs_pos_eq 2) in Mul by lra.
 destruct (l2t_low_transport 0%Z _ _ _ ZF MF Mul) as [LF2 Low2];rewrite ZV in Low2.
 destruct (l2t_high_transport policy_one _ _ _ OF LF2 Low2) as [HF2 High2];rewrite OV in High2.
 destruct (policy_transport_divide _ l2_two _ _ HF2 TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact R4) High2) as [DF Div].
 rewrite TV,(Rabs_pos_eq 2) in Div by lra.
 split;[exact DF|].
 unfold l2t_out2,l2t_exact2,l2t_bound2,l2t_b2,l2t_a2.
 exact Div.
Qed.

Theorem l2ph2_aligned_original : forall s w x b oc p c b0 bias X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l2ph2_room c b0 bias ->
 policy_finite (l2t_out2 c b0 bias) /\
 Rabs (fp32_word_real (l2t_out2 c b0 bias)-l2t_exact2 X (fp32_word_real b0) (fp32_word_real bias))<=
 l2t_bound2 (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)) c b0 bias.
Proof.
 intros s w x b oc p c b0 bias X K WV XV WS XS Related <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2ph2_tail _ _ _ _ _ CF Room Close).
Qed.

(** The four independent #2 phase stores publish the two-bias clamp at
    the final NCHW address. The two bias vectors are indexed by the output
    channel of the physical convolution row. *)
From Kcert.Analyses.numerics Require Import Tf32ConvPrerounded WgmmaConvNumerics WgmmaPhaseConv WgmmaPhaseWord.
From Kcert.Numerics.output Require Import WgmmaPhaseStoreRefinement.
From Kcert.Spec.target Require Import WgmmaTf32Numerics.
Local Open Scope nat_scope.

Theorem l2ph2_wgmma_interleaved_original wt x wk xn weights inputs
    (bias0 bias:nat->Z) b c oh ow batches rows log out :
  let ah:=oh mod 2 in let aw:=ow mod 2 in
  let th:=wpc_taps 3 ah 1 in let tw:=wpc_taps 3 aw 1 in
  let s:=wpc_shape 64 64 128 128 th tw in
  let row:=b*64+c in let l:=wpc_store_layout 128 3 1 1 ah aw in
  let tail:=fun idx raw=>l2t_out2 raw (bias0 ((idx/tg_out_plane s) mod 64)) (bias ((idx/tg_out_plane s) mod 64)) in
  b<batches -> c<64 -> row<rows -> oh<256 -> ow<256 ->
  tg_shape_validb s=true -> tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<128 -> iw<128 -> i<64 -> xn (((b*128+ih)*128+iw)*64+i) = x (((b*64+i)*128+ih)*128+iw)) ->
  (forall j k i, j<th -> k<tw -> i<64 ->
     wk (((c*th+j)*tw+k)*64+i) = wt (((i*64+c)*3+wpc_tap 3 ah 1 j)*3+wpc_tap 3 aw 1 k)) ->
  tp_written (64*tg_terms s) wk weights -> tp_written (batches*(tg_in_channels s*tg_plane s)) xn inputs ->
  (forall idx v, List.In (idx,v) log -> wc_published_related wgmma_tf32_documented_parameters s weights inputs rows idx v) ->
  (forall idx v, List.In (idx,v) log -> idx/tg_out_plane s=row -> l2ph2_room v (bias0 c) (bias c)) ->
  List.In (Z.of_nat ((row*256+oh)*256+ow),out) (wc_phase_log s 256 256 l tail log) ->
  exists raw, out=l2t_out2 raw (bias0 c) (bias c) /\ policy_finite out /\
    (Rabs (fp32_word_real out-l2t_exact2 (wpc_exact 64 64 128 128 3 3 1 1 wt x b c oh ow)
      (fp32_word_real (bias0 c)) (fp32_word_real (bias c))) <=
      l2t_bound2 (wpc_output_error 64 64 128 128 3 3 1 1 wt x b c oh ow) raw (bias0 c) (bias c))%R.
Proof.
  intros ah aw th tw s row l tail B C R H W SV WV XV WS XS X T WW WX Related Room Stored.
  pose proof (proj1 wpc_covers_l2) as Cover.
  assert (K:th*(tw*64)<=tg_term_limit).
  { unfold th,tw,wpc_taps,wpc_residue,tg_term_limit.
    destruct ((ah+1) mod 2) as [|[|[|[|a]]]], ((aw+1) mod 2) as [|[|[|[|u]]]];vm_compute;lia. }
  destruct (wpc_interleaved_word 64 64 128 128 3 3 1 1 1 1 wt x wk xn weights inputs b c oh ow
    batches rows log tail out ltac:(lia) ltac:(lia) ltac:(lia) C B R Cover Cover H W K SV WV XV WS XS X T WW WX Related Stored)
    as [raw [Logged [Out Phase]]].
  set (pos:=wpc_store_position 128 3 1 1 oh ow) in *. fold ah aw th tw s row in Logged,Out.
  destruct (Related _ _ Logged) as [Bound _].
  destruct (wpc_store_covers 128 128 3 3 1 1 1 1 row oh ow Cover Cover H W) as [P _]. fold ah aw in P. fold th tw pos in P.
  destruct (wpc_coversb_sound _ _ _ _ Cover oh H) as [TH _].
  destruct (wpc_coversb_sound _ _ _ _ Cover ow W) as [TW _]. fold ah th in TH. fold aw tw in TW.
  assert (Plane:tg_out_plane s=(128+th-1)*(128+tw-1)).
  { unfold tg_out_plane,s. rewrite wpc_shape_out_w,wpc_shape_out_h by lia.
    change (1*(128+th-1)*(128+tw-1)=(128+th-1)*(128+tw-1));lia. }
  assert (RR:(row*tg_out_plane s+pos)/tg_out_plane s=row) by (symmetry;apply Nat.div_unique with (r:=pos);[lia|nia]).
  assert (CC:row mod 64=c) by (symmetry;apply Nat.mod_unique with (q:=b);[lia|unfold row;nia]).
  unfold tail in Out;rewrite RR,CC in Out. subst out.
  exists raw;split;[reflexivity|].
  destruct (wpc_phase_word_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Phase) as [F E].
  apply l2ph2_tail;[exact F|eapply Room;eassumption|exact E].
Qed.

(** The sub-pixel form of #2 (#1083): two folded convolutions, one per H parity, each with the 128 channels
    [2c + b] of W parity [b] and the fold store (WgmmaConvPhaseLayout [wc_fold_store]). The tail reads the folded
    bias views [b0f] and [bf] at the folded channel; the fold-bias stage writes [b0f[c'] = b0[c'/2]] and
    [bf[c'] = bias[c'/2]] exactly. The [+0] taps of W parity 0 contribute exact zeros (WgmmaSubpixelConv
    [wsp_terms]), so the error term is the wgmma envelope at [TH*(2*64)] terms. *)
From Kcert.Analyses.numerics Require Import WgmmaSubpixelConv.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
From Kcert.Numerics.output Require Import WgmmaFoldedTma.
From Kcert.Spec.target Require Import TmaBulkStore.
Local Open Scope nat_scope.

Theorem l2ph2_wgmma_subpixel_original wt x wk xn weights inputs (bias0 bias b0f bf:nat->Z) b c oh ow batches rows log out :
  let ah:=oh mod 2 in let bw:=ow mod 2 in
  let th:=wpc_taps 3 ah 1 in
  let s:=wpc_shape 64 128 128 128 th 2 in
  let row:=b*64+c in let l:=wsp_store_layout 128 1 ah in
  let tail:=fun idx raw=>l2t_out2 raw (b0f ((idx/tg_out_plane s) mod 128)) (bf ((idx/tg_out_plane s) mod 128)) in
  b<batches -> c<64 -> 2*row+bw<rows -> oh<256 -> ow<256 ->
  tg_shape_validb s=true -> tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<128 -> iw<128 -> i<64 -> xn (((b*128+ih)*128+iw)*64+i) = x (((b*64+i)*128+ih)*128+iw)) ->
  (forall j k i, j<th -> k<2 -> i<64 ->
     wk ((((2*c+bw)*th+j)*2+k)*64+i) =
     if wsp_validb bw k then wt (((i*64+c)*3+wpc_tap 3 ah 1 j)*3+wpc_tap 3 bw 1 k) else 0%Z) ->
  (forall c', c'<128 -> b0f c'=bias0 (c'/2) /\ bf c'=bias (c'/2)) ->
  tp_written (128*tg_terms s) wk weights -> tp_written (batches*(tg_in_channels s*tg_plane s)) xn inputs ->
  (forall idx v, List.In (idx,v) log -> wc_published_related wgmma_tf32_documented_parameters s weights inputs rows idx v) ->
  (forall idx v, List.In (idx,v) log -> idx/tg_out_plane s=2*row+bw -> l2ph2_room v (bias0 c) (bias c)) ->
  List.In (Z.of_nat ((row*256+oh)*256+ow),out) (wc_store_log s (wc_fold_store 256 256 l) tail log) ->
  exists raw, out=l2t_out2 raw (bias0 c) (bias c) /\ policy_finite out /\
    (Rabs (fp32_word_real out-l2t_exact2 (wpc_exact 64 64 128 128 3 3 1 1 wt x b c oh ow)
      (fp32_word_real (bias0 c)) (fp32_word_real (bias c))) <=
      l2t_bound2 (wsp_output_error 64 64 128 128 3 1 wt x b c oh ow) raw (bias0 c) (bias c))%R.
Proof.
  intros ah bw th s row l tail B C R H W SV WV XV WS XS X T Fold WW WX Related Room Stored.
  pose proof (proj1 wpc_covers_l2) as Cover.
  assert (BW:bw<2) by (apply Nat.mod_upper_bound;lia).
  assert (K:th*(2*64)<=tg_term_limit).
  { unfold th,wpc_taps,wpc_residue,tg_term_limit.
    destruct ((ah+1) mod 2) as [|[|[|[|a]]]];vm_compute;lia. }
  destruct (wsp_folded_word 64 64 128 128 3 1 1 wt x wk xn weights inputs b c oh ow batches rows log tail out
    ltac:(lia) ltac:(lia) ltac:(lia) C B R Cover H W K SV WV XV WS XS X T WW WX Related Stored)
    as [raw [Logged [Out [F E]]]].
  fold ah bw th s row in Logged,Out.
  set (pos:=wsp_store_position 128 1 oh ow) in *.
  destruct (Related _ _ Logged) as [Bound _].
  destruct (wsp_store_covers 128 128 3 1 1 row oh ow Cover H ltac:(lia)) as [P _]. fold ah th pos in P.
  assert (Plane:tg_out_plane s=(128+th-1)*(128+2-1)).
  { destruct (wpc_coversb_sound _ _ _ _ Cover oh H) as [TH0 _]. fold ah th in TH0.
    unfold tg_out_plane,s. rewrite wpc_shape_out_w,wpc_shape_out_h by lia.
    change (1*(128+th-1)*(128+2-1)=(128+th-1)*(128+2-1));lia. }
  assert (RR:((2*row+bw)*tg_out_plane s+pos)/tg_out_plane s=2*row+bw)
    by (symmetry;apply Nat.div_unique with (r:=pos);[lia|nia]).
  assert (CC:(2*row+bw) mod 128=2*c+bw) by (symmetry;apply Nat.mod_unique with (q:=b);[lia|unfold row;nia]).
  assert (Half:(2*c+bw)/2=c) by (symmetry;apply Nat.div_unique with (r:=bw);lia).
  destruct (Fold (2*c+bw) ltac:(lia)) as [F0 F1]. rewrite Half in F0,F1.
  unfold tail in Out;change (wpc_shape 64 (2*64) 128 128 th 2) with s in Out;rewrite RR,CC,F0,F1 in Out. subst out.
  exists raw;split;[reflexivity|].
  apply l2ph2_tail;[exact F|eapply Room;[exact Logged|exact RR]|exact E].
Qed.

(** The cropped schedule publishes the same phase-store word at the packed
    NCHW address. Full batches use bulk publication. Partial batches retain
    the guarded scalar store and the preceding theorem. *)
Theorem l2ph2_wgmma_subpixel_tma_original device wt x wk xn weights inputs
    (bias0 bias b0f bf:nat->Z) b c oh ow batches active rows log raw words initial final :
  let ah:=oh mod 2 in let bw:=ow mod 2 in
  let th:=wpc_taps 3 ah 1 in let s:=wpc_shape 64 128 128 128 th 2 in
  let row:=b*64+c in let pos:=wcf_physical_position ah (oh/2) (ow/2) in
  let idx:=(2*row+bw)*tg_out_plane s+pos in
  let tail:=fun i v=>l2t_out2 v (b0f ((i/tg_out_plane s) mod 128)) (bf ((i/tg_out_plane s) mod 128)) in
  h100_tma_bulk_store_conformance device ->
  device (wcf_bulk_program batches active ah words) initial final ->
  b<active -> active<=batches -> c<64 -> 2*row+bw<rows -> oh<256 -> ow<256 ->
  tg_shape_validb s=true -> tc_words_valid wk -> tc_words_valid xn -> tc_words_small wk -> tc_words_small xn ->
  (forall ih iw i, ih<128 -> iw<128 -> i<64 -> xn (((b*128+ih)*128+iw)*64+i) = x (((b*64+i)*128+ih)*128+iw)) ->
  (forall j k i, j<th -> k<2 -> i<64 ->
     wk ((((2*c+bw)*th+j)*2+k)*64+i) =
     if wsp_validb bw k then wt (((i*64+c)*3+wpc_tap 3 ah 1 j)*3+wpc_tap 3 bw 1 k) else 0%Z) ->
  (forall c', c'<128 -> b0f c'=bias0 (c'/2) /\ bf c'=bias (c'/2)) ->
  tp_written (128*tg_terms s) wk weights -> tp_written (batches*(tg_in_channels s*tg_plane s)) xn inputs ->
  (forall i v, List.In (i,v) log -> wc_published_related wgmma_tf32_documented_parameters s weights inputs rows i v) ->
  (forall i v, List.In (i,v) log -> i/tg_out_plane s=2*row+bw -> l2ph2_room v (bias0 c) (bias c)) ->
  List.In (idx,raw) log -> words b c (oh/2) ow=tail idx raw ->
  let out:=final ((row*256+oh)*256+ow) in
  exists v, out=l2t_out2 v (bias0 c) (bias c) /\ policy_finite out /\
    (Rabs (fp32_word_real out-l2t_exact2 (wpc_exact 64 64 128 128 3 3 1 1 wt x b c oh ow)
      (fp32_word_real (bias0 c)) (fp32_word_real (bias c))) <=
      l2t_bound2 (wsp_output_error 64 64 128 128 3 1 wt x b c oh ow) v (bias0 c) (bias c))%R.
Proof.
  intros ah bw th s row pos idx tail Conforms Ran B Active C R H W SV WV XV WS XS X T Fold WW WX Related Room Logged Payload out.
  assert (AH:ah<2) by (unfold ah;apply Nat.mod_upper_bound;lia).
  assert (BW:bw<2) by (unfold bw;apply Nat.mod_upper_bound;lia).
  assert (Height:oh=2*(oh/2)+ah) by (unfold ah;apply Nat.div_mod_eq).
  assert (Width:ow=2*(ow/2)+bw) by (unfold bw;apply Nat.div_mod_eq).
  assert (Th:th=1+ah) by (unfold th;destruct ah as [|[|a]];[reflexivity|reflexivity|lia]).
  assert (Plane:tg_out_plane s=(128+th-1)*129).
  { unfold tg_out_plane,s;rewrite wpc_shape_out_w,wpc_shape_out_h by lia.
    change (1*(128+th-1)*129=(128+th-1)*129);lia. }
  assert (Inside:pos<tg_out_plane s) by (unfold pos,wcf_physical_position;rewrite Plane,Th;lia).
  assert (Index:idx/tg_out_plane s=2*row+bw /\ idx mod tg_out_plane s=pos)
    by (unfold idx;apply wpc_divmod;exact Inside).
  assert (Layout:wsp_store_layout 128 1 ah=
    {|wc_phase_pitch:=129;wc_phase_top:=Z.of_nat ah;wc_phase_left:=1;wc_phase_y:=Z.of_nat ah;wc_phase_x:=0|}).
  { destruct ah as [|[|a]];[reflexivity|reflexivity|lia]. }
  assert (Addr:wcf_final_address b c ah (oh/2) ow=(row*256+oh)*256+ow)
    by (unfold wcf_final_address,row;lia).
  pose proof (wcf_bulk_publication_refines device batches active ah words initial final Conforms AH Active Ran
    b c ah (oh/2) ow ltac:(lia) C AH ltac:(lia) W) as Published.
  rewrite Addr,(proj2 (Nat.ltb_lt b active) B),Nat.eqb_refl in Published;cbn [andb] in Published.
  fold out in Published. rewrite Payload in Published.
  apply (l2ph2_wgmma_subpixel_original wt x wk xn weights inputs bias0 bias b0f bf b c oh ow batches rows log out
    ltac:(lia) C R H W SV WV XV WS XS X T Fold WW WX Related Room).
  rewrite Published. unfold wc_store_log. apply List.in_flat_map.
  exists (idx,raw);split;[exact Logged|].
  change (List.In (Z.of_nat ((row*256+oh)*256+ow),tail idx raw)
    (match wc_store_index s (wc_fold_store 256 256 (wsp_store_layout 128 1 ah)) idx with
     | Some a => (a,tail idx raw)::nil | None => nil end)).
  unfold wc_store_index.
  destruct Index as [Row Pos];rewrite Row,Pos,Layout.
  pose proof (wcf_folded_address b c ah (oh/2) (ow/2) bw C AH ltac:(lia) ltac:(lia) BW) as Address.
  change (wc_fold_store 256 256
    {|wc_phase_pitch:=129;wc_phase_top:=Z.of_nat ah;wc_phase_left:=1;wc_phase_y:=Z.of_nat ah;wc_phase_x:=0|}
    (Z.of_nat (2*row+bw)) (Z.of_nat pos) =
    Some (Z.of_nat (wcf_final_address b c ah (oh/2) (2*(ow/2)+bw)))) in Address.
  rewrite <-Width,Addr in Address. now rewrite Address;left.
Qed.
