(** * Phase, layout and end-to-end identities of the #100 row-run phase pipeline (#541).

    #100 is ConvTranspose3d with kernel 3, stride 2 and padding 1. On each axis the Model scatters input
    [i] at tap [t] to output [2*i+t-1] ([l2ph_transposed_axis]). An output [2*q+r] (phase [r < 2]) is hit
    exactly by the inputs [q+k], [k <= r], at tap [l2ph16_tap r k = (1+r+k) mod 3] ([l2r100_axis]). So the
    eight phases are valid unit-stride convolutions without zero slots ([l2r100_phase_terms]):
    - the depth window is packed as channels: packed channel [j*C+c] of the image of output depth [q] is input
      channel [c] of plane [q+j] ([l2r100_packed_plane], [l2r100_packed_channels]);
    - height and width are the row-run's own window [(1+rh) x (1+rw)];
    - the weight word of phase [(rd, rh, rw)] at window [(kh, kw)] and packed channel [j*C+c] is the Model's
      tap [(l2ph16_tap rd j, l2ph16_tap rh kh, l2ph16_tap rw kw)] ([l2r100_weight_tap]);
    - the final gather reads output [(b, c, 2*qd+rd, 2*qh+rh, 2*qw+rw)] from row [(b*Dr+qd)*OC+c] and
      position [qh*Wr+qw] of the phase workspace ([l2r100_gather_index]).

    The equality of the exact sums also applies to the absolute product masses. The composition
    [l2r100_original] takes the resulting exact-contraction equality, the direct TF32 envelope
    [tg_published_exact] and the #100 word chain [l2t_out100] of ChainPolicy.v; the tail
    [l2r100_tail] carries any envelope through the bias add, torch.clamp(min=-1) and the division by 2. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding PolicyOperations PolicyTransport
 PolicySums.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaOutput.
From Kcert.Analyses.tf32conv Require Import Tf32ConvDischarge.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics Tf32ConvExact.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_tconv Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_phase_activations Require Import ChainPolicy.
Open Scope R_scope.

(** ** Phases of one axis *)
Lemma l2r100_tap : forall r k,(r<2)%nat -> (k<=r)%nat -> (l2ph16_tap r k+2*k=1+r)%nat.
Proof.
 intros [|[|r]] [|[|k]] R K;try lia;reflexivity.
Qed.

(** Output [2*q+r] receives input [q+k] at the tap [l2ph16_tap r k], and only those terms. *)
Lemma l2r100_axis : forall q r i t:nat,
 (r<2)%nat -> (t<3)%nat ->
 ((2*i+t=2*q+r+1)%nat <-> (q<=i /\ i-q<=r /\ t=l2ph16_tap r (i-q))%nat).
Proof.
 intros q r i t R T;split.
 - intros E;assert (q<=i /\ i-q<=r)%nat as [Q K] by lia;split;[exact Q|split;[exact K|]].
   pose proof (l2r100_tap r (i-q) R K);lia.
 - intros [Q [K ->]];pose proof (l2r100_tap r (i-q) R K);lia.
Qed.

(** The weight stage spells the tap as [(k + (1+r)) mod 3]. *)
Lemma l2r100_weight_tap : forall r k,((k+(1+r)) mod 3=l2ph16_tap r k)%nat.
Proof. intros r k;unfold l2ph16_tap;f_equal;lia. Qed.

(** ** The exact sums *)
Theorem l2r100_phase_terms : forall C rd rh rw (term:nat->nat->nat->nat->R),
 (rd<2)%nat -> (rh<2)%nat -> (rw<2)%nat ->
 policy_sum C (fun c=>policy_sum 3 (fun td=>if l2ph16_live rd (2-td)%nat then
   policy_sum 3 (fun th=>if l2ph16_live rh (2-th)%nat then
     policy_sum 3 (fun tw=>if l2ph16_live rw (2-tw)%nat then term c (2-td)%nat (2-th)%nat (2-tw)%nat else 0)
   else 0) else 0)) =
 policy_sum (S rh) (fun kh=>policy_sum (S rw) (fun kw=>policy_sum (S rd) (fun j=>policy_sum C (fun c=>
   term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw))))).
Proof.
 intros C rd rh rw term D H W.
 transitivity (policy_sum C (fun c=>policy_sum (S rd) (fun j=>policy_sum (S rh) (fun kh=>policy_sum (S rw) (fun kw=>
   term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))))).
 - apply policy_sum_ext;intros c _.
   transitivity (policy_sum (S rd) (fun j=>policy_sum 3 (fun th=>if l2ph16_live rh (2-th)%nat then
     policy_sum 3 (fun tw=>if l2ph16_live rw (2-tw)%nat then term c (l2ph16_tap rd j) (2-th)%nat (2-tw)%nat else 0)
     else 0))).
   + exact (l2ph16_height_sum rd (fun td=>policy_sum 3 (fun th=>if l2ph16_live rh (2-th)%nat then
       policy_sum 3 (fun tw=>if l2ph16_live rw (2-tw)%nat then term c td (2-th)%nat (2-tw)%nat else 0) else 0)) D).
   + apply policy_sum_ext;intros j _.
     transitivity (policy_sum (S rh) (fun kh=>policy_sum 3 (fun tw=>if l2ph16_live rw (2-tw)%nat then
       term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (2-tw)%nat else 0))).
     * exact (l2ph16_height_sum rh (fun th=>policy_sum 3 (fun tw=>if l2ph16_live rw (2-tw)%nat then
         term c (l2ph16_tap rd j) th (2-tw)%nat else 0)) H).
     * apply policy_sum_ext;intros kh _.
       exact (l2ph16_height_sum rw (fun tw=>term c (l2ph16_tap rd j) (l2ph16_tap rh kh) tw) W).
 - transitivity (policy_sum (S rd) (fun j=>policy_sum C (fun c=>policy_sum (S rh) (fun kh=>policy_sum (S rw) (fun kw=>
     term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))))).
   { exact (policy_sum_swap C (S rd) (fun c j=>policy_sum (S rh) (fun kh=>policy_sum (S rw) (fun kw=>
       term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw))))). }
   transitivity (policy_sum (S rd) (fun j=>policy_sum (S rh) (fun kh=>policy_sum C (fun c=>policy_sum (S rw) (fun kw=>
     term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))))).
   { apply policy_sum_ext;intros j _.
     exact (policy_sum_swap C (S rh) (fun c kh=>policy_sum (S rw) (fun kw=>
       term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))). }
   transitivity (policy_sum (S rh) (fun kh=>policy_sum (S rd) (fun j=>policy_sum C (fun c=>policy_sum (S rw) (fun kw=>
     term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))))).
   { exact (policy_sum_swap (S rd) (S rh) (fun j kh=>policy_sum C (fun c=>policy_sum (S rw) (fun kw=>
       term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw))))). }
   apply policy_sum_ext;intros kh _.
   transitivity (policy_sum (S rd) (fun j=>policy_sum (S rw) (fun kw=>policy_sum C (fun c=>
     term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw))))).
   { apply policy_sum_ext;intros j _.
     exact (policy_sum_swap C (S rw) (fun c kw=>term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw))). }
   exact (policy_sum_swap (S rd) (S rw) (fun j kw=>policy_sum C (fun c=>
     term c (l2ph16_tap rd j) (l2ph16_tap rh kh) (l2ph16_tap rw kw)))).
Qed.

(** Quotient and remainder of a row-major index. *)
Lemma l2r100_divmod : forall a r n,(r<n)%nat -> ((a*n+r)/n=a /\ (a*n+r) mod n=r)%nat.
Proof.
 intros a r n R;split.
 - rewrite Nat.div_add_l by lia;rewrite Nat.div_small by lia;lia.
 - rewrite Nat.add_comm,Nat.mod_add by lia;apply Nat.mod_small;lia.
Qed.

(** Packed channel [j*C+c] of the depth-packed image is channel [c] of window plane [j]. *)
Lemma l2r100_packed_channels : forall J C (f:nat->nat->R),
 policy_sum (J*C) (fun i=>f (i/C) (i mod C))%nat=policy_sum J (fun j=>policy_sum C (fun c=>f j c)).
Proof.
 intros J C f;rewrite policy_sum_split;apply policy_sum_ext;intros j _;apply policy_sum_ext;intros c Cc.
 destruct (l2r100_divmod j c C Cc) as [D M];rewrite D,M;reflexivity.
Qed.

(** ** Layout addresses *)
(** The pack stage decomposes its flat index into (batch, odd depth q, pixel, window plane j, channel c) and
    reads plane [(q+j) mod D] of the transposed input, which is [q+j]. *)
Lemma l2r100_packed_plane : forall D q j,(q<D-1)%nat -> (j<2)%nat -> ((q+j) mod D=q+j)%nat.
Proof. intros D q j Q J;apply Nat.mod_small;lia. Qed.

Lemma l2r100_pack_index : forall b q p j c Q P C,
 (q<Q)%nat -> (p<P)%nat -> (j<2)%nat -> (c<C)%nat ->
 let i:=(((b*Q+q)*P+p)*(2*C)+(j*C+c))%nat in
 (i mod (2*C)=j*C+c /\ (i/(2*C)) mod P=p /\ (i/(2*C))/P=b*Q+q /\
  (j*C+c)/C=j /\ (j*C+c) mod C=c)%nat.
Proof.
 intros b q p j c Q P C Qq Pp J Cc i;subst i.
 destruct (l2r100_divmod ((b*Q+q)*P+p) (j*C+c) (2*C) ltac:(nia)) as [D1 M1].
 destruct (l2r100_divmod (b*Q+q) p P Pp) as [D2 M2].
 destruct (l2r100_divmod j c C Cc) as [D3 M3].
 rewrite M1,D1,M2,D2,D3,M3;repeat split;reflexivity.
Qed.

(** The gather reads output [(b, c, 2*q+r, ...)] of axis phase [r] at [q]. *)
Lemma l2r100_axis_split : forall q r,(r<2)%nat -> ((2*q+r) mod 2=r /\ (2*q+r)/2=q)%nat.
Proof.
 intros q r R;rewrite (Nat.mul_comm 2 q);destruct (l2r100_divmod q r 2 R) as [D M];split;assumption.
Qed.

Lemma l2r100_gather_index : forall b qd c qh qw Dr OC Hr Wr,
 (qd<Dr)%nat -> (c<OC)%nat -> (qh<Hr)%nat -> (qw<Wr)%nat ->
 let a:=(((b*Dr+qd)*OC+c)*(Hr*Wr)+(qh*Wr+qw))%nat in
 (a/(Hr*Wr)=(b*Dr+qd)*OC+c /\ a mod (Hr*Wr)=qh*Wr+qw /\
  (a/(Hr*Wr)) mod OC=c /\ (a/(Hr*Wr))/OC=b*Dr+qd)%nat.
Proof.
 intros b qd c qh qw Dr OC Hr Wr D C H W a;subst a.
 destruct (l2r100_divmod ((b*Dr+qd)*OC+c) (qh*Wr+qw) (Hr*Wr) ltac:(nia)) as [D1 M1].
 destruct (l2r100_divmod (b*Dr+qd) c OC C) as [D2 M2].
 rewrite D1,M1,D2,M2;repeat split;reflexivity.
Qed.

(** ** The #100 tail and the end-to-end bound *)
Definition l2r100_bound (E:R) (c b0:Z) : R :=
 (E+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0))/2+fp32_u*Rabs (fp32_word_real (l2t_v100 c b0)/2)+policy_tiny.
Definition l2r100_room (c b0:Z) : Prop :=
 policy_finite b0 /\ Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow /\
 Rabs (fp32_word_real (l2t_v100 c b0)/2)<=policy_overflow.

Lemma l2r100_tail : forall c b0 X E,
 policy_finite c -> l2r100_room c b0 -> Rabs (fp32_word_real c-X)<=E ->
 policy_finite (l2t_out100 c b0) /\
 Rabs (fp32_word_real (l2t_out100 c b0)-Rmax (X+fp32_word_real b0) (-1)/2)<=l2r100_bound E c b0.
Proof.
 intros c b0 X E CF [B0 [R1 R2]] Conv.
 destruct l2_two_value as [TF TV];destruct l2t_m1_value as [MF MV].
 destruct (policy_transport_add_word c b0 _ _ CF B0 R1 Conv) as [AF Add].
 destruct (l2t_low_transport l2t_m1 _ _ _ MF AF Add) as [LF Low];rewrite MV in Low.
 destruct (policy_transport_divide _ l2_two _ _ LF TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact R2) Low) as [DF Div].
 rewrite TV,(Rabs_pos_eq 2) in Div by lra.
 split;[exact DF|exact Div].
Qed.

Theorem l2r100_original : forall s w x b oc p c b0 X,
 (tg_terms s<=4096)%nat -> tc_words_valid w -> tc_words_valid x -> tc_words_small w -> tc_words_small x ->
 tc_output_related (tg_output_budget s w x b oc p) (tg_source_chain s w x b oc p) c ->
 tg_exact s w x b oc p=X -> l2r100_room c b0 ->
 policy_finite (l2t_out100 c b0) /\
 Rabs (fp32_word_real (l2t_out100 c b0)-Rmax (X+fp32_word_real b0) (-1)/2)<=
 l2r100_bound (tg_exact_factor (tg_terms s)*tg_magnitude s w x b oc p+bpow radix2 (-60)) c b0.
Proof.
 intros s w x b oc p c b0 X K WV XV WS XS Related <- Room.
 destruct (tg_published_exact _ _ _ _ _ _ _ K WV XV WS XS Related) as [CF Close].
 exact (l2r100_tail _ _ _ _ CF Room Close).
Qed.
