(** * End-to-end bounds of the KernelBench L2 conv + channel-softmax chains #6, #89 and #13 (#498).

    The pipelines (bench/problems/kernelbench_l2_6, _89, _13) compute a softmax over the channels at each position
    with [kernelbench_l2_common.reductions.channel_softmax]: for the channel words [v k] ([k < n]) of a position,
    - the exact maximum word [m] ([policy_row_max], checked at every position by the experiments);
    - the terms [exp_approx (fl (v k - m))] ([policy_shifted_exp], the declared [fp32-exp-approx/v1]);
    - their FP32 sum from [+0] in channel order ([l2c_sum], a [policy_add_fold]);
    - the softmax word [fl (t i / S)] ([l2c_softmax_word]).

    (a) [l2c_softmax_own]: [|o i - softmax v i| <= alpha softmax v i + beta] ([policy_softmax_computed] of #489,
    with the sequential sum's [policy_add_fold_error] weakened to [l2s_gamma 1 n]; the side conditions are the
    #489 ones, [l2s_side n 1 n R], discharged at [n = 16, 64] and [R = 64] by [l2s_side_original]).
    (b) [l2c_softmax_error]: with exact channel values [x] within [d] of the words, the softmax word is within
    [(e^(2d) - 1) softmax v i + alpha softmax v i + beta] of [softmax x i] ([policy_softmax_relative_perturbation]).

    The chains, each for one output against the Model's exact real chain:
    - #6 ([l2c6_chain_error]): the conv-plus-bias words ([policy_fma_chain_error], [policy_transport_add_word]),
      the channel softmax, then the Model's two [MaxPool3d(2)] ([policy_transport_max_fold] twice);
    - #89 ([l2c89_chain_error]): the conv-plus-bias words of the 8 lanes of each pooled word and their max
      ([MaxPool3d(2)]), the channel softmax, [- subtract c] ([l2_transport_subtract_word]), the swish
      [sigmoid t * t] ([l2_sigmoid_transport] of #485, [policy_transport_multiply]), then the max over the
      channels;
    - #13 ([l2c13_chain_error]): the conv words over computed input words within [Ea] of exact inputs
      ([l2c_conv_input_error]), [/ 32], [+ conv_bias c], [+ bias c], the channel softmax, the stable tanh of #485
      ([l2_tanh_word_error], [policy_tanh_lipschitz]) and [* 2]. For #13 the conv is the depth mean of the
      stride-1 transposed convolution written as a convolution over the three depth sums of each input channel:
      DepthMeanPolicy proves this real regrouping, including the boundaries and spatial weight reversal;
      [l2c13_exact_model] connects it to this flattened word-chain reference.

    As for #441, #483 and #489, the link between each stage source and its word function is checked bitwise at
    every original-shape output; it is not proved from the source text. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations PolicySoftmax
 PolicySoftmaxWords.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_gelu_gemm Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_82 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_softmax_conv Require Import DepthMeanPolicy.
Open Scope R_scope.

(** ** (a) The computed channel softmax at one position *)
Definition l2c_sum (v:nat->Z) (m:Z) (n:nat) : Z := policy_add_fold (fun k=>policy_shifted_exp (v k) m) n.
Definition l2c_softmax_word (v:nat->Z) (m:Z) (n i:nat) : Z :=
 policy_divide (policy_shifted_exp (v i) m) (l2c_sum v m n).
Definition l2c_alpha (n:nat) (rg:R) : R :=
 policy_softmax_alpha (policy_term_low rg) (policy_term_high rg) (l2s_gamma 1 n) policy_exp_floor n.
Definition l2c_own (n:nat) (rg:R) (v:nat->Z) (i:nat) : R :=
 l2c_alpha n rg*policy_softmax n (policy_row_values v) i+policy_softmax_beta policy_exp_floor.
Definition l2c_carry (n:nat) (rg:R) (v:nat->Z) (d:R) (i:nat) : R :=
 (exp (2*d)-1)*policy_softmax n (policy_row_values v) i+l2c_own n rg v i.

Lemma l2c_sum_close : forall n v m Rg,l2s_side n 1 n Rg -> policy_row_max n v m Rg ->
 policy_finite (l2c_sum v m n) /\ policy_row_sum_close n v m (l2c_sum v m n) (l2s_gamma 1 n).
Proof.
 intros n v m Rg Side Row.
 pose proof Side as [N [_ [R0 [Small [G [D [Ch [High Room]]]]]]]].
 destruct (policy_row_facts n v m Rg Row Small) as [_ [_ [_ Terms]]].
 destruct Row as [_ [_ Rows]].
 pose proof policy_constants_positive as [U _].
 assert (TB:forall j,(j<n)%nat -> policy_finite (policy_shifted_exp (v j) m) /\ 0<=policy_row_terms v m j<=2).
 { intros j Jj.
   destruct (Terms j Jj) as [TF [T0 [_ Ti]]].
   destruct (Rows j Jj) as [_ [Order _]].
   assert (A1:exp (policy_row_values v j-fp32_word_real m)<=1).
   { rewrite <-exp_0;apply policy_exp_monotone;unfold policy_row_values;lra. }
   assert (0<=exp (policy_row_values v j-fp32_word_real m)) by (left;apply exp_pos).
   pose proof (policy_term_bounds_nonneg Rg R0 Small) as [_ H0].
   assert ((1+policy_term_high Rg)*exp (policy_row_values v j-fp32_word_real m)<=2*1) by (apply Rmult_le_compat;lra).
   split;[exact TF|split;lra]. }
 set (t:=policy_row_terms v m).
 assert (TS:policy_sum n t<=INR n*2) by (apply policy_sum_bounded;intros j J;apply (TB j J)).
 assert (T0:0<=policy_sum n t) by (apply policy_sum_nonneg;intros j J;apply (TB j J)).
 assert (Pn:(1+fp32_u)^n<=(1+fp32_u)^(1+n)) by (apply policy_pow_monotone;lia||lra).
 pose proof (policy_pow_ge_one fp32_u n ltac:(lra)) as P1.
 replace (1*n)%nat with n in Room by lia.
 destruct (policy_add_fold_error (fun k=>policy_shifted_exp (v k) m) t t 0 0 n ltac:(lra) ltac:(lra)) as [F E].
 - intros j J;apply (TB j J).
 - intros j J;rewrite Rabs_pos_eq;[lra|apply (TB j J)].
 - intros j J;unfold t,policy_row_terms;rewrite Rminus_diag,Rabs_R0;lra.
 - rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r.
   assert ((1+fp32_u)^n*policy_sum n t<=(1+fp32_u)^(1+n)*(2*INR n)) by (apply Rmult_le_compat;lra).
   lra.
 - split;[exact F|].
   unfold policy_row_sum_close,l2c_sum,policy_add_fold,l2s_gamma;fold t.
   rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r in E.
   assert (((1+fp32_u)^n-1)*policy_sum n t<=((1+fp32_u)^(1+n)-1)*policy_sum n t) by (apply Rmult_le_compat_r;lra).
   lra.
Qed.

Theorem l2c_softmax_own : forall n v m Rg i,l2s_side n 1 n Rg -> policy_row_max n v m Rg -> (i<n)%nat ->
 policy_finite (l2c_softmax_word v m n i) /\
 Rabs (fp32_word_real (l2c_softmax_word v m n i)-policy_softmax n (policy_row_values v) i)<=l2c_own n Rg v i.
Proof.
 intros n v m Rg i Side Row I.
 destruct (l2c_sum_close n v m Rg Side Row) as [SF Close].
 destruct Side as [N [_ [_ [Small [G [D [_ [High _]]]]]]]].
 exact (policy_softmax_computed n v m Rg _ _ i I Row Small G D High SF Close).
Qed.

(** ** (b) Against exact channel values within [d] of the words *)
Theorem l2c_softmax_error : forall n v m Rg (x:nat->R) d i,l2s_side n 1 n Rg -> policy_row_max n v m Rg -> (i<n)%nat ->
 0<=d -> (forall k,(k<n)%nat -> Rabs (fp32_word_real (v k)-x k)<=d) ->
 policy_finite (l2c_softmax_word v m n i) /\
 Rabs (fp32_word_real (l2c_softmax_word v m n i)-policy_softmax n x i)<=l2c_carry n Rg v d i.
Proof.
 intros n v m Rg x d i Side Row I D Close.
 destruct (l2c_softmax_own n v m Rg i Side Row I) as [F Own].
 assert (N:(0<n)%nat) by lia.
 pose proof (policy_softmax_relative_perturbation n (policy_row_values v) x d i N I D Close) as P.
 split;[exact F|unfold l2c_carry].
 pose proof (policy_abs_sub_triangle (fp32_word_real (l2c_softmax_word v m n i))
   (policy_softmax n (policy_row_values v) i) (policy_softmax n x i));lra.
Qed.

Corollary l2c_side16 : l2s_side 16 1 16 64.
Proof.
 apply l2s_side_original;[apply Nat.ltb_lt|idtac|apply Nat.leb_le|apply Nat.leb_le];vm_compute;reflexivity.
Qed.
Corollary l2c_side64 : l2s_side 64 1 64 64.
Proof.
 apply l2s_side_original;[apply Nat.ltb_lt|idtac|apply Nat.leb_le|apply Nat.leb_le];vm_compute;reflexivity.
Qed.

(** ** The conv-plus-bias word *)
Definition l2c_conv_word (a b:nat->Z) K (cb:Z) : Z := policy_add (policy_fma_chain a b K) cb.
Definition l2c_conv_exact (a b:nat->Z) K (cb:Z) : R := policy_product_sum a b K+fp32_word_real cb.
Definition l2c_conv_envelope (a b:nat->Z) K (cb:Z) : R :=
 l2_conv_envelope8 a b K+fp32_u*Rabs (fp32_word_real (policy_fma_chain a b K)+fp32_word_real cb).
Definition l2c_conv_room (a b:nat->Z) K (cb:Z) : Prop :=
 l2_conv_room8 a b K /\ Rabs (fp32_word_real (policy_fma_chain a b K)+fp32_word_real cb)<=policy_overflow.

Lemma l2c_conv_error : forall a b K cb,(forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) ->
 policy_finite cb -> l2c_conv_room a b K cb ->
 policy_finite (l2c_conv_word a b K cb) /\
 Rabs (fp32_word_real (l2c_conv_word a b K cb)-l2c_conv_exact a b K cb)<=l2c_conv_envelope a b K cb.
Proof.
 intros a b K cb Words CB [Room Room2].
 destruct (policy_fma_chain_error a b K Words Room) as [F E].
 destruct (policy_transport_add_word _ cb _ _ F CB Room2 E) as [VF V].
 split;[exact VF|unfold l2c_conv_word,l2c_conv_exact,l2c_conv_envelope,l2_conv_envelope8;exact V].
Qed.

Lemma l2c_envelope_nonneg : forall w x e,Rabs (w-x)<=e -> 0<=e.
Proof. intros w x e H;pose proof (Rabs_pos (w-x));lra. Qed.

(** ** #6: [maxpool2 (maxpool2 (softmax_c (conv x + cb)))]

    [a p c] and [b p c] are the input and weight words of the conv word of channel [c] at position [p];
    [pos i j] is the position read by lane [j] of the first pool's window [i] of the second pool's output. *)
Definition l2c6_v (a b:nat->nat->nat->Z) K (cb:nat->Z) (p:nat) : nat->Z := fun c=>l2c_conv_word (a p c) (b p c) K (cb c).
Definition l2c6_x (a b:nat->nat->nat->Z) K (cb:nat->Z) (p:nat) : nat->R := fun c=>l2c_conv_exact (a p c) (b p c) K (cb c).
Definition l2c6_d (a b:nat->nat->nat->Z) K (cb:nat->Z) (p:nat) : R :=
 policy_max_fold 15 (fun c=>l2c_conv_envelope (a p c) (b p c) K (cb c)).
Definition l2c6_out a b K cb (m:nat->Z) (pos:nat->nat->nat) c : Z :=
 l2_max_fold_word 7 (fun i=>l2_max_fold_word 7 (fun j=>l2c_softmax_word (l2c6_v a b K cb (pos i j)) (m (pos i j)) 16 c)).
Definition l2c6_exact a b K cb (pos:nat->nat->nat) c : R :=
 policy_max_fold 7 (fun i=>policy_max_fold 7 (fun j=>policy_softmax 16 (l2c6_x a b K cb (pos i j)) c)).

Lemma l2c_channel_close : forall (a b:nat->nat->Z) K (cb:nat->Z) n,
 (forall c k,(k<K)%nat -> policy_finite (a c k) /\ policy_finite (b c k)) -> (forall c,policy_finite (cb c)) ->
 (forall c,(c<S n)%nat -> l2c_conv_room (a c) (b c) K (cb c)) ->
 0<=policy_max_fold n (fun c=>l2c_conv_envelope (a c) (b c) K (cb c)) /\
 forall c,(c<S n)%nat -> policy_finite (l2c_conv_word (a c) (b c) K (cb c)) /\
  Rabs (fp32_word_real (l2c_conv_word (a c) (b c) K (cb c))-l2c_conv_exact (a c) (b c) K (cb c))<=
   policy_max_fold n (fun c=>l2c_conv_envelope (a c) (b c) K (cb c)).
Proof.
 intros a b K cb n Words CB Room.
 assert (Each:forall c,(c<S n)%nat -> _) by (intros c C;exact (l2c_conv_error (a c) (b c) K (cb c) (Words c) (CB c) (Room c C))).
 split.
 - destruct (Each 0%nat ltac:(lia)) as [_ E0].
   pose proof (policy_max_fold_upper n (fun c=>l2c_conv_envelope (a c) (b c) K (cb c)) 0 ltac:(lia)) as U0.
   pose proof (l2c_envelope_nonneg _ _ _ E0);cbv beta in U0;lra.
 - intros c C;destruct (Each c C) as [F E];split;[exact F|].
   pose proof (policy_max_fold_upper n (fun c=>l2c_conv_envelope (a c) (b c) K (cb c)) c ltac:(lia));cbv beta in *;lra.
Qed.

Theorem l2c6_chain_error : forall (a b:nat->nat->nat->Z) K (cb m:nat->Z) (pos:nat->nat->nat) c Rg e,
 l2s_side 16 1 16 Rg -> (c<16)%nat ->
 (forall p cc k,(k<K)%nat -> policy_finite (a p cc k) /\ policy_finite (b p cc k)) -> (forall cc,policy_finite (cb cc)) ->
 (forall p cc,(cc<16)%nat -> l2c_conv_room (a p cc) (b p cc) K (cb cc)) ->
 (forall p,policy_row_max 16 (l2c6_v a b K cb p) (m p) Rg) ->
 (forall i j,(i<=7)%nat -> (j<=7)%nat -> l2c_carry 16 Rg (l2c6_v a b K cb (pos i j)) (l2c6_d a b K cb (pos i j)) c<=e) ->
 policy_finite (l2c6_out a b K cb m pos c) /\
 Rabs (fp32_word_real (l2c6_out a b K cb m pos c)-l2c6_exact a b K cb pos c)<=e.
Proof.
 intros a b K cb m pos c Rg e Side C Words CB Room Rows Common.
 assert (Lane:forall p,policy_finite (l2c_softmax_word (l2c6_v a b K cb p) (m p) 16 c) /\
   Rabs (fp32_word_real (l2c_softmax_word (l2c6_v a b K cb p) (m p) 16 c)-policy_softmax 16 (l2c6_x a b K cb p) c)<=
   l2c_carry 16 Rg (l2c6_v a b K cb p) (l2c6_d a b K cb p) c).
 { intros p.
   destruct (l2c_channel_close (a p) (b p) K cb 15 (Words p) CB (Room p)) as [D0 Close].
   assert (D:0<=l2c6_d a b K cb p) by exact D0.
   assert (E:forall k,(k<16)%nat -> Rabs (fp32_word_real (l2c6_v a b K cb p k)-l2c6_x a b K cb p k)<=l2c6_d a b K cb p)
    by (intros k Kk;exact (proj2 (Close k Kk))).
   exact (l2c_softmax_error 16 (l2c6_v a b K cb p) (m p) Rg (l2c6_x a b K cb p) (l2c6_d a b K cb p) c Side (Rows p) C D E). }
 set (s:=fun p=>l2c_softmax_word (l2c6_v a b K cb p) (m p) 16 c) in *.
 assert (Inner:forall i,(i<=7)%nat -> policy_finite (l2_max_fold_word 7 (fun j=>s (pos i j))) /\
   Rabs (fp32_word_real (l2_max_fold_word 7 (fun j=>s (pos i j)))-
     policy_max_fold 7 (fun j=>policy_softmax 16 (l2c6_x a b K cb (pos i j)) c))<=e).
 { intros i I.
   destruct (l2_max_fold_word_real 7 (fun j=>s (pos i j)) (fun j _=>proj1 (Lane (pos i j)))) as [F V].
   split;[exact F|rewrite V].
   apply policy_transport_max_fold;intros j J.
   exact (Rle_trans _ _ _ (proj2 (Lane (pos i j))) (Common i j I J)). }
 destruct (l2_max_fold_word_real 7 (fun i=>l2_max_fold_word 7 (fun j=>s (pos i j))) (fun i I=>proj1 (Inner i I))) as [F V].
 assert (Out:l2c6_out a b K cb m pos c=l2_max_fold_word 7 (fun i=>l2_max_fold_word 7 (fun j=>s (pos i j))))
  by reflexivity.
 rewrite Out;split;[exact F|unfold l2c6_exact;rewrite V].
 apply policy_transport_max_fold;intros i I;exact (proj2 (Inner i I)).
Qed.

Corollary l2c6_original : forall (a b:nat->nat->nat->Z) (cb m:nat->Z) (pos:nat->nat->nat) c e,(c<16)%nat ->
 (forall p cc k,(k<81)%nat -> policy_finite (a p cc k) /\ policy_finite (b p cc k)) -> (forall cc,policy_finite (cb cc)) ->
 (forall p cc,(cc<16)%nat -> l2c_conv_room (a p cc) (b p cc) 81 (cb cc)) ->
 (forall p,policy_row_max 16 (l2c6_v a b 81 cb p) (m p) 64) ->
 (forall i j,(i<=7)%nat -> (j<=7)%nat -> l2c_carry 16 64 (l2c6_v a b 81 cb (pos i j)) (l2c6_d a b 81 cb (pos i j)) c<=e) ->
 Rabs (fp32_word_real (l2c6_out a b 81 cb m pos c)-l2c6_exact a b 81 cb pos c)<=e.
Proof.
 intros a b cb m pos c e C Words CB Room Rows Common.
 exact (proj2 (l2c6_chain_error a b 81 cb m pos c 64 e l2c_side16 C Words CB Room Rows Common)).
Qed.

(** ** #89: [max_c swish (softmax_c (maxpool2 (conv x + cb)) - subtract c)]

    [a p c l] and [b p c l] are the terms of the conv word of channel [c] read by lane [l < 8] of the pooled word at
    position [p]. The swish is the source's [sigmoid t * t] with the stable sigmoid word of #485. *)
Definition l2c89_pool (a b:nat->nat->nat->nat->Z) K (cb:nat->Z) (p:nat) : nat->Z :=
 fun c=>l2_max_fold_word 7 (fun l=>l2c_conv_word (a p c l) (b p c l) K (cb c)).
Definition l2c89_x (a b:nat->nat->nat->nat->Z) K (cb:nat->Z) (p:nat) : nat->R :=
 fun c=>policy_max_fold 7 (fun l=>l2c_conv_exact (a p c l) (b p c l) K (cb c)).
Definition l2c89_lane_envelope (a b:nat->nat->nat->nat->Z) K (cb:nat->Z) p c : R :=
 policy_max_fold 7 (fun l=>l2c_conv_envelope (a p c l) (b p c l) K (cb c)).
Definition l2c89_d a b K cb p : R := policy_max_fold 15 (l2c89_lane_envelope a b K cb p).
Definition l2c89_s a b K cb (m:nat->Z) p c : Z := l2c_softmax_word (l2c89_pool a b K cb p) (m p) 16 c.
Definition l2c89_t a b K cb m (sub:nat->Z) p c : Z := policy_subtract (l2c89_s a b K cb m p c) (sub c).
Definition l2c89_w a b K cb m sub p c : Z :=
 let t:=l2c89_t a b K cb m sub p c in policy_multiply (l2_sigmoid_word t) t.
Definition l2c89_out a b K cb m sub p : Z := l2_max_fold_word 15 (l2c89_w a b K cb m sub p).
Definition l2c89_exact a b K cb (sub:nat->Z) p : R :=
 policy_max_fold 15 (fun c=>let t:=policy_softmax 16 (l2c89_x a b K cb p) c-fp32_word_real (sub c) in policy_sigmoid t*t).
(** The bound of channel [c]: the softmax carry [S], then the subtraction, the sigmoid and the product. *)
Definition l2c89_bound a b K cb m sub (rg:R) p c : R :=
 let S:=l2c_carry 16 rg (l2c89_pool a b K cb p) (l2c89_d a b K cb p) c in
 let s:=fp32_word_real (l2c89_s a b K cb m p c) in
 let t:=l2c89_t a b K cb m sub p c in
 let et:=S+fp32_u*Rabs (s-fp32_word_real (sub c)) in
 let es:=et/4+l2_sigmoid_own in
 Rabs (fp32_word_real (l2_sigmoid_word t))*et+Rabs (fp32_word_real t)*es+es*et+
 fp32_u*Rabs (fp32_word_real (l2_sigmoid_word t)*fp32_word_real t)+policy_tiny.

Theorem l2c89_chain_error : forall (a b:nat->nat->nat->nat->Z) K (cb m sub:nat->Z) p Rg e,
 l2s_side 16 1 16 Rg ->
 (forall c l k,(k<K)%nat -> policy_finite (a p c l k) /\ policy_finite (b p c l k)) ->
 (forall c,policy_finite (cb c) /\ policy_finite (sub c)) ->
 (forall c l,(c<16)%nat -> (l<=7)%nat -> l2c_conv_room (a p c l) (b p c l) K (cb c)) ->
 policy_row_max 16 (l2c89_pool a b K cb p) (m p) Rg ->
 (forall c,(c<16)%nat ->
   Rabs (fp32_word_real (l2c89_s a b K cb m p c)-fp32_word_real (sub c))<=policy_overflow /\
   Rabs (fp32_word_real (l2c89_t a b K cb m sub p c))<=policy_overflow /\
   Rabs (fp32_word_real (l2_sigmoid_word (l2c89_t a b K cb m sub p c))*fp32_word_real (l2c89_t a b K cb m sub p c))<=
    policy_overflow) ->
 (forall c,(c<=15)%nat -> l2c89_bound a b K cb m sub Rg p c<=e) ->
 policy_finite (l2c89_out a b K cb m sub p) /\
 Rabs (fp32_word_real (l2c89_out a b K cb m sub p)-l2c89_exact a b K cb sub p)<=e.
Proof.
 intros a b K cb m sub p Rg e Side Words Params Room Row Room2 Common.
 (* the pooled words: each within its lane envelope of the exact pool *)
 assert (Pool:forall c,(c<16)%nat -> policy_finite (l2c89_pool a b K cb p c) /\
   Rabs (fp32_word_real (l2c89_pool a b K cb p c)-l2c89_x a b K cb p c)<=l2c89_lane_envelope a b K cb p c /\
   0<=l2c89_lane_envelope a b K cb p c).
 { intros c C.
   destruct (l2c_channel_close (a p c) (b p c) K (fun _=>cb c) 7 (Words c) (fun _=>proj1 (Params c))
     (fun l L=>Room c l C ltac:(lia))) as [D0 Close].
   destruct (l2_max_fold_word_real 7 (fun l=>l2c_conv_word (a p c l) (b p c l) K (cb c))
     (fun l L=>proj1 (Close l ltac:(lia)))) as [F V].
   split;[exact F|split;[|exact D0]].
   unfold l2c89_pool,l2c89_x,l2c89_lane_envelope;rewrite V.
   apply policy_transport_max_fold;intros l L;exact (proj2 (Close l ltac:(lia))). }
 assert (D0:0<=l2c89_d a b K cb p).
 { pose proof (policy_max_fold_upper 15 (l2c89_lane_envelope a b K cb p) 0 ltac:(lia)).
   pose proof (proj2 (proj2 (Pool 0%nat ltac:(lia))));unfold l2c89_d;lra. }
 assert (Chan:forall c,(c<16)%nat -> policy_finite (l2c89_w a b K cb m sub p c) /\
   Rabs (fp32_word_real (l2c89_w a b K cb m sub p c)-
     (let t:=policy_softmax 16 (l2c89_x a b K cb p) c-fp32_word_real (sub c) in policy_sigmoid t*t))<=
   l2c89_bound a b K cb m sub Rg p c).
 { intros c C.
   destruct (l2c_softmax_error 16 (l2c89_pool a b K cb p) (m p) Rg (l2c89_x a b K cb p) (l2c89_d a b K cb p) c Side Row C D0)
     as [SF S].
   { intros k Kk;destruct (Pool k Kk) as [_ [E _]].
     pose proof (policy_max_fold_upper 15 (l2c89_lane_envelope a b K cb p) k ltac:(lia));unfold l2c89_d;lra. }
   destruct (Room2 c C) as [R1 [R2 R3]].
   destruct (l2_transport_subtract_word _ (sub c) _ _ SF (proj2 (Params c)) R1 S) as [TF T].
   fold (l2c89_s a b K cb m p c) in TF,T|-*.
   fold (l2c89_t a b K cb m sub p c) in TF,T|-*.
   destruct (l2_sigmoid_transport _ _ _ TF R2 T) as [GF G].
   destruct (policy_transport_multiply _ _ _ _ _ _ GF TF R3 G T) as [WF W].
   split;[exact WF|unfold l2c89_w,l2c89_bound;cbv zeta;exact W]. }
 destruct (l2_max_fold_word_real 15 (l2c89_w a b K cb m sub p) (fun c C=>proj1 (Chan c ltac:(lia)))) as [F V].
 split;[exact F|unfold l2c89_out,l2c89_exact;rewrite V].
 apply policy_transport_max_fold;intros c C.
 pose proof (proj2 (Chan c ltac:(lia)));pose proof (Common c C);cbv zeta in *;lra.
Qed.

Corollary l2c89_original : forall (a b:nat->nat->nat->nat->Z) (cb m sub:nat->Z) p e,
 (forall c l k,(k<81)%nat -> policy_finite (a p c l k) /\ policy_finite (b p c l k)) ->
 (forall c,policy_finite (cb c) /\ policy_finite (sub c)) ->
 (forall c l,(c<16)%nat -> (l<=7)%nat -> l2c_conv_room (a p c l) (b p c l) 81 (cb c)) ->
 policy_row_max 16 (l2c89_pool a b 81 cb p) (m p) 64 ->
 (forall c,(c<16)%nat ->
   Rabs (fp32_word_real (l2c89_s a b 81 cb m p c)-fp32_word_real (sub c))<=policy_overflow /\
   Rabs (fp32_word_real (l2c89_t a b 81 cb m sub p c))<=policy_overflow /\
   Rabs (fp32_word_real (l2_sigmoid_word (l2c89_t a b 81 cb m sub p c))*fp32_word_real (l2c89_t a b 81 cb m sub p c))<=
    policy_overflow) ->
 (forall c,(c<=15)%nat -> l2c89_bound a b 81 cb m sub 64 p c<=e) ->
 Rabs (fp32_word_real (l2c89_out a b 81 cb m sub p)-l2c89_exact a b 81 cb sub p)<=e.
Proof.
 intros;eapply l2c89_chain_error;eauto;exact l2c_side16.
Qed.

(** ** #13: [tanh (softmax_c (Y / 32 + conv_bias + bias)) * 2]

    [a p c] are the conv's input words at position [p] for channel [c] (the computed depth sums, within [Ea p c k]
    of the exact depth sums [A p c k] of the caller words) and [b p c] its weight words. *)
Definition l2c_n32 : Z := 1107296256.
Lemma l2c_n32_value : policy_finite l2c_n32 /\ fp32_word_real l2c_n32=32.
Proof.
 split;[split;[unfold floating_raw_valid,l2c_n32;cbn;lia|apply expa_constant_finite;unfold l2c_n32;lia]|].
 unfold l2c_n32;fp32_constant_value 8388608 262144.
Qed.

Definition l2c_exact_products (A:nat->R) (b:nat->Z) K : R := policy_sum K (fun k=>A k*fp32_word_real (b k)).
Definition l2c_input_envelope (Ea:nat->R) (b:nat->Z) K : R := policy_sum K (fun k=>Ea k*Rabs (fp32_word_real (b k))).

(** The conv word over perturbed input words. *)
Lemma l2c_conv_input_error : forall (a b:nat->Z) (A Ea:nat->R) K,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> l2_conv_room8 a b K ->
 (forall k,(k<K)%nat -> Rabs (fp32_word_real (a k)-A k)<=Ea k) ->
 policy_finite (policy_fma_chain a b K) /\
 Rabs (fp32_word_real (policy_fma_chain a b K)-l2c_exact_products A b K)<=l2_conv_envelope8 a b K+l2c_input_envelope Ea b K.
Proof.
 intros a b A Ea K Words Room Close.
 destruct (policy_fma_chain_error a b K Words Room) as [F E].
 split;[exact F|].
 assert (In:Rabs (policy_product_sum a b K-l2c_exact_products A b K)<=l2c_input_envelope Ea b K).
 { unfold policy_product_sum,l2c_exact_products,l2c_input_envelope.
   rewrite <-policy_softmax_sum_minus;apply policy_sum_abs_le;intros k Kk.
   replace (fp32_word_real (a k)*fp32_word_real (b k)-A k*fp32_word_real (b k)) with
    ((fp32_word_real (a k)-A k)*fp32_word_real (b k)) by ring.
   rewrite Rabs_mult;apply Rmult_le_compat_r;[apply Rabs_pos|exact (Close k Kk)]. }
 pose proof (policy_abs_sub_triangle (fp32_word_real (policy_fma_chain a b K)) (policy_product_sum a b K)
   (l2c_exact_products A b K));unfold l2_conv_envelope8 in *;lra.
Qed.

Definition l2c13_y (a b:nat->nat->nat->Z) K p c : Z := policy_fma_chain (a p c) (b p c) K.
Definition l2c13_v (a b:nat->nat->nat->Z) K (cb bias:nat->Z) (p:nat) : nat->Z :=
 fun c=>policy_add (policy_add (policy_divide (l2c13_y a b K p c) l2c_n32) (cb c)) (bias c).
Definition l2c13_x (A:nat->nat->nat->R) (b:nat->nat->nat->Z) K (cb bias:nat->Z) (p:nat) : nat->R :=
 fun c=>l2c_exact_products (A p c) (b p c) K/32+fp32_word_real (cb c)+fp32_word_real (bias c).
Definition l2c13_envelope (a b:nat->nat->nat->Z) (Ea:nat->nat->nat->R) K (cb bias:nat->Z) p c : R :=
 let y:=fp32_word_real (l2c13_y a b K p c) in
 let q:=policy_divide (l2c13_y a b K p c) l2c_n32 in
 ((l2_conv_envelope8 (a p c) (b p c) K+l2c_input_envelope (Ea p c) (b p c) K)/32+fp32_u*Rabs (y/32)+policy_tiny+
  fp32_u*Rabs (fp32_word_real q+fp32_word_real (cb c)))+
 fp32_u*Rabs (fp32_word_real (policy_add q (cb c))+fp32_word_real (bias c)).
Definition l2c13_d a b Ea K cb bias p : R := policy_max_fold 63 (l2c13_envelope a b Ea K cb bias p).
Definition l2c13_s a b K cb bias (m:nat->Z) p c : Z := l2c_softmax_word (l2c13_v a b K cb bias p) (m p) 64 c.
Definition l2c13_out a b K cb bias m p c : Z := policy_multiply (l2_tanh_word (l2c13_s a b K cb bias m p c)) l2_two.
Definition l2c13_exact A b K cb bias p c : R := tanh (policy_softmax 64 (l2c13_x A b K cb bias p) c)*2.
Definition l2c13_bound a b Ea K cb bias m (rg:R) p c : R :=
 let s:=l2c13_s a b K cb bias m p c in let h:=l2_tanh_word s in
 2*(l2c_carry 64 rg (l2c13_v a b K cb bias p) (l2c13_d a b Ea K cb bias p) c+l2_tanh_own (fp32_word_real s))+
 fp32_u*Rabs (fp32_word_real h*2)+policy_tiny.

Theorem l2c13_chain_error : forall (a b:nat->nat->nat->Z) (A Ea:nat->nat->nat->R) K (cb bias m:nat->Z) p c Rg,
 l2s_side 64 1 64 Rg -> (c<64)%nat ->
 (forall cc k,(k<K)%nat -> policy_finite (a p cc k) /\ policy_finite (b p cc k)) ->
 (forall cc,policy_finite (cb cc) /\ policy_finite (bias cc)) ->
 (forall cc,(cc<64)%nat -> l2_conv_room8 (a p cc) (b p cc) K /\
   (forall k,(k<K)%nat -> Rabs (fp32_word_real (a p cc k)-A p cc k)<=Ea p cc k) /\
   let q:=policy_divide (l2c13_y a b K p cc) l2c_n32 in
   Rabs (fp32_word_real (l2c13_y a b K p cc)/32)<=policy_overflow /\
   Rabs (fp32_word_real q+fp32_word_real (cb cc))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add q (cb cc))+fp32_word_real (bias cc))<=policy_overflow) ->
 policy_row_max 64 (l2c13_v a b K cb bias p) (m p) Rg ->
 Rabs (fp32_word_real (l2c13_s a b K cb bias m p c))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_tanh_word (l2c13_s a b K cb bias m p c))*2)<=policy_overflow ->
 policy_finite (l2c13_out a b K cb bias m p c) /\
 Rabs (fp32_word_real (l2c13_out a b K cb bias m p c)-l2c13_exact A b K cb bias p c)<=l2c13_bound a b Ea K cb bias m Rg p c.
Proof.
 intros a b A Ea K cb bias m p c Rg Side C Words Params Room Row Big Room2.
 destruct l2c_n32_value as [NF NV].
 destruct l2_two_value as [TF TV].
 assert (V:forall cc,(cc<64)%nat -> policy_finite (l2c13_v a b K cb bias p cc) /\
   Rabs (fp32_word_real (l2c13_v a b K cb bias p cc)-l2c13_x A b K cb bias p cc)<=l2c13_envelope a b Ea K cb bias p cc).
 { intros cc CC.
   destruct (Room cc CC) as [R8 [Close [R1 [R2 R3]]]].
   destruct (l2c_conv_input_error (a p cc) (b p cc) (A p cc) (Ea p cc) K (Words cc) R8 Close) as [YF Y].
   destruct (policy_transport_divide _ l2c_n32 _ _ YF NF ltac:(rewrite NV;lra) ltac:(rewrite NV;exact R1) Y) as [QF Q].
   rewrite NV,(Rabs_pos_eq 32) in Q by lra.
   destruct (policy_transport_add_word _ (cb cc) _ _ QF (proj1 (Params cc)) R2 Q) as [BF B].
   destruct (policy_transport_add_word _ (bias cc) _ _ BF (proj2 (Params cc)) R3 B) as [VF VE].
   split;[exact VF|unfold l2c13_v,l2c13_x,l2c13_envelope,l2c13_y in *;cbv zeta;exact VE]. }
 assert (D0:0<=l2c13_d a b Ea K cb bias p).
 { pose proof (policy_max_fold_upper 63 (l2c13_envelope a b Ea K cb bias p) 0 ltac:(lia)).
   pose proof (l2c_envelope_nonneg _ _ _ (proj2 (V 0%nat ltac:(lia))));unfold l2c13_d;lra. }
 destruct (l2c_softmax_error 64 (l2c13_v a b K cb bias p) (m p) Rg (l2c13_x A b K cb bias p) (l2c13_d a b Ea K cb bias p) c
   Side Row C D0) as [SF S].
 { intros k Kk;pose proof (proj2 (V k Kk)).
   pose proof (policy_max_fold_upper 63 (l2c13_envelope a b Ea K cb bias p) k ltac:(lia));unfold l2c13_d;lra. }
 fold (l2c13_s a b K cb bias m p c) in SF,S.
 destruct (l2_tanh_word_error _ SF Big) as [HF H].
 pose proof (policy_activation_transport tanh 1 _ _ _ _ _ ltac:(lra) policy_tanh_lipschitz S H) as Ht.
 destruct (policy_transport_scale _ l2_two _ _ HF TF ltac:(rewrite TV;exact Room2) Ht) as [OF O].
 rewrite TV,(Rabs_pos_eq 2) in O by lra.
 split;[exact OF|unfold l2c13_out,l2c13_exact,l2c13_bound;cbv zeta;lra].
Qed.

Corollary l2c13_original : forall (a b:nat->nat->nat->Z) (A Ea:nat->nat->nat->R) (cb bias m:nat->Z) p c,(c<64)%nat ->
 (forall cc k,(k<432)%nat -> policy_finite (a p cc k) /\ policy_finite (b p cc k)) ->
 (forall cc,policy_finite (cb cc) /\ policy_finite (bias cc)) ->
 (forall cc,(cc<64)%nat -> l2_conv_room8 (a p cc) (b p cc) 432 /\
   (forall k,(k<432)%nat -> Rabs (fp32_word_real (a p cc k)-A p cc k)<=Ea p cc k) /\
   let q:=policy_divide (l2c13_y a b 432 p cc) l2c_n32 in
   Rabs (fp32_word_real (l2c13_y a b 432 p cc)/32)<=policy_overflow /\
   Rabs (fp32_word_real q+fp32_word_real (cb cc))<=policy_overflow /\
   Rabs (fp32_word_real (policy_add q (cb cc))+fp32_word_real (bias cc))<=policy_overflow) ->
 policy_row_max 64 (l2c13_v a b 432 cb bias p) (m p) 64 ->
 Rabs (fp32_word_real (l2c13_s a b 432 cb bias m p c))<=bpow radix2 60 ->
 Rabs (fp32_word_real (l2_tanh_word (l2c13_s a b 432 cb bias m p c))*2)<=policy_overflow ->
 Rabs (fp32_word_real (l2c13_out a b 432 cb bias m p c)-l2c13_exact A b 432 cb bias p c)<=
  l2c13_bound a b Ea 432 cb bias m 64 p c.
Proof.
 intros a b A Ea cb bias m p c C Words Params Room Row Big Room2.
 exact (proj2 (l2c13_chain_error a b A Ea 432 cb bias m p c 64 l2c_side64 C Words Params Room Row Big Room2)).
Qed.

(** ** #13's input words: the depth sums

    [T] is the FP32 sum from [+0] of the [32] depth words [x d] of an input column; the three planes are
    [P1 = T] and [P0 = fl (T - x 0)], [P2 = fl (T - x 31)], against the exact sums over depths [1..31], [0..31] and
    [0..30]. *)
Definition l2c_total (x:nat->Z) : Z := policy_add_fold x 32.
Definition l2c_total_envelope (x:nat->Z) : R :=
 ((1+fp32_u)^32-1)*policy_sum 32 (fun d=>Rabs (fp32_word_real (x d))).
Theorem l2c_total_error : forall x,(forall d,(d<32)%nat -> policy_finite (x d)) ->
 (1+fp32_u)^32*policy_sum 32 (fun d=>Rabs (fp32_word_real (x d)))<=policy_overflow ->
 policy_finite (l2c_total x) /\
 Rabs (fp32_word_real (l2c_total x)-policy_sum 32 (fun d=>fp32_word_real (x d)))<=l2c_total_envelope x.
Proof.
 intros x Words Room.
 destruct (policy_add_fold_error x (fun d=>fp32_word_real (x d)) (fun d=>Rabs (fp32_word_real (x d))) 0 0 32
   ltac:(lra) ltac:(lra) Words) as [F E].
 - intros;lra.
 - intros;rewrite Rminus_diag,Rabs_R0;lra.
 - rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r;exact Room.
 - split;[exact F|].
   rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r in E;exact E.
Qed.

Theorem l2c_edge_error : forall x e,(forall d,(d<32)%nat -> policy_finite (x d)) ->
 (1+fp32_u)^32*policy_sum 32 (fun d=>Rabs (fp32_word_real (x d)))<=policy_overflow ->
 (e=0 \/ e=31)%nat ->
 Rabs (fp32_word_real (l2c_total x)-fp32_word_real (x e))<=policy_overflow ->
 policy_finite (policy_subtract (l2c_total x) (x e)) /\
 Rabs (fp32_word_real (policy_subtract (l2c_total x) (x e))-
   (policy_sum 32 (fun d=>fp32_word_real (x d))-fp32_word_real (x e)))<=
  l2c_total_envelope x+fp32_u*Rabs (fp32_word_real (l2c_total x)-fp32_word_real (x e)).
Proof.
 intros x e Words Room E Room2.
 destruct (l2c_total_error x Words Room) as [F T].
 exact (l2_transport_subtract_word _ (x e) _ _ F (Words e ltac:(lia)) Room2 T).
Qed.

(** ** The flattened #13 exact reference is the original real Model.
    [x] is one batch, [weight c] its transposed-convolution weights for output
    channel c.  The bindings spell the actual plane and weight-gather indices;
    the experiment checks those stage functions against every caller word. *)
Definition l2c13_model_binding (A:nat->nat->nat->R) (b:nat->nat->nat->Z)
 (x:nat->nat->nat->nat->R) (weight:nat->nat->nat->nat->nat->R) p ph pw : Prop :=
 forall cc i kd a c,(cc<64)%nat -> (i<16)%nat -> (kd<3)%nat -> (a<3)%nat -> (c<3)%nat ->
 A p cc (i*27+kd*9+a*3+c)%nat=
  d13_pad 128 (ph+a) (fun h=>d13_pad 128 (pw+c) (fun w=>d13_plane 32 kd (fun d=>x i d h w))) /\
 fp32_word_real (b p cc (i*27+kd*9+a*3+c)%nat)=weight cc i kd (2-a)%nat (2-c)%nat.

Definition l2c13_model_logits x weight (cb bias:nat->Z) ph pw : nat->R := fun cc=>
 policy_sum 32 (fun pd=>d13_convolution 32 128 128 16 x (weight cc)
   (fp32_word_real (cb cc)) pd ph pw)/32+fp32_word_real (bias cc).
Definition l2c13_model_exact x weight cb bias ph pw c : R :=
 tanh (policy_softmax 64 (l2c13_model_logits x weight cb bias ph pw) c)*2.

Lemma l2c13_model_logit : forall A b x weight cb bias p ph pw cc,(cc<64)%nat ->
 l2c13_model_binding A b x weight p ph pw ->
 l2c13_x A b 432 cb bias p cc=l2c13_model_logits x weight cb bias ph pw cc.
Proof.
 intros A b x weight cb bias p ph pw cc C Binding.
 assert (E:l2c_exact_products (A p cc) (b p cc) 432=d13_prepared 32 128 128 16 x (weight cc) ph pw).
 { unfold l2c_exact_products;apply (d13_prepared_products 32 128 128 16 x (weight cc) ph pw
     (A p cc) (fun k=>fp32_word_real (b p cc k))).
   - intros i kd a c I Kd Aa Cc;exact (proj1 (Binding cc i kd a c C I Kd Aa Cc)).
   - intros i kd a c I Kd Aa Cc;exact (proj2 (Binding cc i kd a c C I Kd Aa Cc)). }
 unfold l2c13_x,l2c13_model_logits;rewrite E.
 pose proof (d13_model_identity 32 128 128 16 x (weight cc) (fp32_word_real (cb cc)) ph pw ltac:(lia)) as Identity.
 replace (INR 32) with 32 in Identity by (cbn;ring).
 rewrite Identity;ring.
Qed.

Lemma l2c_softmax_ext : forall n x y i,(i<n)%nat ->
 (forall c,(c<n)%nat -> x c=y c) -> policy_softmax n x i=policy_softmax n y i.
Proof.
 intros n x y i I Same;unfold policy_softmax;rewrite (Same i I).
 f_equal;unfold policy_exp_sum;apply policy_sum_ext;intros c C;rewrite (Same c C);reflexivity.
Qed.

Theorem l2c13_exact_model : forall A b x weight cb bias p ph pw c,(c<64)%nat ->
 l2c13_model_binding A b x weight p ph pw ->
 l2c13_exact A b 432 cb bias p c=l2c13_model_exact x weight cb bias ph pw c.
Proof.
 intros A b x weight cb bias p ph pw c C Binding;unfold l2c13_exact,l2c13_model_exact.
 f_equal;f_equal;apply l2c_softmax_ext;[exact C|].
 intros cc CC;apply l2c13_model_logit;assumption.
Qed.
