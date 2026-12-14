(** * The end-to-end bound of KernelBench L2 #8 against the exact real chain (#485).

    The pipeline (workload.py) computes, for image [b]:
    - stage 1 (exact FP32 conv): every conv word is the ordered FMA chain from [+0] of its [K = 216] terms in source
      order ([policy_fma_chain a b K] of the term weights [a] and inputs [b]); [policy_fma_chain_error] bounds it
      against the exact sum [policy_product_sum a b K];
    - stage 2 (pool): each lane word [l2_lane8 c b0 = div (add c b0) 2], then the max over the 8 lanes of a window
      ([l2_max_fold_word 7]: a larger operand replaces the accumulator, PyTorch's max-pool fold on non-NaN words);
    - stage 3 (partial): per channel [c] and pooled column [w], the FP32 sum from [+0] over the [jn = 7*31] pooled
      words of the column;
    - stage 4 (mean): per channel, the FP32 sum from [+0] over the [wn = 31] partials, [/ 6727], [+ bias c];
    - stage 5 (sum): the FP32 sum from [+0] over the [cn = 16] channels.

    The exact real chain is [sum_c (sum_w sum_j max_l ((conv + b0 c) / 2) / 6727 + bias c)].

    Each step is a transport lemma of PolicyTransport.v: [policy_transport_add_word], [policy_transport_divide],
    [policy_transport_max_fold] and [policy_transport_sum] (a fold of perturbed words from [+0]). Any common
    envelopes [e1] (per column, over its lanes), [e2] (per channel, over its partials) and [e3] (over the
    channels) compose into [l2_conv8_chain_error]; the certificate (experiment.py) takes the maxima.

    The premises are the library's no-overflow premises [|.| <= 2^127] and the finiteness of the caller words.
    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (experiment.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
Open Scope R_scope.

(** ** Constants and the words of the stages *)
Definition l2_n6727 : Z := 1171404800.
Lemma l2_n6727_value : policy_finite l2_n6727 /\ fp32_word_real l2_n6727=6727.
Proof.
 split;[split;[unfold floating_raw_valid,l2_n6727;cbn;lia|apply expa_constant_finite;unfold l2_n6727;lia]|].
 unfold l2_n6727;fp32_constant_value 13776896 2048.
Qed.

Definition l2_max_word (acc x:Z) : Z := if Rle_dec (fp32_word_real x) (fp32_word_real acc) then acc else x.
Fixpoint l2_max_fold_word (n:nat) (s:nat->Z) : Z :=
 match n with O=>s O | S k=>l2_max_word (l2_max_fold_word k s) (s (S k)) end.
Definition l2_lane8 (c b0:Z) : Z := policy_divide (policy_add c b0) l2_two.
Definition l2_add_fold (n:nat) (w:nat->Z) : Z := policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n.
Definition l2_mean8 (s bias:Z) : Z := policy_add (policy_divide s l2_n6727) bias.

Lemma l2_max_fold_word_real : forall n s,(forall k,(k<=n)%nat -> policy_finite (s k)) ->
 policy_finite (l2_max_fold_word n s) /\
 fp32_word_real (l2_max_fold_word n s)=policy_max_fold n (fun k=>fp32_word_real (s k)).
Proof.
 induction n as [|n IH];intros s Finite;cbn [l2_max_fold_word policy_max_fold].
 - split;[apply Finite;lia|reflexivity].
 - destruct (IH s ltac:(intros k K;apply Finite;lia)) as [F V].
   unfold l2_max_word;destruct (Rle_dec (fp32_word_real (s (S n))) (fp32_word_real (l2_max_fold_word n s))) as [L|G].
   + split;[exact F|rewrite <-V,Rmax_left;[reflexivity|exact L]].
   + split;[apply Finite;lia|rewrite <-V,Rmax_right;[reflexivity|lra]].
Qed.

(** ** Stage 1 and the lanes of stage 2 *)
Definition l2_conv_envelope8 (a b:nat->Z) (n:nat) : R :=
 ((1+fp32_u)^n-1)*policy_product_abs a b n+INR n*(1+fp32_u)^n*policy_tiny.
Definition l2_conv_room8 (a b:nat->Z) (n:nat) : Prop :=
 (1+fp32_u)^n*policy_product_abs a b n+(INR n+1)*(1+fp32_u)^n*policy_tiny<=policy_overflow.
Definition l2_lane8_envelope (a b:nat->Z) (n:nat) (b0:Z) : R :=
 let c:=policy_fma_chain a b n in
 (l2_conv_envelope8 a b n+fp32_u*Rabs (fp32_word_real c+fp32_word_real b0))/2+
 fp32_u*Rabs (fp32_word_real (policy_add c b0)/2)+policy_tiny.
Definition l2_lane8_room (a b:nat->Z) (n:nat) (b0:Z) : Prop :=
 let c:=policy_fma_chain a b n in
 l2_conv_room8 a b n /\ Rabs (fp32_word_real c+fp32_word_real b0)<=policy_overflow /\
 Rabs (fp32_word_real (policy_add c b0)/2)<=policy_overflow.

Theorem l2_lane8_error : forall (a b:nat->Z) n b0,
 (forall k,(k<n)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite b0 -> l2_lane8_room a b n b0 ->
 policy_finite (l2_lane8 (policy_fma_chain a b n) b0) /\
 Rabs (fp32_word_real (l2_lane8 (policy_fma_chain a b n) b0)-(policy_product_sum a b n+fp32_word_real b0)/2)<=
  l2_lane8_envelope a b n b0.
Proof.
 intros a b n b0 Words B0 [Room [Room1 Room2]].
 destruct l2_two_value as [TF TV].
 destruct (policy_fma_chain_error a b n Words Room) as [CF Conv].
 destruct (policy_transport_add_word _ b0 _ _ CF B0 Room1 Conv) as [AF Add].
 destruct (policy_transport_divide _ l2_two _ _ AF TF ltac:(rewrite TV;lra) ltac:(rewrite TV;exact Room2) Add)
  as [DF Divide].
 rewrite TV,(Rabs_pos_eq 2) in Divide by lra.
 split;[exact DF|unfold l2_lane8,l2_lane8_envelope,l2_conv_envelope8;cbv zeta;exact Divide].
Qed.

(** A window: the max over lanes [0..7] carries any common envelope of its lanes. *)
Theorem l2_window8_error : forall (a b:nat->nat->Z) n b0 e,
 (forall l k,(l<=7)%nat -> (k<n)%nat -> policy_finite (a l k) /\ policy_finite (b l k)) -> policy_finite b0 ->
 (forall l,(l<=7)%nat -> l2_lane8_room (a l) (b l) n b0) ->
 (forall l,(l<=7)%nat -> l2_lane8_envelope (a l) (b l) n b0<=e) ->
 policy_finite (l2_max_fold_word 7 (fun l=>l2_lane8 (policy_fma_chain (a l) (b l) n) b0)) /\
 Rabs (fp32_word_real (l2_max_fold_word 7 (fun l=>l2_lane8 (policy_fma_chain (a l) (b l) n) b0))-
   policy_max_fold 7 (fun l=>(policy_product_sum (a l) (b l) n+fp32_word_real b0)/2))<=e.
Proof.
 intros a b n b0 e Words B0 Room Common.
 assert (Lane:forall l,(l<=7)%nat -> _) by (intros l L;exact (l2_lane8_error (a l) (b l) n b0
   (fun k K=>Words l k L K) B0 (Room l L))).
 destruct (l2_max_fold_word_real 7 (fun l=>l2_lane8 (policy_fma_chain (a l) (b l) n) b0)
   ltac:(intros l L;exact (proj1 (Lane l L)))) as [F V].
 split;[exact F|rewrite V].
 apply policy_transport_max_fold;intros l L.
 pose proof (proj2 (Lane l L));pose proof (Common l L);lra.
Qed.

(** ** Stage 4: the mean and the bias *)
Theorem l2_mean8_error : forall (s bias:Z) sstar e,policy_finite s -> policy_finite bias ->
 Rabs (fp32_word_real s/6727)<=policy_overflow ->
 Rabs (fp32_word_real (policy_divide s l2_n6727)+fp32_word_real bias)<=policy_overflow ->
 Rabs (fp32_word_real s-sstar)<=e ->
 policy_finite (l2_mean8 s bias) /\
 Rabs (fp32_word_real (l2_mean8 s bias)-(sstar/6727+fp32_word_real bias))<=
  e/6727+fp32_u*Rabs (fp32_word_real s/6727)+policy_tiny+
  fp32_u*Rabs (fp32_word_real (policy_divide s l2_n6727)+fp32_word_real bias).
Proof.
 intros s bias sstar e S B Room1 Room2 E.
 destruct l2_n6727_value as [NF NV].
 destruct (policy_transport_divide s l2_n6727 sstar e S NF ltac:(rewrite NV;lra) ltac:(rewrite NV;exact Room1) E)
  as [DF Divide].
 rewrite NV,(Rabs_pos_eq 6727) in Divide by lra.
 destruct (policy_transport_add_word _ bias _ _ DF B Room2 Divide) as [AF Add].
 split;[exact AF|unfold l2_mean8;lra].
Qed.

(** ** The whole chain for one image

    [a c w j l] and [b c w j l] are the term weights and inputs of the conv output read by lane [l] of pooled word
    [j] of column [w] of channel [c]; [K] is the term count, [cn], [wn] and [jn] the channel, column and
    per-column pooled-word counts. *)
Definition l2_m8 (a b:nat->nat->nat->nat->nat->Z) (b0:nat->Z) K c w j :=
 l2_max_fold_word 7 (fun l=>l2_lane8 (policy_fma_chain (a c w j l) (b c w j l) K) (b0 c)).
Definition l2_p8 a b b0 K jn c w := l2_add_fold jn (l2_m8 a b b0 K c w).
Definition l2_s8 a b b0 K jn wn c := l2_add_fold wn (l2_p8 a b b0 K jn c).
Definition l2_a8 a b b0 (bias:nat->Z) K jn wn c := l2_mean8 (l2_s8 a b b0 K jn wn c) (bias c).
Definition l2_out8 a b b0 bias K jn wn cn := l2_add_fold cn (l2_a8 a b b0 bias K jn wn).

Definition l2_m8_exact (a b:nat->nat->nat->nat->nat->Z) (b0:nat->Z) K c w j :=
 policy_max_fold 7 (fun l=>(policy_product_sum (a c w j l) (b c w j l) K+fp32_word_real (b0 c))/2).
Definition l2_p8_exact a b b0 K jn c w := policy_sum jn (l2_m8_exact a b b0 K c w).
Definition l2_s8_exact a b b0 K jn wn c := policy_sum wn (l2_p8_exact a b b0 K jn c).
Definition l2_a8_exact a b b0 (bias:nat->Z) K jn wn c := l2_s8_exact a b b0 K jn wn c/6727+fp32_word_real (bias c).
Definition l2_out8_exact a b b0 bias K jn wn cn := policy_sum cn (l2_a8_exact a b b0 bias K jn wn).

Definition l2_fold_envelope (n:nat) (y:nat->R) (e:R) : R :=
 ((1+fp32_u)^n-1)*policy_sum n (fun j=>Rabs (y j))+INR n*(1+fp32_u)^n*e.
Definition l2_fold_room (n:nat) (y:nat->R) (e:R) : Prop :=
 (1+fp32_u)^n*policy_sum n (fun j=>Rabs (y j))+(INR n+1)*(1+fp32_u)^n*e<=policy_overflow.

Theorem l2_conv8_chain_error : forall (a b:nat->nat->nat->nat->nat->Z) (b0 bias:nat->Z) (K cn wn jn:nat)
 (e1:nat->nat->R) (e2:nat->R) (e3:R),
 (forall c w j l k,(k<K)%nat -> policy_finite (a c w j l k) /\ policy_finite (b c w j l k)) ->
 (forall c,policy_finite (b0 c) /\ policy_finite (bias c)) ->
 (forall c w j l,(l<=7)%nat -> l2_lane8_room (a c w j l) (b c w j l) K (b0 c)) ->
 (forall c w,0<=e1 c w /\ l2_fold_room jn (l2_m8_exact a b b0 K c w) (e1 c w) /\
   forall j l,(j<jn)%nat -> (l<=7)%nat -> l2_lane8_envelope (a c w j l) (b c w j l) K (b0 c)<=e1 c w) ->
 (forall c,0<=e2 c /\ l2_fold_room wn (l2_p8_exact a b b0 K jn c) (e2 c) /\
   forall w,(w<wn)%nat -> l2_fold_envelope jn (l2_m8_exact a b b0 K c w) (e1 c w)<=e2 c) ->
 (forall c,Rabs (fp32_word_real (l2_s8 a b b0 K jn wn c)/6727)<=policy_overflow /\
   Rabs (fp32_word_real (policy_divide (l2_s8 a b b0 K jn wn c) l2_n6727)+fp32_word_real (bias c))<=policy_overflow) ->
 0<=e3 -> l2_fold_room cn (l2_a8_exact a b b0 bias K jn wn) e3 ->
 (forall c,(c<cn)%nat ->
   l2_fold_envelope wn (l2_p8_exact a b b0 K jn c) (e2 c)/6727+
   fp32_u*Rabs (fp32_word_real (l2_s8 a b b0 K jn wn c)/6727)+policy_tiny+
   fp32_u*Rabs (fp32_word_real (policy_divide (l2_s8 a b b0 K jn wn c) l2_n6727)+fp32_word_real (bias c))<=e3) ->
 policy_finite (l2_out8 a b b0 bias K jn wn cn) /\
 Rabs (fp32_word_real (l2_out8 a b b0 bias K jn wn cn)-l2_out8_exact a b b0 bias K jn wn cn)<=
  l2_fold_envelope cn (l2_a8_exact a b b0 bias K jn wn) e3.
Proof.
 intros a b b0 bias K cn wn jn e1 e2 e3 Words Params Lanes E1 E2 Room4 E3pos E3room E3.
 (* stage 2 *)
 assert (M:forall c w j,(j<jn)%nat -> policy_finite (l2_m8 a b b0 K c w j) /\
   Rabs (fp32_word_real (l2_m8 a b b0 K c w j)-l2_m8_exact a b b0 K c w j)<=e1 c w).
 { intros c w j J.
   exact (l2_window8_error (a c w j) (b c w j) K (b0 c) (e1 c w) (fun l k _ Kk=>Words c w j l k Kk)
     (proj1 (Params c)) (fun l L=>Lanes c w j l L) (fun l L=>proj2 (proj2 (E1 c w)) j l J L)). }
 (* stage 3 *)
 assert (P:forall c w,policy_finite (l2_p8 a b b0 K jn c w) /\
   Rabs (fp32_word_real (l2_p8 a b b0 K jn c w)-l2_p8_exact a b b0 K jn c w)<=
    l2_fold_envelope jn (l2_m8_exact a b b0 K c w) (e1 c w)).
 { intros c w;destruct (E1 c w) as [Pos [Room _]].
   exact (policy_transport_sum (l2_m8 a b b0 K c w) (l2_m8_exact a b b0 K c w) (e1 c w) jn Pos
     (fun j J=>proj1 (M c w j J)) (fun j J=>proj2 (M c w j J)) Room). }
 (* stage 4 *)
 assert (S:forall c,policy_finite (l2_s8 a b b0 K jn wn c) /\
   Rabs (fp32_word_real (l2_s8 a b b0 K jn wn c)-l2_s8_exact a b b0 K jn wn c)<=
    l2_fold_envelope wn (l2_p8_exact a b b0 K jn c) (e2 c)).
 { intros c;destruct (E2 c) as [Pos [Room Common]].
   apply (policy_transport_sum (l2_p8 a b b0 K jn c) (l2_p8_exact a b b0 K jn c) (e2 c) wn Pos
     (fun w _=>proj1 (P c w)));[|exact Room].
   intros w W;pose proof (proj2 (P c w));pose proof (Common w W);lra. }
 assert (A:forall c,policy_finite (l2_a8 a b b0 bias K jn wn c) /\
   Rabs (fp32_word_real (l2_a8 a b b0 bias K jn wn c)-l2_a8_exact a b b0 bias K jn wn c)<=
    l2_fold_envelope wn (l2_p8_exact a b b0 K jn c) (e2 c)/6727+
    fp32_u*Rabs (fp32_word_real (l2_s8 a b b0 K jn wn c)/6727)+policy_tiny+
    fp32_u*Rabs (fp32_word_real (policy_divide (l2_s8 a b b0 K jn wn c) l2_n6727)+fp32_word_real (bias c))).
 { intros c;destruct (Room4 c) as [R1 R2].
   exact (l2_mean8_error (l2_s8 a b b0 K jn wn c) (bias c) (l2_s8_exact a b b0 K jn wn c) _ (proj1 (S c))
     (proj2 (Params c)) R1 R2 (proj2 (S c))). }
 (* stage 5 *)
 apply (policy_transport_sum (l2_a8 a b b0 bias K jn wn) (l2_a8_exact a b b0 bias K jn wn) e3 cn E3pos
   (fun c _=>proj1 (A c)));[|exact E3room].
 intros c C;pose proof (proj2 (A c));pose proof (E3 c C);lra.
Qed.
