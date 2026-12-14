(** * End-to-end bounds of the KernelBench L2 sigmoid GEMM chains #56, #59 and #70 against the exact real chains (#485).

    The pipelines (bench/problems/kernelbench_l2_gemm, problems [p56], [p59], [p70]) compute, at output [(i, j)]:
    - the exact ordered FP32 GEMM word [c = policy_fma_chain a b K] of the row [a] of [x] and the row [b] of [W]
      (the [contraction.ordered_fp32_tiles] source, one FMA per increasing [k] from [+0]), bounded against the exact
      [policy_product_sum a b K] by [policy_fma_chain_error];
    - [v = add c bias_j] ([policy_transport_add_word]);
    - the stable sigmoid word [l2_sigmoid_word v] (kernelbench_l2_65/ChainPolicy.v: within [2.3e-6] of the real
      sigmoid of its input word, carried with [policy_sigmoid_lipschitz]);
    - #70: [add (mul s 2) v] (the sum of two perturbed words, [policy_transport_add]);
    - #59: [mul (mul v s) 2] (the product of two perturbed words, [policy_transport_multiply], then
      [policy_transport_scale]);
    - #56: per row, the two-level FP32 sum from [+0] of the sigmoid words (the packet partials, then the row), by
      [policy_transport_sum] twice.

    The premises are the library's no-overflow premises [|.| <= 2^127] and the finiteness of the caller words.
    The words the stage sources compute are these word functions: this is checked bitwise at every original-shape
    output (kernelbench_l2_gemm/run.py), not proved from the source text (as for #1, #31 and the SDPA chain, #441). *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingExpApproxBound PolicySums PolicyOperations PolicyChains PolicyTransport PolicyActivations.
From Kcert.Policies.kernelbench_l2_conv_epilogue Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_8 Require Import ChainPolicy.
From Kcert.Policies.kernelbench_l2_65 Require Import ChainPolicy.
Open Scope R_scope.

(** ** The biased GEMM word *)
Definition l2_linear (a b:nat->Z) K (bias:Z) : Z := policy_add (policy_fma_chain a b K) bias.
Definition l2_linear_exact (a b:nat->Z) K (bias:Z) : R := policy_product_sum a b K+fp32_word_real bias.
Definition l2_linear_envelope (a b:nat->Z) K (bias:Z) : R :=
 l2_conv_envelope8 a b K+fp32_u*Rabs (fp32_word_real (policy_fma_chain a b K)+fp32_word_real bias).
Definition l2_linear_room (a b:nat->Z) K (bias:Z) : Prop :=
 l2_conv_room8 a b K /\ Rabs (fp32_word_real (policy_fma_chain a b K)+fp32_word_real bias)<=policy_overflow /\
 Rabs (fp32_word_real (l2_linear a b K bias))<=policy_overflow.

Lemma l2_linear_error : forall a b K bias,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite bias -> l2_linear_room a b K bias ->
 policy_finite (l2_linear a b K bias) /\
 Rabs (fp32_word_real (l2_linear a b K bias)-l2_linear_exact a b K bias)<=l2_linear_envelope a b K bias.
Proof.
 intros a b K bias Words B [Room [R1 _]].
 destruct (policy_fma_chain_error a b K Words Room) as [CF Conv].
 exact (policy_transport_add_word _ bias _ _ CF B R1 Conv).
Qed.

(** The sigmoid of the biased GEMM word. *)
Definition l2_sig_envelope a b K bias : R := l2_linear_envelope a b K bias/4+l2_sigmoid_own.
Lemma l2_linear_sigmoid_error : forall a b K bias,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite bias -> l2_linear_room a b K bias ->
 policy_finite (l2_sigmoid_word (l2_linear a b K bias)) /\
 Rabs (fp32_word_real (l2_sigmoid_word (l2_linear a b K bias))-policy_sigmoid (l2_linear_exact a b K bias))<=
  l2_sig_envelope a b K bias.
Proof.
 intros a b K bias Words B Room.
 destruct (l2_linear_error a b K bias Words B Room) as [F E].
 exact (l2_sigmoid_transport _ _ _ F (proj2 (proj2 Room)) E).
Qed.

(** ** #70: sigmoid(v) * 2 + v *)
Definition l2_out70 a b K bias : Z :=
 policy_add (policy_multiply (l2_sigmoid_word (l2_linear a b K bias)) l2_two) (l2_linear a b K bias).
Definition l2_out70_envelope a b K bias : R :=
 let s:=l2_sigmoid_word (l2_linear a b K bias) in
 2*l2_sig_envelope a b K bias+fp32_u*Rabs (fp32_word_real s*2)+policy_tiny+l2_linear_envelope a b K bias+
 fp32_u*Rabs (fp32_word_real (policy_multiply s l2_two)+fp32_word_real (l2_linear a b K bias)).

Theorem l2_gemm70_error : forall a b K bias,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite bias -> l2_linear_room a b K bias ->
 Rabs (fp32_word_real (l2_sigmoid_word (l2_linear a b K bias))*2)<=policy_overflow ->
 Rabs (fp32_word_real (policy_multiply (l2_sigmoid_word (l2_linear a b K bias)) l2_two)+
   fp32_word_real (l2_linear a b K bias))<=policy_overflow ->
 policy_finite (l2_out70 a b K bias) /\
 Rabs (fp32_word_real (l2_out70 a b K bias)-
   (policy_sigmoid (l2_linear_exact a b K bias)*2+l2_linear_exact a b K bias))<=l2_out70_envelope a b K bias.
Proof.
 intros a b K bias Words B Room R2 R3.
 destruct l2_two_value as [TF TV].
 destruct (l2_linear_error a b K bias Words B Room) as [VF V].
 destruct (l2_linear_sigmoid_error a b K bias Words B Room) as [SF S].
 destruct (policy_transport_scale _ l2_two _ _ SF TF ltac:(rewrite TV;exact R2) S) as [MF M].
 rewrite TV,(Rabs_pos_eq 2) in M by lra.
 destruct (policy_transport_add _ _ _ _ _ _ MF VF R3 M V) as [OF O].
 split;[exact OF|unfold l2_out70,l2_out70_envelope;cbv zeta;lra].
Qed.

(** ** #59: (v * sigmoid(v)) * 2 *)
Definition l2_out59 a b K bias : Z :=
 policy_multiply (policy_multiply (l2_linear a b K bias) (l2_sigmoid_word (l2_linear a b K bias))) l2_two.
Definition l2_product59_envelope a b K bias : R :=
 let v:=l2_linear a b K bias in let s:=l2_sigmoid_word v in
 Rabs (fp32_word_real v)*l2_sig_envelope a b K bias+Rabs (fp32_word_real s)*l2_linear_envelope a b K bias+
 l2_linear_envelope a b K bias*l2_sig_envelope a b K bias+fp32_u*Rabs (fp32_word_real v*fp32_word_real s)+policy_tiny.
Definition l2_out59_envelope a b K bias : R :=
 let v:=l2_linear a b K bias in let s:=l2_sigmoid_word v in
 2*l2_product59_envelope a b K bias+fp32_u*Rabs (fp32_word_real (policy_multiply v s)*2)+policy_tiny.

Theorem l2_gemm59_error : forall a b K bias,
 (forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)) -> policy_finite bias -> l2_linear_room a b K bias ->
 Rabs (fp32_word_real (l2_linear a b K bias)*fp32_word_real (l2_sigmoid_word (l2_linear a b K bias)))<=policy_overflow ->
 Rabs (fp32_word_real (policy_multiply (l2_linear a b K bias) (l2_sigmoid_word (l2_linear a b K bias)))*2)<=
  policy_overflow ->
 policy_finite (l2_out59 a b K bias) /\
 Rabs (fp32_word_real (l2_out59 a b K bias)-
   (l2_linear_exact a b K bias*policy_sigmoid (l2_linear_exact a b K bias))*2)<=l2_out59_envelope a b K bias.
Proof.
 intros a b K bias Words B Room R2 R3.
 destruct l2_two_value as [TF TV].
 destruct (l2_linear_error a b K bias Words B Room) as [VF V].
 destruct (l2_linear_sigmoid_error a b K bias Words B Room) as [SF S].
 destruct (policy_transport_multiply _ _ _ _ _ _ VF SF R2 V S) as [PF P].
 destruct (policy_transport_scale _ l2_two _ _ PF TF ltac:(rewrite TV;exact R3) P) as [OF O].
 rewrite TV,(Rabs_pos_eq 2) in O by lra.
 split;[exact OF|unfold l2_out59,l2_out59_envelope,l2_product59_envelope;cbv zeta;lra].
Qed.

(** ** #56: the two-level row sum of the sigmoid words

    [a j k] and [b j k] are the GEMM terms of the [k]-th element of packet [j] of the row, [bias j k] its bias word;
    [jn] packets of [kn] elements. *)
Definition l2_s56 (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) j k := l2_sigmoid_word (l2_linear (a j k) (b j k) K (bias j k)).
Definition l2_partial56 a b K bias kn j := l2_add_fold kn (l2_s56 a b K bias j).
Definition l2_out56 a b K bias kn jn := l2_add_fold jn (l2_partial56 a b K bias kn).
Definition l2_s56_exact (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) j k :=
 policy_sigmoid (l2_linear_exact (a j k) (b j k) K (bias j k)).
Definition l2_partial56_exact a b K bias kn j := policy_sum kn (l2_s56_exact a b K bias j).
Definition l2_out56_exact a b K bias kn jn := policy_sum jn (l2_partial56_exact a b K bias kn).

Theorem l2_gemm56_error : forall (a b:nat->nat->nat->Z) K (bias:nat->nat->Z) kn jn (e1:nat->R) e2,
 (forall j k t,(t<K)%nat -> policy_finite (a j k t) /\ policy_finite (b j k t)) -> (forall j k,policy_finite (bias j k)) ->
 (forall j k,l2_linear_room (a j k) (b j k) K (bias j k)) ->
 (forall j,0<=e1 j /\ l2_fold_room kn (l2_s56_exact a b K bias j) (e1 j) /\
   forall k,(k<kn)%nat -> l2_sig_envelope (a j k) (b j k) K (bias j k)<=e1 j) ->
 0<=e2 -> l2_fold_room jn (l2_partial56_exact a b K bias kn) e2 ->
 (forall j,(j<jn)%nat -> l2_fold_envelope kn (l2_s56_exact a b K bias j) (e1 j)<=e2) ->
 policy_finite (l2_out56 a b K bias kn jn) /\
 Rabs (fp32_word_real (l2_out56 a b K bias kn jn)-l2_out56_exact a b K bias kn jn)<=
  l2_fold_envelope jn (l2_partial56_exact a b K bias kn) e2.
Proof.
 intros a b K bias kn jn e1 e2 Words B Room E1 E2pos E2room E2.
 assert (S:forall j k,policy_finite (l2_s56 a b K bias j k) /\
   Rabs (fp32_word_real (l2_s56 a b K bias j k)-l2_s56_exact a b K bias j k)<=l2_sig_envelope (a j k) (b j k) K (bias j k)).
 { intros j k;exact (l2_linear_sigmoid_error (a j k) (b j k) K (bias j k) (fun t T=>Words j k t T) (B j k) (Room j k)). }
 assert (P:forall j,policy_finite (l2_partial56 a b K bias kn j) /\
   Rabs (fp32_word_real (l2_partial56 a b K bias kn j)-l2_partial56_exact a b K bias kn j)<=
    l2_fold_envelope kn (l2_s56_exact a b K bias j) (e1 j)).
 { intros j;destruct (E1 j) as [Pos [R Common]].
   apply (policy_transport_sum (l2_s56 a b K bias j) (l2_s56_exact a b K bias j) (e1 j) kn Pos
     (fun k _=>proj1 (S j k)));[|exact R].
   intros k Kk;pose proof (proj2 (S j k));pose proof (Common k Kk);lra. }
 apply (policy_transport_sum (l2_partial56 a b K bias kn) (l2_partial56_exact a b K bias kn) e2 jn E2pos
   (fun j _=>proj1 (P j)));[|exact E2room].
 intros j J;pose proof (proj2 (P j));pose proof (E2 j J);lra.
Qed.
