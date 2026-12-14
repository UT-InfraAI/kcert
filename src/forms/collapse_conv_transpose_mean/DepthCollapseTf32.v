(** * TF32 bound of the collapsed [ConvTranspose3d -> mean(dim=D)] (#1636).

    The [fp32-collapse-tf32-conv/v1] form of the collapse computes one output
    [(oh, ow)] of one output channel as:

    1. the FP32 depth planes of [DepthCollapseFp32] (each plane the FP32 sum
       from [+0], in depth order, of the depths one tap keeps; [dc_plane_sum],
       or the full depth sum [dc_input_sum] when no tap crops);
    2. the weight words divided by the word [O] (the output depth) in FP32:
       [fl(w / O)] for the cropped form, [fl(fl(sum_kd w) / O)] for the
       uncropped one;
    3. the TF32-faithful gather form of the 2-D transposed convolution
       ([analyses/tf32conv/Tf32ConvTemplate.v], flipped weight layout, padded
       window): an FP32 chain from [+0] over the terms
       [t = c * KH * KW + tap], in which term [t] is
       [select(inside, fma(rna(w), rna(x), acc), acc)] with [rna] the
       [tf32-rna/v1] rounding ([tf32_rna_word]) and [tap] the gather position,
       whose original transposed tap is the reversed one ([dct_term]);
    4. the bias word added.

    [dct_collapse_cropped_tf32_error] and [dct_collapse_tf32_error] bound the
    distance of that word from [mean(dim=D)] of the exact real
    [ConvTranspose3d] of the same input, weight and bias words by explicit,
    word-computable bounds: the plane sums and the weight division as in the
    FP32 bound, one [tf32-rna/v1] rounding of every chain operand
    ([2^-11] relative plus [2^-137] absolute, [sg_rna_real]), the chain
    ([((1+u)^K - 1) sum |products| + K (1+u)^K 2^-150]), and the bias addition.
    The premises exclude overflow and keep the rounded operands below [2^56]
    ([tc_smallb]); the gather and enumeration premises are the index maps of
    the emitted stages.  Composed with the [contraction.tf32_mma] output
    relation ([tg_output_budget], the native word against this source chain)
    this bounds the lowered stage. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingUnits FloatingApproxRounding
 FloatingExpInput PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.numerics Require Import SplitTf32Words SplitTf32Policy.
From Kcert.Forms.collapse_conv_transpose_mean Require Import DepthCollapse DepthCollapseFp32.
Open Scope R_scope.

(** ** 1. One [tf32-rna/v1] rounding *)

Definition dct_rna_env (raw:Z) : R := sg_delta*Rabs (fp32_word_real raw)+sg_tau.

Lemma dct_rna_env_nonneg : forall raw,0<=dct_rna_env raw.
Proof.
  intros raw;unfold dct_rna_env;destruct sg_constants_positive as [D T].
  pose proof (Rabs_pos (fp32_word_real raw));nra.
Qed.

Lemma dct_rna_close : forall raw,policy_finite raw -> tc_smallb raw=true ->
  policy_finite (tf32_rna_word raw) /\
  Rabs (fp32_word_real (tf32_rna_word raw)-fp32_word_real raw)<=dct_rna_env raw.
Proof.
  intros raw [Valid _] Small.
  pose proof (sg_rna_real raw Valid Small) as E;unfold sg_residual in E.
  destruct (sw_rna_units raw Valid Small) as [p [j [_ [U _]]]].
  destruct (finite_units_reference _ _ _ U) as [RF _].
  split;[split;[exact (finite_units_valid _ _ _ U)|exact RF]|].
  rewrite Rabs_minus_sym;exact E.
Qed.

(** ** 2. The flipped enumeration of the channel-tap terms

    Term [dc_flat c kh' kw'] of the gather form reads the plane at gather
    position [(kh', kw')] and the weight at the reversed tap: its original
    transposed tap is [(KH-1-kh', KW-1-kw')].  [dct_term c kh kw] is the
    term of original tap [(kh, kw)]. *)

Definition dct_term (KH KW c kh kw:nat) : nat := dc_flat KH KW c (KH-1-kh) (KW-1-kw).

Lemma dct_sum_rev : forall n f,policy_sum n (fun i=>f (n-1-i)%nat)=policy_sum n f.
Proof.
  induction n as [|n IH];intros f;[reflexivity|].
  rewrite policy_sum_shift;cbv beta.
  replace (S n-1-0)%nat with n by lia.
  rewrite (policy_sum_ext n (fun j=>f (S n-1-S j)%nat) (fun j=>f (n-1-j)%nat)) by (intros;f_equal;lia).
  rewrite IH;cbn [policy_sum];ring.
Qed.

Lemma dct_term_sum : forall C KH KW f,
  policy_sum (C*(KH*KW)) f=
  policy_sum C (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>f (dct_term KH KW c kh kw)))).
Proof.
  intros C KH KW f;rewrite dc_flat_sum;apply policy_sum_ext;intros c _.
  rewrite <-(dct_sum_rev KH (fun kh=>policy_sum KW (fun kw=>f (dc_flat KH KW c kh kw)))).
  apply policy_sum_ext;intros kh _;cbv beta.
  rewrite <-(dct_sum_rev KW (fun kw=>f (dc_flat KH KW c (KH-1-kh) kw))).
  apply policy_sum_ext;intros kw _;reflexivity.
Qed.

Lemma dct_term_onto : forall C KH KW k,(k<C*(KH*KW))%nat ->
  exists c kh kw,(c<C)%nat /\ (kh<KH)%nat /\ (kw<KW)%nat /\ k=dct_term KH KW c kh kw.
Proof.
  intros C KH KW k K;destruct (dc_flat_onto C KH KW k K) as [c [kh [kw [Cc [Kh [Kw ->]]]]]].
  exists c,(KH-1-kh)%nat,(KW-1-kw)%nat;split;[exact Cc|split;[lia|split;[lia|]]].
  unfold dct_term;f_equal;lia.
Qed.

(** ** 3. The masked FMA chain of the gather form *)

Definition dct_chain (keep:nat->bool) (wv xv:nat->Z) (n:nat) : Z :=
  policy_fold (fun k acc=>if keep k then policy_fma (wv k) (xv k) acc else acc) 0%Z n.
Definition dct_product (keep:nat->bool) (wv xv:nat->Z) (k:nat) : R :=
  if keep k then fp32_word_real (wv k)*fp32_word_real (xv k) else 0.
Definition dct_abs (keep:nat->bool) (wv xv:nat->Z) (n:nat) : R :=
  policy_sum n (fun k=>Rabs (dct_product keep wv xv k)).

Theorem dct_chain_error : forall keep wv xv n,
  (forall k,(k<n)%nat -> keep k=true -> policy_finite (wv k) /\ policy_finite (xv k)) ->
  (1+fp32_u)^n*dct_abs keep wv xv n+(INR n+1)*(1+fp32_u)^n*policy_tiny<=policy_overflow ->
  policy_finite (dct_chain keep wv xv n) /\
  Rabs (fp32_word_real (dct_chain keep wv xv n)-policy_sum n (dct_product keep wv xv))<=
   ((1+fp32_u)^n-1)*dct_abs keep wv xv n+INR n*(1+fp32_u)^n*policy_tiny.
Proof.
  intros keep wv xv n Words Room.
  pose proof policy_constants_positive as [U [Tiny _]].
  destruct (policy_fold_error (fun k acc=>if keep k then policy_fma (wv k) (xv k) acc else acc)
    (dct_product keep wv xv) (dct_product keep wv xv) (fun k=>Rabs (dct_product keep wv xv k))
    0 0 policy_tiny n ltac:(lra) ltac:(lra) ltac:(lra)) as [Finite Error].
  - intros j acc J Acc Range;revert Range;unfold dct_product.
    destruct (keep j) eqn:Keep;intros Range.
    + destruct (Words j J Keep) as [Wj Xj].
      rewrite Rplus_comm in Range|-*.
      destruct (policy_fma_error (wv j) (xv j) acc Wj Xj Acc Range) as [F [_ E]].
      split;[exact F|exact E].
    + rewrite Rplus_0_r,Rminus_diag,Rabs_R0;split;[exact Acc|].
      pose proof (Rabs_pos (fp32_word_real acc));nra.
  - intros j _;lra.
  - intros j _;rewrite Rminus_diag,Rabs_R0,Rmult_0_l,Rplus_0_l;lra.
  - unfold dct_abs in Room;rewrite Rplus_0_r,Rmult_1_r,Rplus_0_l;exact Room.
  - split;[exact Finite|].
    unfold dct_abs;rewrite Rplus_0_r,Rmult_1_r,Rplus_0_l in Error;exact Error.
Qed.

(** ** 4. The 2-D chain and bias over approximate operands *)

Definition dct_tap (ah aw:ct_axis) (X:nat->nat->nat->R) (c kh kw oh ow:nat) : R :=
  ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>X c h v)).

Definition dct_output (keep:nat->bool) (K:nat) (wv xv:nat->Z) (bias:Z) : Z :=
  policy_add (dct_chain keep wv xv K) bias.

Definition dct_operand_envelope C KH KW (keep:nat->bool) (Ea Ew:nat->nat->nat->R) (wv xv:nat->Z) : R :=
  policy_sum C (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
    if keep (dct_term KH KW c kh kw) then
      Ea c kh kw*Rabs (fp32_word_real (wv (dct_term KH KW c kh kw)))+
      (Rabs (fp32_word_real (xv (dct_term KH KW c kh kw)))+Ea c kh kw)*Ew c kh kw
    else 0))).

Definition dct_bound_gen C KH KW (keep:nat->bool) (Ea Ew:nat->nat->nat->R) (wv xv:nat->Z) (bias:Z) : R :=
  let K:=(C*(KH*KW))%nat in
  let acc:=dct_chain keep wv xv K in
  ((1+fp32_u)^K-1)*dct_abs keep wv xv K+INR K*(1+fp32_u)^K*policy_tiny+
  dct_operand_envelope C KH KW keep Ea Ew wv xv+
  fp32_u*Rabs (fp32_word_real acc+fp32_word_real bias).

Theorem dct_epilogue_error :
  forall C KH KW (ah aw:ct_axis) (X Wt Ea Ew:nat->nat->nat->R) (keep:nat->bool) (wv xv:nat->Z) (bias:Z) (oh ow:nat),
  let K:=(C*(KH*KW))%nat in
  let acc:=dct_chain keep wv xv K in
  policy_finite bias ->
  (forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    if keep (dct_term KH KW c kh kw) then
      (policy_finite (xv (dct_term KH KW c kh kw)) /\
       Rabs (fp32_word_real (xv (dct_term KH KW c kh kw))-dct_tap ah aw X c kh kw oh ow)<=Ea c kh kw) /\
      (policy_finite (wv (dct_term KH KW c kh kw)) /\
       Rabs (fp32_word_real (wv (dct_term KH KW c kh kw))-Wt c kh kw)<=Ew c kh kw)
    else dct_tap ah aw X c kh kw oh ow=0) ->
  (1+fp32_u)^K*dct_abs keep wv xv K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dct_output keep K wv xv bias) /\
  Rabs (fp32_word_real (dct_output keep K wv xv bias)-(ct2_output C KH KW ah aw X Wt 0 oh ow+fp32_word_real bias))<=
  dct_bound_gen C KH KW keep Ea Ew wv xv bias.
Proof.
  intros C KH KW ah aw X Wt Ea Ew keep wv xv bias oh ow K acc BiasF Terms ChainRoom AddRoom.
  assert (Words:forall k,(k<K)%nat -> keep k=true -> policy_finite (wv k) /\ policy_finite (xv k)).
  { intros k Kk Keep;destruct (dct_term_onto C KH KW k Kk) as [c [kh [kw [Cc [Kh [Kw E]]]]]].
    pose proof (Terms c kh kw Cc Kh Kw) as T;rewrite <-E,Keep in T.
    destruct T as [[XF _] [WF _]];split;assumption. }
  destruct (dct_chain_error keep wv xv K Words ChainRoom) as [AccF AccE];fold acc in AccF,AccE.
  set (S2:=ct2_output C KH KW ah aw X Wt 0 oh ow).
  assert (Prod:Rabs (policy_sum K (dct_product keep wv xv)-S2)<=dct_operand_envelope C KH KW keep Ea Ew wv xv).
  { assert (S2E:S2=policy_sum C (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
        Wt c kh kw*dct_tap ah aw X c kh kw oh ow)))).
    { unfold S2,ct2_output,dct_tap;rewrite Rplus_0_l;reflexivity. }
    rewrite S2E;unfold K;rewrite dct_term_sum;unfold dct_operand_envelope.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros c Cc.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros kh Kh.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros kw Kw.
    pose proof (Terms c kh kw Cc Kh Kw) as T;revert T;unfold dct_product.
    destruct (keep (dct_term KH KW c kh kw));intros T.
    - destruct T as [[_ EX] [_ EW]].
      rewrite (Rmult_comm (fp32_word_real (wv _))),(Rmult_comm (Wt c kh kw)).
      apply dc_product_close;assumption.
    - rewrite T,Rmult_0_r,Rminus_diag,Rabs_R0;lra. }
  assert (AccS:Rabs (fp32_word_real acc-S2)<=
    ((1+fp32_u)^K-1)*dct_abs keep wv xv K+INR K*(1+fp32_u)^K*policy_tiny+
    dct_operand_envelope C KH KW keep Ea Ew wv xv).
  { pose proof (policy_abs_sub_triangle (fp32_word_real acc) (policy_sum K (dct_product keep wv xv)) S2);lra. }
  destruct (policy_transport_add_word acc bias S2 _ AccF BiasF AddRoom AccS) as [OF OE].
  split;[exact OF|].
  unfold dct_output,dct_bound_gen;cbv zeta;fold K acc;exact OE.
Qed.

(** ** 5. Rounded operands: gathered plane words and divided weight words

    [G] and [B] are the words the gather form reads at each term (the plane
    word at the gather position, the weight word at the reversed tap); the
    chain operands are their [tf32-rna/v1] roundings. *)

Definition dct_input_envelope (ah aw:ct_axis) (Ex:nat->nat->nat->R) (G:nat->Z) (KH KW oh ow:nat) :
  nat->nat->nat->R :=
  fun c kh kw=>dc_gather_envelope ah aw Ex oh ow c kh kw+dct_rna_env (G (dct_term KH KW c kh kw)).
Definition dct_weight_envelope (Ew:nat->nat->nat->R) (Wd:nat->nat->nat->Z) : nat->nat->nat->R :=
  fun c kh kw=>Ew c kh kw+dct_rna_env (Wd c kh kw).
Definition dct_rounded (G:nat->Z) : nat->Z := fun k=>tf32_rna_word (G k).

Theorem dct_rounded_error :
  forall C KH KW (ah aw:ct_axis) (P:nat->nat->nat->Z) (X Ex:nat->nat->nat->R)
    (Wd:nat->nat->nat->Z) (Wt Ew:nat->nat->nat->R) (keep:nat->bool) (G B:nat->Z) (bias:Z) (oh ow:nat),
  let K:=(C*(KH*KW))%nat in
  let acc:=dct_chain keep (dct_rounded B) (dct_rounded G) K in
  policy_finite bias ->
  (forall c h v,(c<C)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    Rabs (fp32_word_real (P c h v)-X c h v)<=Ex c h v) ->
  (forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    policy_finite (Wd c kh kw) /\ tc_smallb (Wd c kh kw)=true /\
    Rabs (fp32_word_real (Wd c kh kw)-Wt c kh kw)<=Ew c kh kw) ->
  (forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    if keep (dct_term KH KW c kh kw) then
      policy_finite (G (dct_term KH KW c kh kw)) /\ tc_smallb (G (dct_term KH KW c kh kw))=true /\
      fp32_word_real (G (dct_term KH KW c kh kw))=
        dct_tap ah aw (fun c h v=>fp32_word_real (P c h v)) c kh kw oh ow /\
      B (dct_term KH KW c kh kw)=Wd c kh kw
    else forall F:nat->nat->nat->R,dct_tap ah aw F c kh kw oh ow=0) ->
  (1+fp32_u)^K*dct_abs keep (dct_rounded B) (dct_rounded G) K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dct_output keep K (dct_rounded B) (dct_rounded G) bias) /\
  Rabs (fp32_word_real (dct_output keep K (dct_rounded B) (dct_rounded G) bias)-
    (ct2_output C KH KW ah aw X Wt 0 oh ow+fp32_word_real bias))<=
  dct_bound_gen C KH KW keep (dct_input_envelope ah aw Ex G KH KW oh ow) (dct_weight_envelope Ew Wd)
    (dct_rounded B) (dct_rounded G) bias.
Proof.
  intros C KH KW ah aw P X Ex Wd Wt Ew keep G B bias oh ow K acc BiasF PX WdOk Terms ChainRoom AddRoom.
  apply dct_epilogue_error;try assumption.
  intros c kh kw Cc Kh Kw;pose proof (Terms c kh kw Cc Kh Kw) as T;revert T.
  destruct (keep (dct_term KH KW c kh kw));intros T.
  - destruct T as [GF [GS [GV BW]]].
    destruct (dct_rna_close _ GF GS) as [RF RE].
    destruct (WdOk c kh kw Cc Kh Kw) as [WF [WS WE]].
    destruct (dct_rna_close _ WF WS) as [RWF RWE].
    unfold dct_rounded;rewrite BW.
    split;split;try assumption.
    + unfold dct_input_envelope.
      assert (Gather:Rabs (fp32_word_real (G (dct_term KH KW c kh kw))-dct_tap ah aw X c kh kw oh ow)<=
        dc_gather_envelope ah aw Ex oh ow c kh kw).
      { rewrite GV;unfold dct_tap,dc_gather_envelope.
        apply ct_tap_close;intros h H;apply ct_tap_close;intros v V;apply PX;assumption. }
      pose proof (policy_abs_sub_triangle (fp32_word_real (tf32_rna_word (G (dct_term KH KW c kh kw))))
        (fp32_word_real (G (dct_term KH KW c kh kw))) (dct_tap ah aw X c kh kw oh ow));lra.
    + unfold dct_weight_envelope.
      pose proof (policy_abs_sub_triangle (fp32_word_real (tf32_rna_word (Wd c kh kw)))
        (fp32_word_real (Wd c kh kw)) (Wt c kh kw));lra.
  - apply T.
Qed.

(** ** 6. Scaling the weights by [1 / O] *)

Lemma dct_ct2_scale : forall C KH KW ah aw X (Wt:nat->nat->nat->R) (O oh ow:nat),
  ct2_output C KH KW ah aw X (fun c kh kw=>Wt c kh kw/INR O) 0 oh ow=
  ct2_output C KH KW ah aw X Wt 0 oh ow/INR O.
Proof.
  intros C KH KW ah aw X Wt O oh ow;unfold ct2_output;rewrite !Rplus_0_l.
  unfold Rdiv;rewrite (Rmult_comm (policy_sum C _)),<-policy_sum_scale;apply policy_sum_ext;intros c _.
  rewrite <-policy_sum_scale;apply policy_sum_ext;intros kh _.
  rewrite <-policy_sum_scale;apply policy_sum_ext;intros kw _;ring.
Qed.

Lemma dct_divide_weight : forall (wd Ow:Z) (W:R) (e:R) (O:nat),
  (0<O)%nat -> policy_finite wd -> policy_finite Ow -> fp32_word_real Ow=INR O ->
  Rabs (fp32_word_real wd/fp32_word_real Ow)<=policy_overflow -> Rabs (fp32_word_real wd-W)<=e ->
  policy_finite (policy_divide wd Ow) /\
  Rabs (fp32_word_real (policy_divide wd Ow)-W/INR O)<=
    e/INR O+fp32_u*Rabs (fp32_word_real wd/fp32_word_real Ow)+policy_tiny.
Proof.
  intros wd Ow W e O O0 WF OwF OwV Room E.
  assert (ONZ:fp32_word_real Ow<>0) by (rewrite OwV;apply not_0_INR;lia).
  destruct (policy_transport_divide wd Ow W e WF OwF ONZ Room E) as [F D].
  split;[exact F|].
  replace (Rabs (fp32_word_real Ow)) with (INR O) in D by (rewrite OwV,Rabs_pos_eq;[reflexivity|apply pos_INR]).
  replace (W/INR O) with (W/fp32_word_real Ow) by (rewrite OwV;reflexivity).
  exact D.
Qed.

(** ** 7. Cropped taps (every depth padding; L2 #13) *)

Definition dct_weight_cropped (KD:nat) (w:nat->nat->nat->nat->Z) (Ow:Z) (ch kh kw:nat) : Z :=
  policy_divide (dc_weight_word KD w ch kh kw) Ow.
Definition dct_weight_cropped_error (KD:nat) (w:nat->nat->nat->nat->Z) (Ow:Z) (O:nat) (ch kh kw:nat) : R :=
  0/INR O+fp32_u*Rabs (fp32_word_real (dc_weight_word KD w ch kh kw)/fp32_word_real Ow)+policy_tiny.

Definition dct_bound_cropped IC KD KH KW (ad ah aw:ct_axis) x w (keep:nat->bool) (G B:nat->Z) (Ow bias:Z)
    (O oh ow:nat) : R :=
  dct_bound_gen (IC*KD) KH KW keep
    (dct_input_envelope ah aw (dc_plane_error ad O KD x) G KH KW oh ow)
    (dct_weight_envelope (dct_weight_cropped_error KD w Ow O) (dct_weight_cropped KD w Ow))
    (dct_rounded B) (dct_rounded G) bias.

Theorem dct_collapse_cropped_tf32_error :
  forall IC KD KH KW (ad ah aw:ct_axis) (x w:nat->nat->nat->nat->Z) (keep:nat->bool) (G B:nat->Z) (Ow bias:Z)
    (O oh ow:nat),
  let n:=ax_in ad in
  let K:=((IC*KD)*(KH*KW))%nat in
  let acc:=dct_chain keep (dct_rounded B) (dct_rounded G) K in
  (0<O)%nat -> (0<KD)%nat ->
  policy_finite Ow -> fp32_word_real Ow=INR O -> policy_finite bias ->
  (forall c d h v,(c<IC)%nat -> (d<n)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat -> policy_finite (x c d h v)) ->
  (forall c kd kh kw,(c<IC)%nat -> (kd<KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat -> policy_finite (w c kd kh kw)) ->
  (** no overflow in the plane sums and the weight division; rounded weights below [2^56] *)
  (forall ch h v,(ch<IC*KD)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    (1+fp32_u)^n*dc_abs_sum n (fun d=>dc_masked ad O KD x ch d h v)<=policy_overflow) ->
  (forall ch kh kw,(ch<IC*KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    Rabs (fp32_word_real (dc_weight_word KD w ch kh kw)/fp32_word_real Ow)<=policy_overflow /\
    tc_smallb (dct_weight_cropped KD w Ow ch kh kw)=true) ->
  (** the gathered plane words and the weight words of each term *)
  (forall ch kh kw,(ch<IC*KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    if keep (dct_term KH KW ch kh kw) then
      policy_finite (G (dct_term KH KW ch kh kw)) /\ tc_smallb (G (dct_term KH KW ch kh kw))=true /\
      fp32_word_real (G (dct_term KH KW ch kh kw))=
        dct_tap ah aw (fun c h v=>fp32_word_real (dc_plane_sum ad O KD x c h v)) ch kh kw oh ow /\
      B (dct_term KH KW ch kh kw)=dct_weight_cropped KD w Ow ch kh kw
    else forall F:nat->nat->nat->R,dct_tap ah aw F ch kh kw oh ow=0) ->
  (** no overflow in the chain and the bias addition *)
  (1+fp32_u)^K*dct_abs keep (dct_rounded B) (dct_rounded G) K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dct_output keep K (dct_rounded B) (dct_rounded G) bias) /\
  Rabs (fp32_word_real (dct_output keep K (dct_rounded B) (dct_rounded G) bias)-
    ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow)<=
  dct_bound_cropped IC KD KH KW ad ah aw x w keep G B Ow bias O oh ow.
Proof.
  intros IC KD KH KW ad ah aw x w keep G B Ow bias O oh ow n K acc
    O0 KD0 OwF OwV BiasF XF WF XRoom WRoom Terms ChainRoom AddRoom.
  assert (Model:ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow=
    ct2_output (IC*KD) KH KW ah aw (collapse_input KD ad O (dc_real4 x))
      (fun ch kh kw=>collapse_weight KD (dc_real4 w) ch kh kw/INR O) 0 oh ow+fp32_word_real bias).
  { rewrite ct_collapse_mean,dct_ct2_scale by assumption;ring. }
  rewrite Model;unfold dct_bound_cropped.
  apply (dct_rounded_error (IC*KD) KH KW ah aw (dc_plane_sum ad O KD x) (collapse_input KD ad O (dc_real4 x))
    (dc_plane_error ad O KD x) (dct_weight_cropped KD w Ow)
    (fun ch kh kw=>collapse_weight KD (dc_real4 w) ch kh kw/INR O) (dct_weight_cropped_error KD w Ow O)
    keep G B bias oh ow BiasF);try assumption.
  - intros ch h v C H V;destruct (dc_flat_channel IC KD ch KD0 C) as [Cq Cr].
    assert (Exact:collapse_input KD ad O (dc_real4 x) ch h v=
      dc_real_sum (ax_in ad) (fun d=>dc_masked ad O KD x ch d h v)).
    { unfold collapse_input,ct_plane,dc_real_sum,dc_masked,dc_real4;apply policy_sum_ext;intros d _.
      destruct (ct_in_range _ _ _ _);[reflexivity|exact (eq_sym (proj2 policy_zero_finite))]. }
    rewrite Exact;apply dc_fold_error;[|apply XRoom;assumption].
    intros d D;unfold dc_masked;destruct (ct_in_range _ _ _ _);[apply XF;assumption|exact (proj1 policy_zero_finite)].
  - intros ch kh kw C Kh Kw;destruct (dc_flat_channel IC KD ch KD0 C) as [Cq Cr].
    destruct (WRoom ch kh kw C Kh Kw) as [Room Small].
    assert (Wf:policy_finite (dc_weight_word KD w ch kh kw)) by (unfold dc_weight_word;apply WF;assumption).
    destruct (dct_divide_weight (dc_weight_word KD w ch kh kw) Ow (collapse_weight KD (dc_real4 w) ch kh kw) 0 O
      O0 Wf OwF OwV Room) as [DF DE].
    { unfold collapse_weight,dc_weight_word,dc_real4;rewrite Rminus_diag,Rabs_R0;lra. }
    split;[exact DF|split;[exact Small|exact DE]].
Qed.

(** ** 8. Uncropped taps: depth-summed input, tap-summed weights ([IC] channels) *)

Definition dct_weight_sum (KD:nat) (w:nat->nat->nat->nat->Z) (Ow:Z) (c kh kw:nat) : Z :=
  policy_divide (dc_weight_sum KD w c kh kw) Ow.
Definition dct_weight_sum_error (KD:nat) (w:nat->nat->nat->nat->Z) (Ow:Z) (O:nat) (c kh kw:nat) : R :=
  dc_weight_envelope KD w c kh kw/INR O+
  fp32_u*Rabs (fp32_word_real (dc_weight_sum KD w c kh kw)/fp32_word_real Ow)+policy_tiny.

Definition dct_bound IC KD KH KW (ad ah aw:ct_axis) x w (keep:nat->bool) (G B:nat->Z) (Ow bias:Z)
    (O oh ow:nat) : R :=
  dct_bound_gen IC KH KW keep
    (dct_input_envelope ah aw (dc_input_error (ax_in ad) x) G KH KW oh ow)
    (dct_weight_envelope (dct_weight_sum_error KD w Ow O) (dct_weight_sum KD w Ow))
    (dct_rounded B) (dct_rounded G) bias.

Theorem dct_collapse_tf32_error :
  forall IC KD KH KW (ad ah aw:ct_axis) (x w:nat->nat->nat->nat->Z) (keep:nat->bool) (G B:nat->Z) (Ow bias:Z)
    (O oh ow:nat),
  let n:=ax_in ad in
  let K:=(IC*(KH*KW))%nat in
  let acc:=dct_chain keep (dct_rounded B) (dct_rounded G) K in
  (0<O)%nat -> ct_covers ad O KD ->
  policy_finite Ow -> fp32_word_real Ow=INR O -> policy_finite bias ->
  (forall c d h v,(c<IC)%nat -> (d<n)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat -> policy_finite (x c d h v)) ->
  (forall c kd kh kw,(c<IC)%nat -> (kd<KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat -> policy_finite (w c kd kh kw)) ->
  (forall c h v,(c<IC)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    (1+fp32_u)^n*dc_abs_sum n (fun d=>x c d h v)<=policy_overflow) ->
  (forall c kh kw,(c<IC)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    (1+fp32_u)^KD*dc_abs_sum KD (fun kd=>w c kd kh kw)<=policy_overflow /\
    Rabs (fp32_word_real (dc_weight_sum KD w c kh kw)/fp32_word_real Ow)<=policy_overflow /\
    tc_smallb (dct_weight_sum KD w Ow c kh kw)=true) ->
  (forall c kh kw,(c<IC)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    if keep (dct_term KH KW c kh kw) then
      policy_finite (G (dct_term KH KW c kh kw)) /\ tc_smallb (G (dct_term KH KW c kh kw))=true /\
      fp32_word_real (G (dct_term KH KW c kh kw))=
        dct_tap ah aw (fun c h v=>fp32_word_real (dc_input_sum n x c h v)) c kh kw oh ow /\
      B (dct_term KH KW c kh kw)=dct_weight_sum KD w Ow c kh kw
    else forall F:nat->nat->nat->R,dct_tap ah aw F c kh kw oh ow=0) ->
  (1+fp32_u)^K*dct_abs keep (dct_rounded B) (dct_rounded G) K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dct_output keep K (dct_rounded B) (dct_rounded G) bias) /\
  Rabs (fp32_word_real (dct_output keep K (dct_rounded B) (dct_rounded G) bias)-
    ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow)<=
  dct_bound IC KD KH KW ad ah aw x w keep G B Ow bias O oh ow.
Proof.
  intros IC KD KH KW ad ah aw x w keep G B Ow bias O oh ow n K acc
    O0 Cov OwF OwV BiasF XF WF XRoom WRoom Terms ChainRoom AddRoom.
  assert (Model:ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow=
    ct2_output IC KH KW ah aw (depth_sum_input n (dc_real4 x))
      (fun c kh kw=>tap_sum_weight KD (dc_real4 w) c kh kw/INR O) 0 oh ow+fp32_word_real bias).
  { unfold n;rewrite ct_collapse_mean_no_crop,dct_ct2_scale by assumption;ring. }
  rewrite Model;unfold dct_bound.
  apply (dct_rounded_error IC KH KW ah aw (dc_input_sum n x) (depth_sum_input n (dc_real4 x))
    (dc_input_error n x) (dct_weight_sum KD w Ow)
    (fun c kh kw=>tap_sum_weight KD (dc_real4 w) c kh kw/INR O) (dct_weight_sum_error KD w Ow O)
    keep G B bias oh ow BiasF);try assumption.
  - intros c h v C H V;apply dc_fold_error;[intros d D;apply XF;assumption|apply XRoom;assumption].
  - intros c kh kw C Kh Kw;destruct (WRoom c kh kw C Kh Kw) as [SumRoom [Room Small]].
    destruct (dc_fold_error (fun kd=>w c kd kh kw) KD (fun kd Kd=>WF c kd kh kw C Kd Kh Kw) SumRoom) as [SF SE].
    destruct (dct_divide_weight (dc_weight_sum KD w c kh kw) Ow (tap_sum_weight KD (dc_real4 w) c kh kw)
      (dc_weight_envelope KD w c kh kw) O O0 SF OwF OwV Room SE) as [DF DE].
    split;[exact DF|split;[exact Small|exact DE]].
Qed.
