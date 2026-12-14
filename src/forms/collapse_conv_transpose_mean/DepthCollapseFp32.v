(** * FP32 bound of the collapsed [ConvTranspose3d -> mean(dim=D)] (#1636).

    The collapsed computation of one output [(oh, ow)] of one output channel,
    in the uncropped case ([ct_covers], see [DepthCollapse]):

    1. [dc_input_sum]: each input column [x c . h v] summed over depth by FP32
       additions from [+0] in depth order;
    2. [dc_weight_sum]: each weight column [w c . kh kw] summed over the depth
       taps the same way;
    3. an FP32 FMA chain from [+0] over the [IC * KH * KW] channel-tap
       products, enumerated as [dc_flat c kh kw]; operand [a] is the gathered
       depth-summed input (a word equal to the 2-D transposed-convolution tap
       of the step-1 words) and operand [b] the step-2 weight word;
    4. the chain divided by the word [O] (the output depth), then the bias
       word added.

    [dc_collapse_fp32_error] bounds the distance of the computed word from
    [mean(dim=D)] of the exact real [ConvTranspose3d] of the same input,
    weight and bias words by the explicit, word-computable [dc_bound]:
    the step-1/2 sums contribute [((1+u)^n - 1) sum |.|] per operand, the
    chain [((1+u)^K - 1) sum |a b| + K (1+u)^K 2^-150] plus the operand
    errors carried through the products, and the division and bias addition
    one rounding each.  This is the error budget of the
    [fp32-reassociated-conv/v1] depth-collapse rewrite.  The premises exclude
    overflow only; the gather and enumeration premises are the index maps of
    the emitted stages.

    [dc_collapse_cropped_fp32_error] is the same bound for every depth
    padding: [IC * KD] channels, each the FP32 sum of the depths that one tap
    keeps (the others contribute [+0]), with the original weight words.  Both
    are instances of [dc_epilogue_error], the chain-and-epilogue bound of any
    collapsed 2-D problem over approximate operands. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Bool.Bool Arith.PeanoNat Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingApproxRounding
 FloatingExpInput PolicySums PolicyOperations PolicyChains PolicyTransport.
From Kcert.Forms.collapse_conv_transpose_mean Require Import DepthCollapse.
Open Scope R_scope.

(** ** 1. Sequential FP32 sums from [+0] *)

Definition dc_fold (w:nat->Z) (n:nat) : Z := policy_fold (fun j acc=>policy_add acc (w j)) 0%Z n.
Definition dc_gamma (n:nat) : R := (1+fp32_u)^n-1.
Definition dc_abs_sum (n:nat) (w:nat->Z) : R := policy_sum n (fun j=>Rabs (fp32_word_real (w j))).
Definition dc_real_sum (n:nat) (w:nat->Z) : R := policy_sum n (fun j=>fp32_word_real (w j)).

Lemma dc_gamma_nonneg : forall n,0<=dc_gamma n.
Proof.
  intros n;unfold dc_gamma;pose proof policy_constants_positive as [U _].
  pose proof (policy_pow_ge_one fp32_u n ltac:(lra));lra.
Qed.

Lemma dc_abs_sum_nonneg : forall n w,0<=dc_abs_sum n w.
Proof. intros;unfold dc_abs_sum;apply policy_sum_nonneg;intros;apply Rabs_pos. Qed.

Theorem dc_fold_error : forall w n,
  (forall j,(j<n)%nat -> policy_finite (w j)) ->
  (1+fp32_u)^n*dc_abs_sum n w<=policy_overflow ->
  policy_finite (dc_fold w n) /\
  Rabs (fp32_word_real (dc_fold w n)-dc_real_sum n w)<=dc_gamma n*dc_abs_sum n w.
Proof.
  intros w n Words Room.
  destruct (policy_add_fold_error w (fun j=>fp32_word_real (w j)) (fun j=>Rabs (fp32_word_real (w j))) 0 0 n
    ltac:(lra) ltac:(lra) Words) as [F E].
  - intros;lra.
  - intros;rewrite Rminus_diag,Rabs_R0;lra.
  - unfold dc_abs_sum in Room;rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r;exact Room.
  - split;[exact F|].
    unfold dc_gamma,dc_abs_sum,dc_real_sum;rewrite Rplus_0_r,Rmult_1_r,Rmult_0_r,Rplus_0_r in E;exact E.
Qed.

(** ** 2. Taps carry pointwise errors *)

Lemma dc_sum_minus : forall n f g,policy_sum n f-policy_sum n g=policy_sum n (fun i=>f i-g i).
Proof. induction n as [|n IH];intros f g;cbn;[ring|rewrite <-IH;ring]. Qed.

Lemma ct_tap_close : forall a k o (f g e:nat->R),
  (forall i,(i<ax_in a)%nat -> Rabs (f i-g i)<=e i) ->
  Rabs (ct_tap a k o f-ct_tap a k o g)<=ct_tap a k o e.
Proof.
  intros a k o f g e Close;unfold ct_tap;rewrite dc_sum_minus.
  apply policy_sum_abs_le;intros i I.
  destruct (Nat.eqb _ _);[apply Close;exact I|rewrite Rminus_diag,Rabs_R0;lra].
Qed.

Lemma ct_tap_nonneg : forall a k o (e:nat->R),(forall i,(i<ax_in a)%nat -> 0<=e i) -> 0<=ct_tap a k o e.
Proof.
  intros a k o e Pos;unfold ct_tap;apply policy_sum_nonneg;intros i I.
  destruct (Nat.eqb _ _);[apply Pos;exact I|lra].
Qed.

(** ** 3. An FMA chain over perturbed operands *)

Definition dc_chain_envelope (a b:nat->Z) (K:nat) : R :=
  dc_gamma K*policy_product_abs a b K+INR K*(1+fp32_u)^K*policy_tiny.

Lemma dc_product_close : forall a A ea b B eb,
  Rabs (a-A)<=ea -> Rabs (b-B)<=eb ->
  Rabs (a*b-A*B)<=ea*Rabs b+(Rabs a+ea)*eb.
Proof.
  intros a A ea b B eb Ea Eb.
  replace (a*b-A*B) with ((a-A)*b+A*(b-B)) by ring.
  eapply Rle_trans;[apply Rabs_triang|rewrite !Rabs_mult].
  assert (RA:Rabs A<=Rabs a+ea).
  { replace A with (a-(a-A)) by ring.
    pose proof (Rabs_triang a (-(a-A))) as T;rewrite Rabs_Ropp in T.
    unfold Rminus at 1;lra. }
  pose proof (Rabs_pos b);pose proof (Rabs_pos (b-B));pose proof (Rabs_pos A).
  apply Rplus_le_compat;[apply Rmult_le_compat_r;lra|].
  apply Rmult_le_compat;lra.
Qed.

(** ** 4. Enumeration of the channel-tap products *)

Definition dc_flat (KH KW c kh kw:nat) : nat := (c*(KH*KW)+(kh*KW+kw))%nat.

Lemma dc_flat_sum : forall IC KH KW f,
  policy_sum (IC*(KH*KW)) f=
  policy_sum IC (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>f (dc_flat KH KW c kh kw)))).
Proof.
  intros IC KH KW f;rewrite policy_sum_split;apply policy_sum_ext;intros c _.
  rewrite policy_sum_split;apply policy_sum_ext;intros kh _.
  apply policy_sum_ext;intros kw _;reflexivity.
Qed.

Lemma dc_flat_onto : forall IC KH KW k,(k<IC*(KH*KW))%nat ->
  exists c kh kw,(c<IC)%nat /\ (kh<KH)%nat /\ (kw<KW)%nat /\ k=dc_flat KH KW c kh kw.
Proof.
  intros IC KH KW k K.
  assert (P:(0<KH*KW)%nat) by (destruct (KH*KW)%nat;lia).
  assert (PW:(0<KW)%nat) by (destruct KW;lia).
  set (r:=(k mod (KH*KW))%nat).
  exists (k/(KH*KW))%nat,(r/KW)%nat,(r mod KW)%nat.
  pose proof (Nat.div_mod_eq k (KH*KW)) as Dk.
  pose proof (Nat.mod_upper_bound k (KH*KW) ltac:(lia)) as Rk.
  pose proof (Nat.div_mod_eq r KW) as Dr.
  pose proof (Nat.mod_upper_bound r KW ltac:(lia)) as Rr.
  fold r in Dk,Rk.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[exact Rr|].
  unfold dc_flat;lia.
Qed.

(** ** 5. The 2-D chain and epilogue over approximate operands

    Any collapsed problem: a 2-D transposed convolution over [C] channels with
    exact operands [X] and [Wt], computed as an FMA chain over gathered words
    [a] of computed planes [P] (within [Ex] of [X]) and weight words [b]
    (within [Ew] of [Wt]), then [/ O] and [+ bias]. *)

Definition dc_output (K:nat) (a b:nat->Z) (Ow bias:Z) : Z :=
  policy_add (policy_divide (policy_fma_chain a b K) Ow) bias.

Definition dc_gather_envelope (ah aw:ct_axis) (Ex:nat->nat->nat->R) (oh ow c kh kw:nat) : R :=
  ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>Ex c h v)).

Definition dc_operand_envelope C KH KW (Ea Ew:nat->nat->nat->R) (a b:nat->Z) : R :=
  policy_sum C (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>
    Ea c kh kw*Rabs (fp32_word_real (b (dc_flat KH KW c kh kw)))+
    (Rabs (fp32_word_real (a (dc_flat KH KW c kh kw)))+Ea c kh kw)*Ew c kh kw))).

Definition dc_bound_gen C KH KW (Ea Ew:nat->nat->nat->R) (a b:nat->Z) (Ow bias:Z) (O:nat) : R :=
  let K:=(C*(KH*KW))%nat in
  let acc:=policy_fma_chain a b K in
  let q:=policy_divide acc Ow in
  (dc_chain_envelope a b K+dc_operand_envelope C KH KW Ea Ew a b)/INR O+
  fp32_u*Rabs (fp32_word_real acc/INR O)+policy_tiny+
  fp32_u*Rabs (fp32_word_real q+fp32_word_real bias).

Theorem dc_epilogue_error :
  forall C KH KW (ah aw:ct_axis) (P:nat->nat->nat->Z) (X Ex Wt Ew:nat->nat->nat->R)
    (a b:nat->Z) (Ow bias:Z) (O oh ow:nat),
  let K:=(C*(KH*KW))%nat in
  let acc:=policy_fma_chain a b K in
  let q:=policy_divide acc Ow in
  (0<O)%nat -> policy_finite Ow -> fp32_word_real Ow=INR O -> policy_finite bias ->
  (forall c h v,(c<C)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    Rabs (fp32_word_real (P c h v)-X c h v)<=Ex c h v) ->
  (forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    policy_finite (a (dc_flat KH KW c kh kw)) /\
    fp32_word_real (a (dc_flat KH KW c kh kw))=
      ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>fp32_word_real (P c h v)))) ->
  (forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    policy_finite (b (dc_flat KH KW c kh kw)) /\
    Rabs (fp32_word_real (b (dc_flat KH KW c kh kw))-Wt c kh kw)<=Ew c kh kw) ->
  (1+fp32_u)^K*policy_product_abs a b K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc/fp32_word_real Ow)<=policy_overflow ->
  Rabs (fp32_word_real q+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dc_output K a b Ow bias) /\
  Rabs (fp32_word_real (dc_output K a b Ow bias)-
    (ct2_output C KH KW ah aw X Wt 0 oh ow/INR O+fp32_word_real bias))<=
  dc_bound_gen C KH KW (dc_gather_envelope ah aw Ex oh ow) Ew a b Ow bias O.
Proof.
  intros C KH KW ah aw P X Ex Wt Ew a b Ow bias O oh ow K acc q
    O0 OwF OwV BiasF PX Gather Weights ChainRoom DivRoom AddRoom.
  set (A:=fun c kh kw=>ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>X c h v))).
  assert (EA:forall c kh kw,(c<C)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    Rabs (fp32_word_real (a (dc_flat KH KW c kh kw))-A c kh kw)<=dc_gather_envelope ah aw Ex oh ow c kh kw).
  { intros c kh kw Cc Kh Kw;rewrite (proj2 (Gather c kh kw Cc Kh Kw));unfold A,dc_gather_envelope.
    apply ct_tap_close;intros h H;apply ct_tap_close;intros v V;apply PX;assumption. }
  assert (Words:forall k,(k<K)%nat -> policy_finite (a k) /\ policy_finite (b k)).
  { intros k Kk;destruct (dc_flat_onto C KH KW k Kk) as [c [kh [kw [Cc [Kh [Kw ->]]]]]].
    split;[exact (proj1 (Gather c kh kw Cc Kh Kw))|exact (proj1 (Weights c kh kw Cc Kh Kw))]. }
  destruct (policy_fma_chain_error a b K Words ChainRoom) as [AccF AccE].
  fold acc in AccF,AccE.
  set (S2:=ct2_output C KH KW ah aw X Wt 0 oh ow).
  assert (Prod:Rabs (policy_product_sum a b K-S2)<=
    dc_operand_envelope C KH KW (dc_gather_envelope ah aw Ex oh ow) Ew a b).
  { assert (S2E:S2=policy_sum C (fun c=>policy_sum KH (fun kh=>policy_sum KW (fun kw=>A c kh kw*Wt c kh kw)))).
    { unfold S2,ct2_output;rewrite Rplus_0_l;apply policy_sum_ext;intros c _;apply policy_sum_ext;intros kh _.
      apply policy_sum_ext;intros kw _;unfold A;ring. }
    rewrite S2E;unfold policy_product_sum,K;rewrite dc_flat_sum.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros c Cc.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros kh Kh.
    rewrite dc_sum_minus;apply policy_sum_abs_le;intros kw Kw.
    apply dc_product_close;[apply EA;assumption|apply Weights;assumption]. }
  assert (AccS:Rabs (fp32_word_real acc-S2)<=
    dc_chain_envelope a b K+dc_operand_envelope C KH KW (dc_gather_envelope ah aw Ex oh ow) Ew a b).
  { pose proof (policy_abs_sub_triangle (fp32_word_real acc) (policy_product_sum a b K) S2).
    unfold dc_chain_envelope,dc_gamma;lra. }
  assert (ONZ:fp32_word_real Ow<>0) by (rewrite OwV;apply not_0_INR;lia).
  destruct (policy_transport_divide acc Ow S2 _ AccF OwF ONZ DivRoom AccS) as [QF QE].
  fold q in QF,QE.
  destruct (policy_transport_add_word q bias (S2/fp32_word_real Ow) _ QF BiasF AddRoom QE) as [OF OE].
  split;[exact OF|].
  unfold dc_output;fold K acc q.
  rewrite OwV,(Rabs_pos_eq (INR O)) in OE by (apply pos_INR).
  unfold dc_bound_gen;cbv zeta;fold K acc q.
  exact OE.
Qed.

(** ** 6. Uncropped taps: depth-summed input, tap-summed weights ([IC] channels) *)

Definition dc_input_sum (n:nat) (x:nat->nat->nat->nat->Z) (c h v:nat) : Z :=
  dc_fold (fun d=>x c d h v) n.
Definition dc_weight_sum (KD:nat) (w:nat->nat->nat->nat->Z) (c kh kw:nat) : Z :=
  dc_fold (fun kd=>w c kd kh kw) KD.

Definition dc_real4 (x:nat->nat->nat->nat->Z) : nat->nat->nat->nat->R :=
  fun c d h v=>fp32_word_real (x c d h v).

Definition dc_input_error (n:nat) (x:nat->nat->nat->nat->Z) (c h v:nat) : R :=
  dc_gamma n*dc_abs_sum n (fun d=>x c d h v).
Definition dc_weight_envelope (KD:nat) (w:nat->nat->nat->nat->Z) (c kh kw:nat) : R :=
  dc_gamma KD*dc_abs_sum KD (fun kd=>w c kd kh kw).

Definition dc_bound IC KD KH KW (ad ah aw:ct_axis) x w (a b:nat->Z) (Ow bias:Z) (O oh ow:nat) : R :=
  dc_bound_gen IC KH KW (dc_gather_envelope ah aw (dc_input_error (ax_in ad) x) oh ow)
    (dc_weight_envelope KD w) a b Ow bias O.

Theorem dc_collapse_fp32_error :
  forall IC KD KH KW (ad ah aw:ct_axis) (x w:nat->nat->nat->nat->Z) (a b:nat->Z) (Ow bias:Z) (O oh ow:nat),
  let n:=ax_in ad in
  let K:=(IC*(KH*KW))%nat in
  let acc:=policy_fma_chain a b K in
  let q:=policy_divide acc Ow in
  (0<O)%nat -> ct_covers ad O KD ->
  policy_finite Ow -> fp32_word_real Ow=INR O -> policy_finite bias ->
  (** input and weight words *)
  (forall c d h v,(c<IC)%nat -> (d<n)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat -> policy_finite (x c d h v)) ->
  (forall c kd kh kw,(c<IC)%nat -> (kd<KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat -> policy_finite (w c kd kh kw)) ->
  (** no overflow in the depth sums *)
  (forall c h v,(c<IC)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    (1+fp32_u)^n*dc_abs_sum n (fun d=>x c d h v)<=policy_overflow) ->
  (forall c kh kw,(c<IC)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    (1+fp32_u)^KD*dc_abs_sum KD (fun kd=>w c kd kh kw)<=policy_overflow) ->
  (** the gathered operands of the chain *)
  (forall c kh kw,(c<IC)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    policy_finite (a (dc_flat KH KW c kh kw)) /\
    fp32_word_real (a (dc_flat KH KW c kh kw))=
      ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>fp32_word_real (dc_input_sum n x c h v)))) ->
  (forall c kh kw,(c<IC)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    b (dc_flat KH KW c kh kw)=dc_weight_sum KD w c kh kw) ->
  (** no overflow in the chain, the division and the bias addition *)
  (1+fp32_u)^K*policy_product_abs a b K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc/fp32_word_real Ow)<=policy_overflow ->
  Rabs (fp32_word_real q+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dc_output K a b Ow bias) /\
  Rabs (fp32_word_real (dc_output K a b Ow bias)-
    ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow)<=
  dc_bound IC KD KH KW ad ah aw x w a b Ow bias O oh ow.
Proof.
  intros IC KD KH KW ad ah aw x w a b Ow bias O oh ow n K acc q
    O0 Cov OwF OwV BiasF XF WF XRoom WRoom Gather Weights ChainRoom DivRoom AddRoom.
  assert (Model:ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow=
    ct2_output IC KH KW ah aw (depth_sum_input n (dc_real4 x)) (tap_sum_weight KD (dc_real4 w)) 0 oh ow/INR O+
    fp32_word_real bias).
  { unfold n;rewrite ct_collapse_mean_no_crop by assumption;ring. }
  rewrite Model;unfold dc_bound.
  apply (dc_epilogue_error IC KH KW ah aw (dc_input_sum n x) (depth_sum_input n (dc_real4 x))
    (dc_input_error n x) (tap_sum_weight KD (dc_real4 w)) (dc_weight_envelope KD w)
    a b Ow bias O oh ow O0 OwF OwV BiasF);try assumption.
  - intros c h v C H V;apply dc_fold_error;[intros d D;apply XF;assumption|apply XRoom;assumption].
  - intros c kh kw C Kh Kw;rewrite (Weights c kh kw C Kh Kw);apply dc_fold_error;
      [intros kd Kd;apply WF;assumption|apply WRoom;assumption].
Qed.

(** ** 7. Cropped taps: one plane per depth tap ([IC * KD] channels)

    The plane of channel [c * KD + kd] is the FP32 sum from [+0], in depth
    order, of the input words whose depth reaches the output through tap
    [kd]; the other depths contribute [+0], which leaves the sum unchanged.
    The weights are the original words, so their error is zero.  This covers
    every padding, including L2 #13's [k = 3, s = 1, p = 1]. *)

Definition dc_masked (ad:ct_axis) (O KD:nat) (x:nat->nat->nat->nat->Z) (ch d h v:nat) : Z :=
  if ct_in_range ad O (ch mod KD)%nat d then x (ch/KD)%nat d h v else 0%Z.
Definition dc_plane_sum (ad:ct_axis) (O KD:nat) (x:nat->nat->nat->nat->Z) (ch h v:nat) : Z :=
  dc_fold (fun d=>dc_masked ad O KD x ch d h v) (ax_in ad).
Definition dc_plane_error (ad:ct_axis) (O KD:nat) (x:nat->nat->nat->nat->Z) (ch h v:nat) : R :=
  dc_gamma (ax_in ad)*dc_abs_sum (ax_in ad) (fun d=>dc_masked ad O KD x ch d h v).
Definition dc_weight_word (KD:nat) (w:nat->nat->nat->nat->Z) (ch kh kw:nat) : Z :=
  w (ch/KD)%nat (ch mod KD)%nat kh kw.

Definition dc_bound_cropped IC KD KH KW (ad ah aw:ct_axis) x (a b:nat->Z) (Ow bias:Z) (O oh ow:nat) : R :=
  dc_bound_gen (IC*KD) KH KW (dc_gather_envelope ah aw (dc_plane_error ad O KD x) oh ow)
    (fun _ _ _=>0) a b Ow bias O.

Lemma dc_flat_channel : forall IC KD ch,(0<KD)%nat -> (ch<IC*KD)%nat ->
  (ch/KD<IC)%nat /\ (ch mod KD<KD)%nat.
Proof.
  intros IC KD ch K C;split;[apply Nat.Div0.div_lt_upper_bound;lia|apply Nat.mod_upper_bound;lia].
Qed.

Theorem dc_collapse_cropped_fp32_error :
  forall IC KD KH KW (ad ah aw:ct_axis) (x w:nat->nat->nat->nat->Z) (a b:nat->Z) (Ow bias:Z) (O oh ow:nat),
  let n:=ax_in ad in
  let K:=((IC*KD)*(KH*KW))%nat in
  let acc:=policy_fma_chain a b K in
  let q:=policy_divide acc Ow in
  (0<O)%nat -> (0<KD)%nat ->
  policy_finite Ow -> fp32_word_real Ow=INR O -> policy_finite bias ->
  (forall c d h v,(c<IC)%nat -> (d<n)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat -> policy_finite (x c d h v)) ->
  (forall c kd kh kw,(c<IC)%nat -> (kd<KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat -> policy_finite (w c kd kh kw)) ->
  (forall ch h v,(ch<IC*KD)%nat -> (h<ax_in ah)%nat -> (v<ax_in aw)%nat ->
    (1+fp32_u)^n*dc_abs_sum n (fun d=>dc_masked ad O KD x ch d h v)<=policy_overflow) ->
  (forall ch kh kw,(ch<IC*KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    policy_finite (a (dc_flat KH KW ch kh kw)) /\
    fp32_word_real (a (dc_flat KH KW ch kh kw))=
      ct_tap ah kh oh (fun h=>ct_tap aw kw ow (fun v=>fp32_word_real (dc_plane_sum ad O KD x ch h v)))) ->
  (forall ch kh kw,(ch<IC*KD)%nat -> (kh<KH)%nat -> (kw<KW)%nat ->
    b (dc_flat KH KW ch kh kw)=dc_weight_word KD w ch kh kw) ->
  (1+fp32_u)^K*policy_product_abs a b K+(INR K+1)*(1+fp32_u)^K*policy_tiny<=policy_overflow ->
  Rabs (fp32_word_real acc/fp32_word_real Ow)<=policy_overflow ->
  Rabs (fp32_word_real q+fp32_word_real bias)<=policy_overflow ->
  policy_finite (dc_output K a b Ow bias) /\
  Rabs (fp32_word_real (dc_output K a b Ow bias)-
    ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow)<=
  dc_bound_cropped IC KD KH KW ad ah aw x a b Ow bias O oh ow.
Proof.
  intros IC KD KH KW ad ah aw x w a b Ow bias O oh ow n K acc q
    O0 KD0 OwF OwV BiasF XF WF XRoom Gather Weights ChainRoom DivRoom AddRoom.
  assert (Model:ct3_depth_mean IC KD KH KW ad ah aw (dc_real4 x) (dc_real4 w) (fp32_word_real bias) O oh ow=
    ct2_output (IC*KD) KH KW ah aw (collapse_input KD ad O (dc_real4 x)) (collapse_weight KD (dc_real4 w)) 0 oh ow/INR O+
    fp32_word_real bias).
  { rewrite ct_collapse_mean by assumption;ring. }
  rewrite Model;unfold dc_bound_cropped.
  apply (dc_epilogue_error (IC*KD) KH KW ah aw (dc_plane_sum ad O KD x) (collapse_input KD ad O (dc_real4 x))
    (dc_plane_error ad O KD x) (collapse_weight KD (dc_real4 w)) (fun _ _ _=>0)
    a b Ow bias O oh ow O0 OwF OwV BiasF);try assumption.
  - intros ch h v C H V;destruct (dc_flat_channel IC KD ch KD0 C) as [Cq Cr].
    assert (Exact:collapse_input KD ad O (dc_real4 x) ch h v=
      dc_real_sum (ax_in ad) (fun d=>dc_masked ad O KD x ch d h v)).
    { unfold collapse_input,ct_plane,dc_real_sum,dc_masked,dc_real4;apply policy_sum_ext;intros d _.
      destruct (ct_in_range _ _ _ _);[reflexivity|exact (eq_sym (proj2 policy_zero_finite))]. }
    rewrite Exact;apply dc_fold_error;[|apply XRoom;assumption].
    intros d D;unfold dc_masked;destruct (ct_in_range _ _ _ _);[apply XF;assumption|exact (proj1 policy_zero_finite)].
  - intros ch kh kw C Kh Kw;destruct (dc_flat_channel IC KD ch KD0 C) as [Cq Cr].
    rewrite (Weights ch kh kw C Kh Kw);unfold dc_weight_word,collapse_weight,dc_real4.
    split;[apply WF;assumption|rewrite Rminus_diag,Rabs_R0;lra].
Qed.
