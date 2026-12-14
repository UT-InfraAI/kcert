(** * The warp-shuffle schedule of the online row softmax (#1686).
    The kernel of [attention.online_softmax] gives one row to one block of [R] warps of [2^k] lanes. Thread
    [p = r * 2^k + c] (warp [r], lane [c]) folds packet [p] of the validated tree
    [(steps, lanes, rows2, width2) = (T, L, R, 2^k)] with [online_partial], so its pair [(pm p, ps p)] is the
    packet state of OnlineSoftmax.v. The two reductions over packets are

    - [k] butterfly rounds in each warp: in round [b] a lane combines its own value with the value of lane
      [c xor 2^b] ([shuffle_bfly]);
    - an ordered fold over the warps, of the values each warp's lane 0 wrote to shared memory. With one warp
      nothing is written, and a lane folds its own butterfly result ([shuffle_leader]).

    [shuffle_maximum] and [shuffle_total] are the two results in a lane, as words. Every lane's maximum is
    the attained row maximum, and every lane's sum satisfies [row_sum_budget] at [online_load T L R (2^k)],
    the load that [online_softmax_validate] checks for this tree ([shuffle_sum_budget]): a term passes
    [k <= 2^k - 1] butterfly additions where the column fold of OnlineSoftmax.v has at most [2^k - 1].

    The maximum fold over warps starts from the source's seed word, [-inf] or [-FLT_MAX]. On finite rows the
    seed does not matter; [shuffle_negative_infinity_row] is the all [-inf] row for each seed. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
 FloatingLogBound PolicySums PolicyOperations PolicySelection PolicyBracket PolicyTelescoping PolicySoftmaxWords.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail OnlineSoftmax ThreePass LogTail SpecialRows.
Open Scope R_scope.

(** ** Butterfly rounds *)
Definition shuffle_partner lane b := Nat.lxor lane (2^b).
Fixpoint shuffle_bfly (op:Z->Z->Z) rounds (v:nat->Z) (lane:nat) : Z :=
 match rounds with O=>v lane
 | S b=>op (shuffle_bfly op b v lane) (shuffle_bfly op b v (shuffle_partner lane b)) end.

Lemma shuffle_lxor_one : forall q,
 (Nat.lxor q 1=if Nat.even q then S q else Nat.pred q) /\ q=(2*(q/2)+if Nat.even q then 0 else 1)%nat.
Proof.
 intros q;destruct (Nat.even q) eqn:Parity.
 - apply Nat.even_spec in Parity as [m ->].
   split;[|rewrite Nat.mul_comm,Nat.div_mul by lia;lia].
   apply Nat.bits_inj;intros [|n];rewrite Nat.lxor_spec.
   + replace (S (2*m)) with (2*m+1)%nat by lia;rewrite Nat.testbit_even_0,Nat.testbit_odd_0;reflexivity.
   + replace (S (2*m)) with (2*m+1)%nat by lia;change (S n) with (Nat.succ n).
     rewrite (Nat.testbit_even_succ m n),(Nat.testbit_odd_succ m n) by lia;change (Nat.succ n) with (S n).
     replace (Nat.testbit 1 (S n)) with false by (cbn;rewrite Nat.bits_0;reflexivity).
     apply Bool.xorb_false_r.
 - assert (Odd:Nat.odd q=true) by (unfold Nat.odd;rewrite Parity;reflexivity).
   apply Nat.odd_spec in Odd as [m ->].
   split.
   + replace (Nat.pred (2*m+1)) with (2*m)%nat by lia.
     apply Nat.bits_inj;intros [|n];rewrite Nat.lxor_spec.
     * rewrite Nat.testbit_odd_0,Nat.testbit_even_0;reflexivity.
     * change (S n) with (Nat.succ n).
       rewrite (Nat.testbit_odd_succ m n),(Nat.testbit_even_succ m n) by lia;change (Nat.succ n) with (S n).
       replace (Nat.testbit 1 (S n)) with false by (cbn;rewrite Nat.bits_0;reflexivity).
       apply Bool.xorb_false_r.
   + replace ((2*m+1)/2)%nat with m;[lia|].
     apply Nat.div_unique with 1%nat;lia.
Qed.
Lemma shuffle_partner_block : forall lane b,(shuffle_partner lane b/2^b=Nat.lxor (lane/2^b) 1)%nat.
Proof.
 intros lane b;unfold shuffle_partner;rewrite <-!Nat.shiftr_div_pow2,Nat.shiftr_lxor;f_equal.
 rewrite Nat.shiftr_div_pow2;apply Nat.div_same;apply Nat.pow_nonzero;lia.
Qed.
Lemma shuffle_block_succ : forall lane b,(lane/2^S b=lane/2^b/2)%nat.
Proof. intros;rewrite Nat.Div0.div_div;f_equal;cbn [Nat.pow];lia. Qed.

(** A property [P b q w] of the combined value of block [q] (lanes [q 2^b .. q 2^b + 2^b - 1]) that the
    operation carries from two sibling blocks to their parent, in both operand orders, holds in every lane
    after every round. *)
Theorem shuffle_bfly_invariant : forall k op (P:nat->nat->Z->Prop) v,
 (forall lane,(lane<2^k)%nat->P 0%nat lane (v lane)) ->
 (forall b m a c,(S b<=k)%nat->(m<2^(k-S b))%nat->P b (2*m)%nat a->P b (2*m+1)%nat c->
   P (S b) m (op a c) /\ P (S b) m (op c a)) ->
 forall b lane,(b<=k)%nat->(lane<2^k)%nat->P b (lane/2^b)%nat (shuffle_bfly op b v lane).
Proof.
 intros k op P v Base Step b;induction b as [|b IH];intros lane B Lane.
 - cbn [shuffle_bfly];change (2^0)%nat with 1%nat;rewrite Nat.div_1_r;apply Base;exact Lane.
 - cbn [shuffle_bfly].
   assert (Pow:(2^k=2^S b*2^(k-S b))%nat) by (rewrite <-Nat.pow_add_r;f_equal;lia).
   assert (PowB:(2^b<>0)%nat) by (apply Nat.pow_nonzero;lia).
   assert (Block:(lane/2^S b<2^(k-S b))%nat) by (apply Nat.Div0.div_lt_upper_bound;lia).
   destruct (shuffle_lxor_one (lane/2^b)) as [Flip Split].
   rewrite <-shuffle_block_succ in Split.
   pose proof (shuffle_partner_block lane b) as Partner;rewrite Flip in Partner.
   assert (PartnerLane:(shuffle_partner lane b<2^k)%nat).
   { pose proof (Nat.div_mod (shuffle_partner lane b) (2^b) PowB) as D.
     pose proof (Nat.mod_upper_bound (shuffle_partner lane b) (2^b) PowB) as U.
     rewrite Partner in D.
     assert (PowS:(2^S b=2*2^b)%nat) by (cbn [Nat.pow];lia).
     rewrite PowS in Pow.
     destruct (Nat.even (lane/2^b));nia. }
   pose proof (IH lane ltac:(lia) Lane) as Own;pose proof (IH _ ltac:(lia) PartnerLane) as Other.
   rewrite Partner in Other.
   destruct (Nat.even (lane/2^b)).
   + rewrite Split in Own,Other.
     replace (2*(lane/2^S b)+0)%nat with (2*(lane/2^S b))%nat in Own by lia.
     replace (S (2*(lane/2^S b)+0)) with (2*(lane/2^S b)+1)%nat in Other by lia.
     apply (Step b _ _ _ B Block Own Other).
   + rewrite Split in Own,Other.
     replace (Nat.pred (2*(lane/2^S b)+1)) with (2*(lane/2^S b))%nat in Other by lia.
     apply (Step b _ _ _ B Block Other Own).
Qed.

Lemma shuffle_final_block : forall k lane,(lane<2^k)%nat -> (lane/2^k=0)%nat.
Proof. intros;apply Nat.div_small;assumption. Qed.
Lemma shuffle_block_split : forall (f:nat->R) b m,
 policy_sum (2^b) (fun j=>f (2*m*2^b+j)%nat)+policy_sum (2^b) (fun j=>f ((2*m+1)*2^b+j)%nat)=
 policy_sum (2^S b) (fun j=>f (m*2^S b+j)%nat).
Proof.
 intros f b m;replace (2^S b)%nat with (2^b+2^b)%nat by (cbn [Nat.pow];lia).
 rewrite policy_sum_add_range;f_equal;apply policy_sum_ext;intros j _;f_equal;nia.
Qed.

(** The butterfly maximum: finite, above every lane's input and attained. *)
Theorem shuffle_bfly_maximum : forall k v lane,(lane<2^k)%nat -> (forall j,(j<2^k)%nat->policy_finite (v j)) ->
 let M:=shuffle_bfly policy_max_step k v lane in
 policy_finite M /\ (forall j,(j<2^k)%nat->fp32_word_real (v j)<=fp32_word_real M) /\
 exists j,(j<2^k)%nat /\ fp32_word_real M=fp32_word_real (v j).
Proof.
 intros k v lane Lane Finite M.
 pose proof (shuffle_bfly_invariant k policy_max_step
  (fun b q w=>policy_finite w /\ (forall j,(j<2^b)%nat->fp32_word_real (v (q*2^b+j)%nat)<=fp32_word_real w) /\
    exists j,(j<2^b)%nat /\ fp32_word_real w=fp32_word_real (v (q*2^b+j)%nat)) v) as Invariant.
 cbv beta in Invariant.
 specialize (Invariant
  ltac:(intros l L;change (2^0)%nat with 1%nat;split;[apply Finite;exact L|split;
   [intros j J;replace (l*1+j)%nat with l by lia;lra|exists 0%nat;split;[lia|f_equal;f_equal;lia]]])).
 assert (Step:forall b m a c,(S b<=k)%nat->(m<2^(k-S b))%nat->
  (policy_finite a /\ (forall j,(j<2^b)%nat->fp32_word_real (v (2*m*2^b+j)%nat)<=fp32_word_real a) /\
    exists j,(j<2^b)%nat /\ fp32_word_real a=fp32_word_real (v (2*m*2^b+j)%nat)) ->
  (policy_finite c /\ (forall j,(j<2^b)%nat->fp32_word_real (v ((2*m+1)*2^b+j)%nat)<=fp32_word_real c) /\
    exists j,(j<2^b)%nat /\ fp32_word_real c=fp32_word_real (v ((2*m+1)*2^b+j)%nat)) ->
  forall w,policy_finite w -> fp32_word_real w=Rmax (fp32_word_real a) (fp32_word_real c) ->
  policy_finite w /\ (forall j,(j<2^S b)%nat->fp32_word_real (v (m*2^S b+j)%nat)<=fp32_word_real w) /\
    exists j,(j<2^S b)%nat /\ fp32_word_real w=fp32_word_real (v (m*2^S b+j)%nat)).
 { intros b m a c B MB [FA [UA [ja [JA EA]]]] [FC [UC [jc [JC EC]]]] w F Value.
   assert (Pow:(2^S b=2*2^b)%nat) by (cbn [Nat.pow];lia).
   pose proof (Rmax_l (fp32_word_real a) (fp32_word_real c));pose proof (Rmax_r (fp32_word_real a) (fp32_word_real c)).
   rewrite Pow;split;[exact F|split].
   - intros j J;destruct (Nat.lt_ge_cases j (2^b)) as [Low|High].
     + pose proof (UA j Low) as X;replace (2*m*2^b+j)%nat with (m*(2*2^b)+j)%nat in X by nia;lra.
     + pose proof (UC (j-2^b)%nat ltac:(lia)) as X.
       replace ((2*m+1)*2^b+(j-2^b))%nat with (m*(2*2^b)+j)%nat in X by nia;lra.
   - destruct (Rle_dec (fp32_word_real a) (fp32_word_real c)) as [Le|Gt].
     + exists (2^b+jc)%nat;split;[lia|].
       replace (m*(2*2^b)+(2^b+jc))%nat with ((2*m+1)*2^b+jc)%nat by nia.
       rewrite Value,Rmax_right by exact Le;exact EC.
     + exists ja;split;[lia|].
       replace (m*(2*2^b)+ja)%nat with (2*m*2^b+ja)%nat by nia.
       rewrite Value,Rmax_left by lra;exact EA. }
 specialize (Invariant ltac:(intros b m a c B MB HA HC;split;
  [destruct (policy_max_step_finite a c (proj1 HA) (proj1 HC)) as [F V];
   exact (Step b m a c B MB HA HC _ F V)
  |destruct (policy_max_step_finite c a (proj1 HC) (proj1 HA)) as [F V];rewrite Rmax_comm in V;
   exact (Step b m a c B MB HA HC _ F V)])).
 specialize (Invariant k lane ltac:(lia) Lane);rewrite shuffle_final_block in Invariant by exact Lane.
 exact Invariant.
Qed.

(** The butterfly sum of nonnegative words: [k] roundings on every path. *)
Theorem shuffle_bfly_word : forall k v lane lo hi a,(lane<2^k)%nat ->
 (forall j,(j<2^k)%nat->policy_word (v j) (lo j) (hi j) a) ->
 (1+fp32_u)^k*policy_sum (2^k) (fun j=>hi j+a)<=policy_overflow ->
 policy_word (shuffle_bfly policy_add k v lane) ((1-fp32_u)^k*policy_sum (2^k) lo)
  ((1+fp32_u)^k*policy_sum (2^k) hi) ((1+fp32_u)^k*(INR (2^k)*a)).
Proof.
 intros k v lane lo hi a Lane Terms Room.
 pose proof policy_u_range as U.
 pose proof (shuffle_bfly_invariant k policy_add (fun b q w=>
  policy_word w ((1-fp32_u)^b*policy_sum (2^b) (fun j=>lo (q*2^b+j)%nat))
   ((1+fp32_u)^b*policy_sum (2^b) (fun j=>hi (q*2^b+j)%nat)) ((1+fp32_u)^b*(INR (2^b)*a))) v) as Invariant.
 cbv beta in Invariant.
 assert (Base:forall l,(l<2^k)%nat->policy_word (v l) ((1-fp32_u)^0*policy_sum (2^0) (fun j=>lo (l*2^0+j)%nat))
   ((1+fp32_u)^0*policy_sum (2^0) (fun j=>hi (l*2^0+j)%nat)) ((1+fp32_u)^0*(INR (2^0)*a))).
 { intros l L;change (2^0)%nat with 1%nat;cbn [pow policy_sum INR].
   replace (l*1+0)%nat with l by lia.
   replace (1*(0+lo l)) with (lo l) by ring;replace (1*(0+hi l)) with (hi l) by ring;replace (1*(1*a)) with a by ring.
   apply Terms;exact L. }
 assert (Positive:forall j,(j<2^k)%nat->0<=hi j /\ 0<=a).
 { intros j J;destruct (policy_word_nonneg _ _ _ _ (Terms j J)) as [_ [O A]];split;lra. }
 assert (Step:forall b m x y,(S b<=k)%nat->(m<2^(k-S b))%nat->
  policy_word x ((1-fp32_u)^b*policy_sum (2^b) (fun j=>lo (2*m*2^b+j)%nat))
   ((1+fp32_u)^b*policy_sum (2^b) (fun j=>hi (2*m*2^b+j)%nat)) ((1+fp32_u)^b*(INR (2^b)*a)) ->
  policy_word y ((1-fp32_u)^b*policy_sum (2^b) (fun j=>lo ((2*m+1)*2^b+j)%nat))
   ((1+fp32_u)^b*policy_sum (2^b) (fun j=>hi ((2*m+1)*2^b+j)%nat)) ((1+fp32_u)^b*(INR (2^b)*a)) ->
  forall z,(z=policy_add x y \/ z=policy_add y x) ->
  policy_word z ((1-fp32_u)^S b*policy_sum (2^S b) (fun j=>lo (m*2^S b+j)%nat))
   ((1+fp32_u)^S b*policy_sum (2^S b) (fun j=>hi (m*2^S b+j)%nat)) ((1+fp32_u)^S b*(INR (2^S b)*a))).
 { intros b m x y B MB X Y z Value.
   assert (Bound:(1+fp32_u)^b*policy_sum (2^b) (fun j=>hi (2*m*2^b+j)%nat)+(1+fp32_u)^b*(INR (2^b)*a)+
     ((1+fp32_u)^b*policy_sum (2^b) (fun j=>hi ((2*m+1)*2^b+j)%nat)+(1+fp32_u)^b*(INR (2^b)*a))<=policy_overflow).
   { eapply Rle_trans;[|exact Room].
     replace (_+_) with ((1+fp32_u)^b*(policy_sum (2^S b) (fun j=>hi (m*2^S b+j)%nat+a))).
     2:{ rewrite policy_sum_plus,policy_sum_const,<-shuffle_block_split.
         replace (INR (2^S b)) with (INR (2^b)+INR (2^b)) by (rewrite <-plus_INR;f_equal;cbn [Nat.pow];lia);ring. }
     assert (Pow:(2^k=2^(k-S b)*2^S b)%nat) by (rewrite <-Nat.pow_add_r;f_equal;lia).
     assert (Part:policy_sum (2^S b) (fun j=>hi (m*2^S b+j)%nat+a)<=policy_sum (2^k) (fun j=>hi j+a)).
     { rewrite Pow,policy_sum_split.
       apply (policy_sum_term (2^(k-S b)) (fun i=>policy_sum (2^S b) (fun j=>hi (i*2^S b+j)%nat+a)) m MB).
       intros i I;apply policy_sum_nonneg;intros j J;destruct (Positive (i*2^S b+j)%nat ltac:(rewrite Pow;nia));lra. }
     assert (0<=policy_sum (2^S b) (fun j=>hi (m*2^S b+j)%nat+a)).
     { apply policy_sum_nonneg;intros j J;destruct (Positive (m*2^S b+j)%nat ltac:(rewrite Pow;nia));lra. }
     pose proof (policy_pow_ge_one fp32_u b ltac:(lra));pose proof (policy_pow_monotone fp32_u b k ltac:(lra) ltac:(lia)).
     apply Rmult_le_compat;lra. }
   rewrite <-!shuffle_block_split.
   replace (INR (2^S b)) with (INR (2^b)+INR (2^b)) by (rewrite <-plus_INR;f_equal;cbn [Nat.pow];lia).
   assert (Same:forall l1 l2 h1 h2 c,
    (1-fp32_u)^S b*(l1+l2)=(1-fp32_u)*((1-fp32_u)^b*l1+(1-fp32_u)^b*l2) /\
    (1+fp32_u)^S b*(h1+h2)=(1+fp32_u)*((1+fp32_u)^b*h1+(1+fp32_u)^b*h2) /\
    (1+fp32_u)^S b*((INR (2^b)+INR (2^b))*c)=(1+fp32_u)*((1+fp32_u)^b*(INR (2^b)*c)+(1+fp32_u)^b*(INR (2^b)*c)))
    by (intros;cbn [pow];repeat split;ring).
   destruct Value as [->| ->].
   - destruct (Same (policy_sum (2^b) (fun j=>lo (2*m*2^b+j)%nat)) (policy_sum (2^b) (fun j=>lo ((2*m+1)*2^b+j)%nat))
      (policy_sum (2^b) (fun j=>hi (2*m*2^b+j)%nat)) (policy_sum (2^b) (fun j=>hi ((2*m+1)*2^b+j)%nat)) a) as [-> [-> ->]].
     apply policy_word_add;[exact X|exact Y|lra].
   - destruct (Same (policy_sum (2^b) (fun j=>lo (2*m*2^b+j)%nat)) (policy_sum (2^b) (fun j=>lo ((2*m+1)*2^b+j)%nat))
      (policy_sum (2^b) (fun j=>hi (2*m*2^b+j)%nat)) (policy_sum (2^b) (fun j=>hi ((2*m+1)*2^b+j)%nat)) a) as [-> [-> ->]].
     rewrite (Rplus_comm ((1-fp32_u)^b*_)),(Rplus_comm ((1+fp32_u)^b*policy_sum _ _)).
     apply policy_word_add;[exact Y|exact X|lra]. }
 specialize (Invariant Base ltac:(intros b m x y B MB X Y;split;apply (Step b m x y B MB X Y);[left|right];reflexivity)
  k lane ltac:(lia) Lane).
 rewrite shuffle_final_block in Invariant by exact Lane;exact Invariant.
Qed.

(** ** The schedule *)
Definition shuffle_leader (R lane:nat) : nat := if Nat.eqb R 1 then lane else 0%nat.
Definition shuffle_maximum seed T L R k x lane :=
 policy_max_fold seed R (fun r=>shuffle_bfly policy_max_step k
  (fun c=>online_pm T L R (2^k) x (r*2^k+c)%nat) (shuffle_leader R lane)).
Definition shuffle_scaled seed T L R k x p :=
 policy_multiply (online_ps T L R (2^k) x p)
  (policy_exp (policy_subtract (online_pm T L R (2^k) x p) (shuffle_maximum seed T L R k x (p mod 2^k)%nat))).
Definition shuffle_total seed T L R k x lane :=
 policy_fold_add 0%Z R (fun r=>shuffle_bfly policy_add k
  (fun c=>shuffle_scaled seed T L R k x (r*2^k+c)%nat) (shuffle_leader R lane)).

Definition shuffle_lowest : Z := 4286578687.
Definition shuffle_seed seed := seed=policy_negative_infinity \/ seed=shuffle_lowest.
Lemma shuffle_lowest_finite : policy_finite shuffle_lowest /\ fp32_word_real shuffle_lowest=-fp32_max_real.
Proof.
 split;[split;[unfold floating_raw_valid,shuffle_lowest;cbn;lia|vm_compute;reflexivity]|].
 change (fp32_word_real shuffle_lowest) with (IZR (-16777215)*bpow radix2 104).
 rewrite <-IZR_Zpower by lia;rewrite <-mult_IZR;unfold fp32_max_real;rewrite <-opp_IZR;f_equal.
Qed.
Lemma shuffle_lowest_below : forall w,policy_finite w -> fp32_word_real shuffle_lowest<=fp32_word_real w.
Proof.
 intros w [Valid Finite];rewrite (proj2 shuffle_lowest_finite).
 pose proof (fp32_finite_magnitude_bound w Valid Finite) as Bound;apply Rabs_le_inv in Bound;lra.
Qed.
Lemma shuffle_packet_bound : forall R W2 r c,(r<R)%nat -> (c<W2)%nat -> (r*W2+c<R*W2)%nat.
Proof. intros;nia. Qed.
Lemma shuffle_leader_bound : forall R k lane,(lane<2^k)%nat -> (shuffle_leader R lane<2^k)%nat.
Proof. intros R k lane Lane;unfold shuffle_leader;destruct (Nat.eqb R 1);lia. Qed.

(** A maximum fold over finite words from either seed is their attained maximum. *)
Theorem shuffle_seed_maximum : forall seed n value,shuffle_seed seed -> (0<n)%nat ->
 (forall j,(j<n)%nat->policy_finite (value j)) ->
 policy_finite (policy_max_fold seed n value) /\
 (forall j,(j<n)%nat->fp32_word_real (value j)<=fp32_word_real (policy_max_fold seed n value)) /\
 exists j,(j<n)%nat /\ fp32_word_real (policy_max_fold seed n value)=fp32_word_real (value j).
Proof.
 intros seed n value [->| ->] N Finite;[apply policy_max_fold_negative_infinity;assumption|].
 destruct (policy_max_fold_finite n shuffle_lowest value (proj1 shuffle_lowest_finite) Finite) as [F [_ [Upper Attained]]].
 split;[exact F|split;[exact Upper|]].
 destruct Attained as [Same|Attained];[|exact Attained].
 exists 0%nat;split;[exact N|].
 pose proof (Upper 0%nat N);pose proof (shuffle_lowest_below _ (Finite 0%nat N));lra.
Qed.

Theorem shuffle_maximum_exact : forall seed T' L' R' k x lane,
 let T:=S T' in let L:=S L' in let R:=S R' in let W2:=(2^k)%nat in
 shuffle_seed seed -> (lane<W2)%nat ->
 online_row_finite (online_width T L R W2) x ->
 online_high L T'<=2 -> online_absolute L T T'<=1 -> INR (L*T)<=1048576 -> (1+fp32_u)^(S L)<=2 ->
 row_maximum (online_width T L R W2) x (shuffle_maximum seed T L R k x lane).
Proof.
 intros seed T' L' R' k x lane T L R W2 Seed Lane Finite High Absolute Count Grow.
 assert (W0:(0<W2)%nat) by (unfold W2;lia).
 pose proof (Nat.succ_pred W2 ltac:(lia)) as WS.
 pose proof (online_maximum_exact T' L' R' (Nat.pred W2) x) as Online.
 rewrite WS in Online;specialize (Online Finite High Absolute Count Grow);cbv zeta in Online.
 fold T L R in Online;destruct Online as [MF [Packets [Below [i [I Attained]]]]].
 set (O:=online_maximum T L R W2 x) in *.
 assert (Warp:forall r,(r<R)%nat->
  let w:=shuffle_bfly policy_max_step k (fun c=>online_pm T L R W2 x (r*W2+c)%nat) (shuffle_leader R lane) in
  policy_finite w /\ (forall c,(c<W2)%nat->fp32_word_real (online_pm T L R W2 x (r*W2+c)%nat)<=fp32_word_real w) /\
  exists c,(c<W2)%nat /\ fp32_word_real w=fp32_word_real (online_pm T L R W2 x (r*W2+c)%nat)).
 { intros r Rr;apply (shuffle_bfly_maximum k (fun c=>online_pm T L R W2 x (r*W2+c)%nat)).
   - apply shuffle_leader_bound;exact Lane.
   - intros c Cc;fold W2 in Cc;apply Packets;nia. }
 destruct (shuffle_seed_maximum seed R (fun r=>shuffle_bfly policy_max_step k
   (fun c=>online_pm T L R W2 x (r*W2+c)%nat) (shuffle_leader R lane)) Seed ltac:(unfold R;lia)
   ltac:(intros r Rr;apply (Warp r Rr))) as [F [Upper [r0 [R0 Value]]]].
 change (policy_max_fold seed R (fun r=>shuffle_bfly policy_max_step k
   (fun c=>online_pm T L R W2 x (r*W2+c)%nat) (shuffle_leader R lane))) with (shuffle_maximum seed T L R k x lane) in *.
 set (M:=shuffle_maximum seed T L R k x lane) in *.
 (* the packet maxima are the same family, so both maxima have the same value *)
 assert (Le:fp32_word_real M<=fp32_word_real O).
 { destruct (Warp r0 R0) as [_ [_ [c [Cc Same]]]];rewrite Value,Same;apply Packets;nia. }
 assert (PacketM:forall p,(p<R*W2)%nat->fp32_word_real (online_pm T L R W2 x p)<=fp32_word_real M).
 { intros p P;pose proof (Nat.div_mod p W2 ltac:(lia)) as PW;pose proof (Nat.mod_upper_bound p W2 ltac:(lia)) as CW.
   assert (RW:(p/W2<R)%nat) by (apply Nat.Div0.div_lt_upper_bound;nia).
   destruct (Warp (p/W2)%nat RW) as [_ [Bound _]];pose proof (Bound (p mod W2)%nat CW) as B.
   replace ((p/W2)*W2+p mod W2)%nat with p in B by nia.
   pose proof (Upper (p/W2)%nat RW);lra. }
 assert (Ge:fp32_word_real O<=fp32_word_real M).
 { destruct (online_index_decompose T L R W2 i ltac:(unfold L;lia) W0 ltac:(unfold R;lia) I)
    as [j [r [c [l [J [Rr [Cc [Ll Index]]]]]]]].
   destruct (online_partial_invariant T L (online_columns L R W2) x (r*W2+c) T' ltac:(unfold L;lia) ltac:(unfold T;lia)
    ltac:(intros j' l' J' Lane';apply Finite;apply online_index_bound;[unfold T;lia|nia|exact Lane'])
    High Absolute Count Grow) as [_ [Own _]].
   pose proof (Own j l ltac:(unfold T in J;lia) Ll) as B;rewrite <-Index in B.
   change (fst (online_partial L (online_columns L R W2) x (r*W2+c) (S T'))) with (online_pm T L R W2 x (r*W2+c)%nat) in B.
   pose proof (PacketM (r*W2+c)%nat ltac:(nia));lra. }
 assert (Same:fp32_word_real M=fp32_word_real O) by lra.
 split;[exact F|split].
 - intros j J;rewrite Same;apply Below;exact J.
 - exists i;split;[exact I|rewrite Same;exact Attained].
Qed.

Lemma shuffle_rounds_small : forall k,(k<=Nat.pred (2^k))%nat.
Proof. intros k;pose proof (Nat.pow_gt_lin_r 2 k ltac:(lia));lia. Qed.

(** ** The row sum of the schedule, at the load of the validated tree *)
Theorem shuffle_sum_budget : forall seed T L R k kappa x lane,
 shuffle_seed seed -> (lane<2^k)%nat ->
 (0<T)%nat -> (0<L)%nat -> (0<R)%nat -> (Z.of_nat (L*T)<=1048576)%Z -> (Z.of_nat (R*2^k)<=1048576)%Z ->
 INR (online_width T L R (2^k))<=exp (INR kappa) -> online_load T L R (2^k) kappa<=1/4 ->
 row_finite (online_width T L R (2^k)) x ->
 row_sum_budget (online_width T L R (2^k)) x (shuffle_maximum seed T L R k x lane) (shuffle_total seed T L R k x lane)
  (INR kappa) (online_load T L R (2^k) kappa).
Proof.
 intros seed T L R k kappa x lane Seed Lane T0 L0 R0 LT RW Width Load Finite.
 destruct T as [|T'];[lia|];destruct L as [|L'];[lia|];destruct R as [|R'];[lia|].
 set (W2:=(2^k)%nat) in *.
 assert (W0:(0<W2)%nat) by lia.
 pose proof (Nat.succ_pred W2 ltac:(lia)) as WS.
 set (W2':=Nat.pred W2) in *.
 pose proof (online_budget_facts_hold T' L' R' W2' kappa LT ltac:(rewrite WS;exact RW) ltac:(rewrite WS;exact Load)) as Facts.
 unfold online_budget_facts in Facts;rewrite WS in Facts;cbv zeta in Facts.
 set (T:=S T') in *;set (L:=S L') in *;set (R:=S R') in *.
 destruct Facts as [Split [A0 [High [Absolute [Count [Combine [Grow [GrowR [GrowW [Mid [HiOne [HiA SumAbs]]]]]]]]]]]].
 pose proof online_constants as [[U0 U1] [[V0 V1] [[B0 B1] [E0 E1]]]].
 pose proof (fun l Ll=>shuffle_maximum_exact seed T' L' R' k x l Seed Ll Finite High Absolute Count Grow) as Maximum.
 cbv zeta in Maximum;fold T L R W2 in Maximum.
 pose proof (Maximum lane Lane) as Max;pose proof Max as [MF [Below [i0 [I0 Attained]]]].
 set (M:=shuffle_maximum seed T L R k x lane) in *.
 set (mu:=fp32_word_real M) in *.
 assert (SameMax:forall l,(l<W2)%nat->fp32_word_real (shuffle_maximum seed T L R k x l)=mu).
 { intros l Ll;destruct (Maximum l Ll) as [_ [Bl [i1 [I1 At1]]]].
   pose proof (Below i1 I1);pose proof (Bl i0 I0);lra. }
 set (C:=online_columns L R W2).
 destruct (online_scaled_factors L T' High) as [[SL0 SL1] [SH0 SH1]].
 destruct (online_term_absolute_range L T T' Absolute Count) as [A4lo A4hi].
 set (A4:=online_term_absolute L T T') in *.
 set (DP:=fun p=>online_packet (online_lower_weight x mu) L C p T).
 set (UP:=fun p=>online_packet (online_upper_weight x mu) L C p T).
 assert (DPos:forall p,0<=DP p) by (intros;apply online_packet_nonneg;intros;left;apply exp_pos).
 assert (UPos:forall p,0<=UP p) by (intros;apply online_packet_nonneg;intros;left;apply exp_pos).
 assert (UBound:forall p,(p<R*W2)%nat->UP p<=1048576).
 { intros p P;assert (BelowM:forall j l,(j<T)%nat->(l<L)%nat->fp32_word_real (x (j*C+p*L+l)%nat)<=mu).
   { intros j l J Ll;apply Below;apply online_index_bound;assumption. }
   pose proof (online_packet_bounded x mu L C p T BelowM);pose proof (online_count_bound L T T ltac:(lia));
   unfold UP;lra. }
 assert (Scaled:forall p,(p<R*W2)%nat->policy_word (shuffle_scaled seed T L R k x p)
   (online_scaled_low L T'*DP p) (online_scaled_high L T'*UP p) A4).
 { intros p P;pose proof (Nat.mod_upper_bound p W2 ltac:(lia)) as CW.
   destruct (Maximum (p mod W2)%nat CW) as [MpF _].
   pose proof (online_scaled_word_at T' L' R' W2' x p (shuffle_maximum seed T L R k x (p mod W2)%nat)) as Word.
   rewrite WS in Word;cbv zeta in Word;fold T L R in Word.
   specialize (Word Finite High Absolute Count Grow P MpF).
   rewrite (SameMax _ CW) in Word;apply Word.
   (* the packet maximum is attained by an element of the row *)
   destruct (online_partial_invariant T L C x p T' ltac:(unfold L;lia) ltac:(unfold T;lia)
    ltac:(intros j l J Ll;apply Finite;apply online_index_bound;[unfold T;lia|exact P|exact Ll])
    High Absolute Count Grow) as [_ [_ [[j [l [J [Ll Value]]]] _]]].
   change (fst (online_partial L C x p (S T'))) with (online_pm T L R W2 x p) in Value.
   rewrite <-Value;apply Below;apply online_index_bound;[unfold T;lia|exact P|exact Ll]. }
 (* the butterfly in one warp *)
 pose proof (shuffle_rounds_small k) as Kw;fold W2 W2' in Kw.
 pose proof (policy_pow_ge_one fp32_u k ltac:(lra)) as GK1.
 pose proof (policy_pow_monotone fp32_u k W2' ltac:(lra) Kw) as GKW.
 assert (GW:(1+fp32_u)^W2'<=2) by (pose proof (policy_pow_monotone fp32_u W2' W2 ltac:(lra) ltac:(lia));lra).
 pose proof (policy_pow_antitone fp32_u k W2' ltac:(lra) Kw) as QKW.
 pose proof (policy_pow_lower_range fp32_u k ltac:(lra)) as QK.
 pose proof (policy_pow_lower_range fp32_u W2' ltac:(lra)) as QW.
 pose proof (policy_pow_ge_one fp32_u R' ltac:(lra)) as GR1.
 assert (GR:(1+fp32_u)^R'<=2) by (pose proof (policy_pow_monotone fp32_u R' R ltac:(lra) ltac:(unfold R;lia));lra).
 pose proof (policy_pow_lower_range fp32_u R' ltac:(lra)) as QR.
 assert (RWI:INR R*INR W2<=1048576) by (rewrite <-mult_INR;exact Combine).
 assert (R1:1<=INR R) by (change 1 with (INR 1);apply le_INR;unfold R;lia).
 assert (W1:1<=INR W2) by (change 1 with (INR 1);apply le_INR;lia).
 assert (WCount:INR W2<=1048576) by nra.
 set (SD:=fun r=>policy_sum W2 (fun c=>DP (r*W2+c)%nat)).
 set (SU:=fun r=>policy_sum W2 (fun c=>UP (r*W2+c)%nat)).
 set (KL:=(1-fp32_u)^k*online_scaled_low L T').
 set (KH:=(1+fp32_u)^k*online_scaled_high L T').
 set (AT:=(1+fp32_u)^k*(INR W2*A4)).
 assert (SU0:forall r,0<=SU r) by (intros;apply policy_sum_nonneg;intros;apply UPos).
 assert (SU1:forall r,(r<R)%nat->SU r<=INR W2*1048576).
 { intros r Rr;apply policy_sum_bounded;intros c Cc;apply UBound;apply shuffle_packet_bound;assumption. }
 assert (KHRange:0<=KH<=6).
 { unfold KH;split;[apply Rmult_le_pos;lra|apply Rle_trans with (2*3);[apply Rmult_le_compat;lra|lra]]. }
 assert (ATRange:0<=AT<=2*(INR W2*4)).
 { unfold AT;assert (0<=INR W2*A4<=INR W2*4) by (split;[apply Rmult_le_pos;lra|apply Rmult_le_compat_l;lra]).
   split;[apply Rmult_le_pos;lra|apply Rmult_le_compat;lra]. }
 assert (Warp:forall r,(r<S R')%nat->policy_word (shuffle_bfly policy_add k
   (fun c=>shuffle_scaled seed T L R k x (r*W2+c)%nat) (shuffle_leader R lane)) (KL*SD r) (KH*SU r) AT).
 { intros r Rr;fold R in Rr.
   pose proof (shuffle_bfly_word k (fun c=>shuffle_scaled seed T L R k x (r*W2+c)%nat) (shuffle_leader R lane)
    (fun c=>online_scaled_low L T'*DP (r*W2+c)%nat) (fun c=>online_scaled_high L T'*UP (r*W2+c)%nat) A4
    (shuffle_leader_bound R k lane Lane) (fun c Cc=>Scaled (r*W2+c)%nat (shuffle_packet_bound R W2 r c Rr Cc))) as Word.
   fold W2 in Word;rewrite policy_sum_plus,!policy_sum_scale,policy_sum_const in Word.
   fold (SD r) (SU r) in Word.
   assert (Room:(1+fp32_u)^k*(online_scaled_high L T'*SU r+INR W2*A4)<=policy_overflow).
   { replace ((1+fp32_u)^k*(online_scaled_high L T'*SU r+INR W2*A4)) with (KH*SU r+AT) by (unfold KH,AT;ring).
     assert (KH*SU r<=6*(INR W2*1048576)) by (apply Rmult_le_compat;[lra|apply SU0|lra|apply SU1;exact Rr]).
     unfold policy_overflow;nra. }
   specialize (Word Room).
   eapply policy_word_weaken;[exact Word|unfold KL;split;[|right;ring]|unfold KH;right;ring|unfold AT;right;ring].
   apply Rmult_le_pos;[apply Rmult_le_pos;lra|apply policy_sum_nonneg;intros;apply DPos]. }
 assert (Overflow:(1+fp32_u)^R'*policy_sum (S R') (fun r=>KH*SU r+AT)<=policy_overflow).
 { assert (Each:forall r,(r<S R')%nat->KH*SU r+AT<=INR W2*(6*1048576+8)).
   { intros r Rr;assert (KH*SU r<=6*(INR W2*1048576)) by (apply Rmult_le_compat;[lra|apply SU0|lra|apply SU1;exact Rr]).
     nra. }
   pose proof (policy_sum_bounded (S R') (fun r=>KH*SU r+AT) _ Each) as Total;fold R in Total|-*.
   assert (INR R*(INR W2*(6*1048576+8))<=1048576*(6*1048576+8)) by (rewrite <-Rmult_assoc;apply Rmult_le_compat_r;lra).
   assert (0<=policy_sum R (fun r=>KH*SU r+AT)).
   { apply policy_sum_nonneg;intros r Rr;pose proof (Rmult_le_pos KH (SU r) ltac:(lra) (SU0 r));lra. }
   assert ((1+fp32_u)^R'*policy_sum R (fun r=>KH*SU r+AT)<=2*(1048576*(6*1048576+8))) by (apply Rmult_le_compat;lra).
   unfold policy_overflow;lra. }
 pose proof (policy_fold_add_zero_word R' _ (fun r=>KL*SD r) (fun r=>KH*SU r) (fun _=>AT) Warp Overflow) as Fold.
 fold R in Fold;rewrite !policy_sum_scale,policy_sum_const in Fold.
 change (policy_fold_add 0%Z R (fun r=>shuffle_bfly policy_add k
   (fun c=>shuffle_scaled seed T L R k x (r*W2+c)%nat) (shuffle_leader R lane)))
  with (shuffle_total seed T L R k x lane) in Fold.
 assert (Rows:forall w,policy_sum R (fun r=>policy_sum W2 (fun c=>online_packet w L C (r*W2+c)%nat T))=
  policy_sum (online_width T L R W2) w).
 { intros w;rewrite <-(online_reindex w T L R W2);fold C.
   exact (policy_sum_swap R W2 (fun r c=>online_packet w L C (r*W2+c)%nat T)). }
 unfold SD,SU,DP,UP in Fold;rewrite !Rows in Fold.
 split;[exact Max|].
 split;[exact Width|split;[apply pos_INR|split;[exact Load|]]].
 exists (INR (online_exponentials T)*policy_exp_relative+INR (online_roundings T L R W2)*fp32_u), (online_sum_low L R W2 T'),
  (online_sum_high L R W2 T'), (online_sum_absolute L R W2 T).
 refine (conj Split (conj A0 (conj Mid (conj HiOne (conj HiA (conj SumAbs _)))))).
 fold mu.
 unfold online_sum_low,online_sum_high,online_sum_absolute.
 change (Nat.pred R) with R';change (Nat.pred T) with T';fold W2' A4.
 change (row_lower x mu) with (online_lower_weight x mu);change (row_upper x mu) with (online_upper_weight x mu).
 set (Dl:=policy_sum (online_width T L R W2) (online_lower_weight x mu)) in *.
 set (Uh:=policy_sum (online_width T L R W2) (online_upper_weight x mu)) in *.
 assert (Dl0:0<=Dl) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 assert (Uh0:0<=Uh) by (apply policy_sum_nonneg;intros;left;apply exp_pos).
 eapply policy_word_weaken;[exact Fold| | |].
 - unfold KL.
   assert (Rest:0<=(1-fp32_u)^R'*online_scaled_low L T'*Dl) by (apply Rmult_le_pos;[apply Rmult_le_pos;lra|exact Dl0]).
   replace ((1-fp32_u)^W2'*((1-fp32_u)^R'*online_scaled_low L T')*Dl) with
    ((1-fp32_u)^W2'*((1-fp32_u)^R'*online_scaled_low L T'*Dl)) by ring.
   replace ((1-fp32_u)^R'*((1-fp32_u)^k*online_scaled_low L T'*Dl)) with
    ((1-fp32_u)^k*((1-fp32_u)^R'*online_scaled_low L T'*Dl)) by ring.
   split;[apply Rmult_le_pos;lra|apply Rmult_le_compat_r;lra].
 - unfold KH.
   assert (Rest:0<=(1+fp32_u)^R'*online_scaled_high L T'*Uh) by (apply Rmult_le_pos;[apply Rmult_le_pos;lra|exact Uh0]).
   replace ((1+fp32_u)^W2'*((1+fp32_u)^R'*online_scaled_high L T')*Uh) with
    ((1+fp32_u)^W2'*((1+fp32_u)^R'*online_scaled_high L T'*Uh)) by ring.
   replace ((1+fp32_u)^R'*((1+fp32_u)^k*online_scaled_high L T'*Uh)) with
    ((1+fp32_u)^k*((1+fp32_u)^R'*online_scaled_high L T'*Uh)) by ring.
   apply Rmult_le_compat_r;lra.
 - unfold AT.
   assert (Rest:0<=INR W2*((1+fp32_u)^R'*(INR R*A4))).
   { apply Rmult_le_pos;[lra|apply Rmult_le_pos;[lra|apply Rmult_le_pos;lra]]. }
   replace ((1+fp32_u)^R'*(INR R*((1+fp32_u)^k*(INR W2*A4)))) with
    ((1+fp32_u)^k*(INR W2*((1+fp32_u)^R'*(INR R*A4)))) by ring.
   apply Rmult_le_compat_r;lra.
Qed.

(** ** Rows of [-inf]
    With seed [-inf] the row maximum stays [-inf] and the rescale exponent is [-inf - (-inf)], so the sum is
    NaN. With seed [-FLT_MAX] every scaled mass is [+0 * exp (-inf) = +0] and the sum is [+0]. *)
Lemma shuffle_bfly_constant : forall op c k v lane,(lane<2^k)%nat -> op c c=c ->
 (forall j,(j<2^k)%nat->v j=c) -> shuffle_bfly op k v lane=c.
Proof.
 intros op c k v lane Lane Op All.
 refine (shuffle_bfly_invariant k op (fun _ _ w=>w=c) v All _ k lane (le_n k) Lane).
 intros b m a d _ _ -> ->;split;exact Op.
Qed.
Lemma shuffle_lowest_words :
 policy_max_step shuffle_lowest policy_negative_infinity=shuffle_lowest /\
 policy_subtract policy_negative_infinity shuffle_lowest=policy_negative_infinity /\
 policy_exp policy_negative_infinity=0%Z /\ policy_multiply 0 0=0%Z.
Proof. vm_compute;repeat split. Qed.
Definition shuffle_infinite_total seed := if Z.eqb seed shuffle_lowest then 0%Z else special_nan.
Theorem shuffle_negative_infinity_row : forall seed T L R k x lane,
 shuffle_seed seed -> (lane<2^k)%nat -> (0<T)%nat -> (0<L)%nat -> (0<R)%nat ->
 special_negative_infinity_row (online_width T L R (2^k)) x ->
 shuffle_maximum seed T L R k x lane=seed /\ shuffle_total seed T L R k x lane=shuffle_infinite_total seed.
Proof.
 intros seed T L R k x lane Seed Lane T0 L0 R0 All.
 destruct special_words as [Max [Sub [ExpA [_ [Add0 [AddN [Add00 [_ [Mul0N _]]]]]]]]].
 destruct shuffle_lowest_words as [MaxL [SubL [ExpL MulL]]].
 assert (W0:(0<2^k)%nat) by lia.
 assert (Packet:forall p,(p<R*2^k)%nat->online_partial L (online_columns L R (2^k)) x p T=(policy_negative_infinity,0%Z)).
 { intros p P;apply online_partial_negative_infinity;intros j l J Ll;apply All;apply online_index_bound;assumption. }
 assert (Warps:forall n l,(l<2^k)%nat->(n<=R)%nat->
  policy_max_fold seed n (fun r=>shuffle_bfly policy_max_step k
   (fun c=>online_pm T L R (2^k) x (r*2^k+c)%nat) (shuffle_leader R l))=seed).
 { intros n l Ll;induction n as [|n IH];intros N;cbn [policy_max_fold];[reflexivity|].
   rewrite IH by lia.
   rewrite (shuffle_bfly_constant policy_max_step policy_negative_infinity k _ _ (shuffle_leader_bound R k l Ll) Max)
    by (intros j J;unfold online_pm;rewrite Packet by nia;reflexivity).
   destruct Seed as [->| ->];[exact Max|exact MaxL]. }
 assert (Maximum:forall l,(l<2^k)%nat->shuffle_maximum seed T L R k x l=seed) by (intros l Ll;apply Warps;[exact Ll|lia]).
 split;[apply Maximum;exact Lane|].
 assert (Scaled:forall p,(p<R*2^k)%nat->shuffle_scaled seed T L R k x p=shuffle_infinite_total seed).
 { intros p P;unfold shuffle_scaled;rewrite Maximum by (apply Nat.mod_upper_bound;lia).
   unfold online_ps,online_pm;rewrite Packet by exact P;cbn [fst snd].
   destruct Seed as [->| ->];[rewrite Sub,ExpA;exact Mul0N|rewrite SubL,ExpL;exact MulL]. }
 assert (Same:policy_add (shuffle_infinite_total seed) (shuffle_infinite_total seed)=shuffle_infinite_total seed)
  by (destruct Seed as [->| ->];[exact AddN|exact Add00]).
 assert (Warp:forall r,(r<R)%nat->shuffle_bfly policy_add k (fun c=>shuffle_scaled seed T L R k x (r*2^k+c)%nat)
   (shuffle_leader R lane)=shuffle_infinite_total seed).
 { intros r Rr;apply shuffle_bfly_constant;[apply shuffle_leader_bound;exact Lane|exact Same|].
   intros j J;apply Scaled;nia. }
 unfold shuffle_total;destruct Seed as [->| ->].
 - apply (special_add_nan R _ R0);intros j J;rewrite Warp by exact J;reflexivity.
 - apply (special_add_zero R);intros j J;rewrite Warp by exact J;reflexivity.
Qed.
