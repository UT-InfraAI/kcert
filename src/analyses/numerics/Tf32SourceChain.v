(** * Error of the declared sequential TF32 source chain (#366).
    The source accumulates [n] single-rounding FP32 FMAs from [+0]. Under a
    norm bound that excludes overflow, the result is finite and within
    [accumulation_error_budget n 2^24 2^148 T] units of [2^-298] of the exact
    sum of the products. Units of [2^-298] make every FP32 product exact. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.numerics Require Import FloatingUnits FloatingArithmetic FlocqBridge FloatingComputeBridge FloatingExpInput
 FloatingApproxRounding.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
Import ListNotations.

Definition tf32_source_budget steps norm := accumulation_error_budget steps 16777216 (2^148) norm.
Lemma IZR_pow2 : forall e,(0<=e)%Z -> IZR (2^e)=bpow radix2 e.
Proof. intros e H;rewrite <-(IZR_Zpower radix2) by exact H;f_equal;destruct e;try reflexivity;lia. Qed.

Lemma fp32_units_real : forall raw units,floating_finite_units Binary32 raw=Some units ->
  reference_finite Binary32 (reference_from_bits Binary32 raw)=true /\
  fp32_word_real raw=(IZR units*bpow radix2 (-149))%R.
Proof. intros raw units H;exact (finite_units_reference Binary32 raw units H). Qed.

(** One FMA in integer units: [2^24*|next-(acc+product)| <= |acc+product| + 2^24*2^148]. *)
Theorem fp32_fma_word_units : forall a b c ua ub uc,
  floating_finite_units Binary32 a=Some ua -> floating_finite_units Binary32 b=Some ub ->
  floating_finite_units Binary32 c=Some uc ->
  (Z.abs (ua*ub+2^149*uc)<=2^425)%Z ->
  exists un,floating_finite_units Binary32 (fp32_fma_word a b c)=Some un /\
  (16777216*Z.abs (2^149*un-(2^149*uc+ua*ub))<=Z.abs (2^149*uc+ua*ub)+16777216*2^148)%Z.
Proof.
  intros a b c ua ub uc Ha Hb Hc Bound.
  destruct (fp32_units_real a ua Ha) as [Fa Ra];destruct (fp32_units_real b ub Hb) as [Fb Rb].
  destruct (fp32_units_real c uc Hc) as [Fc Rc].
  set (N:=(ua*ub+2^149*uc)%Z) in *.
  assert (Value:(fp32_word_real a*fp32_word_real b+fp32_word_real c=IZR N*bpow radix2 (-298))%R).
  { rewrite Ra,Rb,Rc;unfold N;rewrite plus_IZR,!mult_IZR.
    assert (H1:bpow radix2 (-298)=(bpow radix2 (-149)*bpow radix2 (-149))%R) by (rewrite <-bpow_plus;reflexivity).
    assert (H2:(IZR (2^149)*bpow radix2 (-149)=1)%R) by (rewrite IZR_pow2 by lia;rewrite <-bpow_plus;reflexivity).
    rewrite H1;set (p:=bpow radix2 (-149)) in *.
    transitivity (IZR ua*IZR ub*(p*p)+IZR uc*p*(IZR (2^149)*p))%R;[rewrite H2;ring|ring]. }
  assert (Small:(Rabs (fp32_word_real a*fp32_word_real b+fp32_word_real c)<=170141183460469231731687303715884105728)%R).
  { rewrite Value,Rabs_mult,(Rabs_pos_eq (bpow _ _)) by apply bpow_ge_0.
    rewrite <-abs_IZR.
    apply IZR_le in Bound;rewrite (IZR_pow2 425) in Bound by lia.
    replace 170141183460469231731687303715884105728%R with (bpow radix2 425*bpow radix2 (-298))%R
      by (rewrite <-bpow_plus;reflexivity).
    apply Rmult_le_compat_r;[apply bpow_ge_0|exact Bound]. }
  assert (Va:floating_raw_valid Binary32 a) by exact (finite_units_valid _ _ _ Ha).
  assert (Vb:floating_raw_valid Binary32 b) by exact (finite_units_valid _ _ _ Hb).
  assert (Vc:floating_raw_valid Binary32 c) by exact (finite_units_valid _ _ _ Hc).
  destruct (floating_compute_fma_total Binary32 NearestEven a b c Va Vb Vc) as [result Computed].
  destruct (fp32_fma_round a b c result Fa Fb Fc Small Computed) as [Finite Rounded].
  assert (Word:fp32_fma_word a b c=result) by (unfold fp32_fma_word;rewrite Computed;reflexivity).
  rewrite Word.
  destruct (finite_units_complete Binary32 result (floating_compute_fma_valid _ _ _ _ _ _ Computed) Finite)
    as [un Un].
  exists un;split;[exact Un|].
  destruct (fp32_units_real result un Un) as [_ Rn].
  pose proof (fp32_round_error (fp32_word_real a*fp32_word_real b+fp32_word_real c)) as Error.
  fold (fp32_round (fp32_word_real a*fp32_word_real b+fp32_word_real c)) in Rounded.
  rewrite <-Rounded,Rn,Value in Error.
  rewrite fp32_u_value in Error.
  replace (bpow radix2 (-150)) with (bpow radix2 148*bpow radix2 (-298))%R in Error by (rewrite <-bpow_plus;reflexivity).
  replace (IZR un*bpow radix2 (-149))%R with (IZR (2^149*un)*bpow radix2 (-298))%R in Error.
  2:{ rewrite mult_IZR,(IZR_pow2 149) by lia.
      replace (bpow radix2 (-149)) with (bpow radix2 149*bpow radix2 (-298))%R by (rewrite <-bpow_plus;reflexivity);ring. }
  rewrite <-Rmult_minus_distr_r,!Rabs_mult,(Rabs_pos_eq (bpow radix2 (-298))) in Error by apply bpow_ge_0.
  assert (Pos:(0<bpow radix2 (-298))%R) by apply bpow_gt_0.
  assert (Scaled:(Rabs (IZR (2^149*un)-IZR N)<=/16777216*Rabs (IZR N)+bpow radix2 148)%R).
  { apply Rmult_le_reg_r with (bpow radix2 (-298));[exact Pos|].
    replace ((/16777216*Rabs (IZR N)+bpow radix2 148)*bpow radix2 (-298))%R with
      (/16777216*(Rabs (IZR N)*bpow radix2 (-298))+bpow radix2 148*bpow radix2 (-298))%R by ring.
    exact Error. }
  rewrite <-minus_IZR,<-!abs_IZR in Scaled.
  replace (2^149*uc+ua*ub)%Z with N by (unfold N;ring).
  apply le_IZR;rewrite plus_IZR,!mult_IZR,(IZR_pow2 148) by lia.
  replace (IZR 16777216) with 16777216%R by reflexivity.
  lra.
Qed.

(** Running bound for every accepted chain: computed once. *)
Definition tf32_source_norm_limit : Z := (3*2^423)%Z.
Definition tf32_source_step_limit : nat := 9*2048.
Lemma tf32_source_overflow_concrete :
  (tf32_source_norm_limit+tf32_source_budget tf32_source_step_limit tf32_source_norm_limit<=2^425)%Z.
Proof. vm_compute;discriminate. Qed.

Definition tf32_chain_word (a b:nat->Z) n := fold_left (fun acc t=>fp32_fma_word (a t) (b t) acc) (seq 0 n) 0%Z.

Lemma accumulation_steps_monotone : forall first second denominator noise norm,
  (first<=second)%nat -> (0<denominator)%Z -> (0<=noise)%Z -> (0<=norm)%Z ->
  (accumulation_error_budget first denominator noise norm<=accumulation_error_budget second denominator noise norm)%Z.
Proof.
  intros first second denominator noise norm Le Hd Hn Hm;induction Le;[lia|].
  cbn [accumulation_error_budget].
  pose proof (accumulation_error_nonnegative m denominator noise norm Hd Hn Hm).
  pose proof (budget_ceil_nonnegative (norm+accumulation_error_budget m denominator noise norm) denominator ltac:(lia) Hd);lia.
Qed.
Lemma accumulation_norm_monotone : forall steps denominator noise first second,
  (0<denominator)%Z -> (first<=second)%Z ->
  (accumulation_error_budget steps denominator noise first<=accumulation_error_budget steps denominator noise second)%Z.
Proof.
  induction steps;intros denominator noise first second Hd H;cbn;[lia|].
  specialize (IHsteps denominator noise first second Hd H).
  pose proof (budget_ceil_mono (first+accumulation_error_budget steps denominator noise first)
    (second+accumulation_error_budget steps denominator noise second) denominator ltac:(lia) Hd);lia.
Qed.

Fixpoint tf32_prefix_sum (product:nat->Z) n : Z := match n with O=>0%Z | S m=>(tf32_prefix_sum product m+product m)%Z end.
Fixpoint tf32_prefix_abs (product:nat->Z) n : Z := match n with O=>0%Z | S m=>(tf32_prefix_abs product m+Z.abs (product m))%Z end.
Lemma tf32_prefix_abs_mono : forall product m n,(m<=n)%nat -> (tf32_prefix_abs product m<=tf32_prefix_abs product n)%Z.
Proof. intros product m n Le;induction Le;cbn;[lia|pose proof (Z.abs_nonneg (product m0));lia]. Qed.
Lemma tf32_prefix_sum_abs : forall product n,(Z.abs (tf32_prefix_sum product n)<=tf32_prefix_abs product n)%Z.
Proof. intros product n;induction n;cbn;[lia|pose proof (Z.abs_triangle (tf32_prefix_sum product n) (product n));lia]. Qed.
Lemma tf32_prefix_abs_nonnegative : forall product n,(0<=tf32_prefix_abs product n)%Z.
Proof. intros product n;induction n;cbn;[lia|pose proof (Z.abs_nonneg (product n));lia]. Qed.

(** The declared chain under any (steps, norm) limit pair whose running
    bound stays inside the FP32 range: finite and within the sequential budget
    of the exact sum (#444). *)
Theorem tf32_chain_error_within : forall (steps:nat) (limit:Z),
  (0<=limit)%Z -> (limit+tf32_source_budget steps limit<=2^425)%Z ->
  forall (a b:nat->Z) (ua ub:nat->Z) n,
  (forall t,(t<n)%nat -> floating_finite_units Binary32 (a t)=Some (ua t) /\ floating_finite_units Binary32 (b t)=Some (ub t)) ->
  (n<=steps)%nat ->
  (tf32_prefix_abs (fun t=>ua t*ub t)%Z n<=limit)%Z ->
  exists final,floating_finite_units Binary32 (tf32_chain_word a b n)=Some final /\
  (Z.abs (2^149*final-tf32_prefix_sum (fun t=>ua t*ub t)%Z n)<=
    tf32_source_budget n (tf32_prefix_abs (fun t=>ua t*ub t)%Z n))%Z.
Proof.
  intros steps limit LimitPositive Concrete a b ua ub n Units Count Limit.
  set (product:=fun t=>(ua t*ub t)%Z) in *.
  set (T:=tf32_prefix_abs product n) in *.
  assert (HT:(0<=T)%Z) by apply tf32_prefix_abs_nonnegative.
  (* Invariant over prefixes m <= n: a finite word with a rounded trace. *)
  assert (Invariant:forall m,(m<=n)%nat -> exists units,
    floating_finite_units Binary32 (tf32_chain_word a b m)=Some units /\
    rounded_accumulation 16777216 (2^148) T m (tf32_prefix_sum product m) (2^149*units)%Z).
  { induction m;intros Hm.
    - exists 0%Z;split;[reflexivity|].
      replace (2^149*0)%Z with 0%Z by lia;constructor.
    - destruct (IHm ltac:(lia)) as [units [Word Trace]].
      destruct (Units m ltac:(lia)) as [Ua Ub].
      pose proof (rounded_accumulation_error 16777216 (2^148) T _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) HT Trace) as Error.
      fold (tf32_source_budget m T) in Error.
      assert (Prefix:(Z.abs (tf32_prefix_sum product m+product m)<=T)%Z).
      { pose proof (tf32_prefix_sum_abs product (S m));pose proof (tf32_prefix_abs_mono product (S m) n Hm).
        change (tf32_prefix_sum product (S m)) with (tf32_prefix_sum product m+product m)%Z in H;unfold T;lia. }
      assert (Room:(Z.abs (ua m*ub m+2^149*units)<=2^425)%Z).
      { assert (B:(tf32_source_budget m T<=tf32_source_budget steps limit)%Z).
        { unfold tf32_source_budget;eapply Z.le_trans;
            [apply accumulation_steps_monotone with (second:=steps);lia|].
          apply accumulation_norm_monotone;[lia|exact Limit]. }
        replace (ua m*ub m+2^149*units)%Z with ((2^149*units-tf32_prefix_sum product m)+(tf32_prefix_sum product m+product m))%Z
          by (unfold product;ring).
        pose proof (Z.abs_triangle (2^149*units-tf32_prefix_sum product m) (tf32_prefix_sum product m+product m)).
        lia. }
      destruct (fp32_fma_word_units (a m) (b m) (tf32_chain_word a b m) (ua m) (ub m) units Ua Ub Word Room)
        as [next [Next Local]].
      exists next;split.
      + unfold tf32_chain_word;rewrite seq_S,fold_left_app;exact Next.
      + cbn [tf32_prefix_sum].
        apply (RoundedAccumulationStep 16777216 (2^148) T m (tf32_prefix_sum product m) (2^149*units)%Z (product m) (2^149*next)%Z);
          [exact Trace|exact Prefix|].
        replace (2^149*units+product m)%Z with (2^149*units+ua m*ub m)%Z by reflexivity.
        exact Local. }
  destruct (Invariant n ltac:(lia)) as [units [Word Trace]].
  exists units;split;[exact Word|].
  exact (rounded_accumulation_error 16777216 (2^148) T _ _ _ ltac:(lia) ltac:(apply Z.pow_nonneg;lia) HT Trace).
Qed.

(** The declared chain: finite and within the sequential budget of the exact sum. *)
Theorem tf32_chain_error : forall (a b:nat->Z) (ua ub:nat->Z) n,
  (forall t,(t<n)%nat -> floating_finite_units Binary32 (a t)=Some (ua t) /\ floating_finite_units Binary32 (b t)=Some (ub t)) ->
  (n<=tf32_source_step_limit)%nat ->
  (tf32_prefix_abs (fun t=>ua t*ub t)%Z n<=tf32_source_norm_limit)%Z ->
  exists final,floating_finite_units Binary32 (tf32_chain_word a b n)=Some final /\
  (Z.abs (2^149*final-tf32_prefix_sum (fun t=>ua t*ub t)%Z n)<=
    tf32_source_budget n (tf32_prefix_abs (fun t=>ua t*ub t)%Z n))%Z.
Proof.
  exact (tf32_chain_error_within tf32_source_step_limit tf32_source_norm_limit
    ltac:(unfold tf32_source_norm_limit;lia) tf32_source_overflow_concrete).
Qed.
