(** * Operand rounding of a serial FP32 FMA chain to [tf32-rna/v1] (#1618).

    For raw FP32 words [a t], [b t] ([t < n]) below [2^56] ([tc_smallb]), compare the serial chain
    [fma(a t, b t, acc)] from [+0] with the chain [fma(rna (a t), rna (b t), acc)] from [+0]. In units [u] of [2^-149]
    and with [e(u) = ceil((|u| + 2^23) / 2048)] (the [rna] error bound of [sw_rna_error]):

    - each chain is within [tf32_source_budget n T] units of [2^-298] of its exact sum of products
      ([tf32_chain_error_within]), where [T] is the sum of the absolute products; the rounded products are bounded
      by [(|ua| + e(ua)) (|ub| + e(ub))];
    - the two exact sums differ by at most [sum (e(ua) |ub| + (|ua| + e(ua)) e(ub))] units of [2^-298].

    So both chains are finite and their units differ by at most [rna_chain_budget], the ceiling of the sum of the
    three terms divided by [2^149]. The budget is a function of the raw words only. The hypothesis on the norms is
    decidable; callers discharge it from a magnitude premise and a bound on [n]. *)
From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.numerics Require Import Tf32SourceChain SplitTf32Words.
Import ListNotations.
Open Scope Z_scope.

(** The [rna] error bound of a word of [u] units: [ceil((|u| + 2^23) / 2048)]. *)
Definition rna_unit_error (u:Z) : Z := (Z.abs u+8388608+2047)/2048.
(** The bound on [|ua*ub - rna(ua)*rna(ub)|] and on [|rna(ua)*rna(ub)|]. *)
Definition rna_product_gap (ua ub:Z) : Z := rna_unit_error ua*Z.abs ub+(Z.abs ua+rna_unit_error ua)*rna_unit_error ub.
Definition rna_product_bound (ua ub:Z) : Z := (Z.abs ua+rna_unit_error ua)*(Z.abs ub+rna_unit_error ub).

Definition rna_raw_norm (a b:nat->Z) n := tf32_prefix_abs (fun t=>sw_units (a t)*sw_units (b t)) n.
Definition rna_rounded_norm (a b:nat->Z) n := tf32_prefix_abs (fun t=>rna_product_bound (sw_units (a t)) (sw_units (b t))) n.
Definition rna_gap_norm (a b:nat->Z) n := tf32_prefix_abs (fun t=>rna_product_gap (sw_units (a t)) (sw_units (b t))) n.
(** The total in units of [2^-298], and the budget in units of [2^-149]. *)
Definition rna_chain_total (a b:nat->Z) n :=
  tf32_source_budget n (rna_raw_norm a b n)+tf32_source_budget n (rna_rounded_norm a b n)+rna_gap_norm a b n.
Definition rna_chain_budget (a b:nat->Z) n := (rna_chain_total a b n+2^149-1)/2^149.
(** The decidable room condition: both norms stay inside the FP32 range of the chain. *)
Definition rna_chain_roomb (a b:nat->Z) n :=
  let limit:=Z.max (rna_raw_norm a b n) (rna_rounded_norm a b n) in limit+tf32_source_budget n limit<=?2^425.

Definition rna_chain_rounded (a:nat->Z) t := tf32_rna_word (a t).

Lemma rna_unit_error_nonneg : forall u,0<=rna_unit_error u.
Proof. intros u;unfold rna_unit_error;apply Z.div_pos;lia. Qed.
Lemma rna_unit_error_bound : forall u v,2048*Z.abs (u-v)<=Z.abs u+8388608 -> Z.abs (u-v)<=rna_unit_error u.
Proof.
  intros u v H;unfold rna_unit_error.
  apply Z.div_le_lower_bound;[lia|]. lia.
Qed.

Lemma rna_word_units : forall raw,floating_raw_valid Binary32 raw -> tc_smallb raw=true ->
  floating_finite_units Binary32 raw=Some (sw_units raw) /\
  floating_finite_units Binary32 (tf32_rna_word raw)=Some (sw_units (tf32_rna_word raw)) /\
  Z.abs (sw_units raw-sw_units (tf32_rna_word raw))<=rna_unit_error (sw_units raw).
Proof.
  intros raw Valid Small;destruct (sw_rna_units raw Valid Small) as [p [j [U [R _]]]].
  split;[exact U|split;[exact R|]].
  apply rna_unit_error_bound,sw_rna_error;assumption.
Qed.

(** One product: the rounded magnitude and the gap. *)
Lemma rna_product_facts : forall ua ub ra rb,
  Z.abs (ua-ra)<=rna_unit_error ua -> Z.abs (ub-rb)<=rna_unit_error ub ->
  Z.abs (ra*rb)<=rna_product_bound ua ub /\ Z.abs (ua*ub-ra*rb)<=rna_product_gap ua ub.
Proof.
  intros ua ub ra rb Ea Eb;unfold rna_product_bound,rna_product_gap.
  pose proof (rna_unit_error_nonneg ua);pose proof (rna_unit_error_nonneg ub).
  set (ea:=rna_unit_error ua) in *;set (eb:=rna_unit_error ub) in *.
  assert (Ra:Z.abs ra<=Z.abs ua+ea) by (pose proof (Z.abs_triangle (ra-ua) ua);
    replace (ra-ua+ua) with ra in * by ring;rewrite <-Z.abs_opp in Ea;replace (-(ua-ra)) with (ra-ua) in Ea by ring;lia).
  assert (Rb:Z.abs rb<=Z.abs ub+eb) by (pose proof (Z.abs_triangle (rb-ub) ub);
    replace (rb-ub+ub) with rb in * by ring;rewrite <-Z.abs_opp in Eb;replace (-(ub-rb)) with (rb-ub) in Eb by ring;lia).
  split.
  - rewrite Z.abs_mul;apply Z.mul_le_mono_nonneg;try apply Z.abs_nonneg;assumption.
  - replace (ua*ub-ra*rb) with ((ua-ra)*ub+ra*(ub-rb)) by ring.
    eapply Z.le_trans;[apply Z.abs_triangle|].
    rewrite !Z.abs_mul;apply Z.add_le_mono.
    + apply Z.mul_le_mono_nonneg_r;[apply Z.abs_nonneg|exact Ea].
    + apply Z.mul_le_mono_nonneg;try apply Z.abs_nonneg;assumption.
Qed.

Lemma rna_prefix_abs_le : forall (f g:nat->Z) n,(forall t,(t<n)%nat -> Z.abs (f t)<=g t) ->
  tf32_prefix_abs f n<=tf32_prefix_abs g n.
Proof.
  intros f g n H;induction n;cbn;[lia|].
  assert (Hn:Z.abs (f n)<=g n) by (apply H;lia).
  assert (Hg:Z.abs (g n)=g n) by (apply Z.abs_eq;pose proof (Z.abs_nonneg (f n));lia).
  rewrite Hg;specialize (IHn ltac:(intros;apply H;lia));lia.
Qed.
Lemma rna_prefix_sum_gap : forall (f g h:nat->Z) n,(forall t,(t<n)%nat -> Z.abs (f t-g t)<=h t) ->
  Z.abs (tf32_prefix_sum f n-tf32_prefix_sum g n)<=tf32_prefix_abs h n.
Proof.
  intros f g h n H;induction n;cbn;[lia|].
  assert (Hn:Z.abs (f n-g n)<=h n) by (apply H;lia).
  assert (Hh:Z.abs (h n)=h n) by (apply Z.abs_eq;pose proof (Z.abs_nonneg (f n-g n));lia).
  rewrite Hh;specialize (IHn ltac:(intros;apply H;lia)).
  replace (tf32_prefix_sum f n+f n-(tf32_prefix_sum g n+g n)) with
    ((tf32_prefix_sum f n-tf32_prefix_sum g n)+(f n-g n)) by ring.
  pose proof (Z.abs_triangle (tf32_prefix_sum f n-tf32_prefix_sum g n) (f n-g n));lia.
Qed.

(** The chain theorem. *)
Theorem rna_chain_rounding : forall (a b:nat->Z) n,
  (forall t,(t<n)%nat -> floating_raw_valid Binary32 (a t) /\ tc_smallb (a t)=true /\
    floating_raw_valid Binary32 (b t) /\ tc_smallb (b t)=true) ->
  rna_chain_roomb a b n=true ->
  exists x y,floating_finite_units Binary32 (tf32_chain_word a b n)=Some x /\
    floating_finite_units Binary32 (tf32_chain_word (rna_chain_rounded a) (rna_chain_rounded b) n)=Some y /\
    Z.abs (x-y)<=rna_chain_budget a b n.
Proof.
  intros a b n Words Room;unfold rna_chain_roomb in Room;apply Z.leb_le in Room.
  set (ua:=fun t=>sw_units (a t));set (ub:=fun t=>sw_units (b t)).
  set (ra:=fun t=>sw_units (tf32_rna_word (a t)));set (rb:=fun t=>sw_units (tf32_rna_word (b t))).
  assert (Facts:forall t,(t<n)%nat ->
    floating_finite_units Binary32 (a t)=Some (ua t) /\ floating_finite_units Binary32 (b t)=Some (ub t) /\
    floating_finite_units Binary32 (rna_chain_rounded a t)=Some (ra t) /\
    floating_finite_units Binary32 (rna_chain_rounded b t)=Some (rb t) /\
    Z.abs (ra t*rb t)<=rna_product_bound (ua t) (ub t) /\
    Z.abs (ua t*ub t-ra t*rb t)<=rna_product_gap (ua t) (ub t)).
  { intros t Ht;destruct (Words t Ht) as [Va [Sa [Vb Sb]]].
    destruct (rna_word_units _ Va Sa) as [Ua [Ra Ea]];destruct (rna_word_units _ Vb Sb) as [Ub [Rb Eb]].
    destruct (rna_product_facts (ua t) (ub t) (ra t) (rb t) Ea Eb) as [Pb Pg].
    repeat split;assumption. }
  set (Traw:=rna_raw_norm a b n);set (Tr:=rna_rounded_norm a b n).
  set (limit:=Z.max Traw Tr) in Room.
  assert (Traw0:0<=Traw) by apply tf32_prefix_abs_nonnegative.
  assert (Tr0:0<=Tr) by apply tf32_prefix_abs_nonnegative.
  assert (Rn:tf32_prefix_abs (fun t=>ua t*ub t) n=Traw) by reflexivity.
  (* The raw chain. *)
  destruct (tf32_chain_error_within n limit ltac:(unfold limit;lia) Room a b ua ub n
    ltac:(intros t Ht;destruct (Facts t Ht) as [? [? _]];split;assumption) ltac:(lia) ltac:(rewrite Rn;unfold limit;lia))
    as [x [X Ex]].
  (* The rounded chain: its norm is at most [Tr]. *)
  assert (Nr:tf32_prefix_abs (fun t=>ra t*rb t) n<=Tr).
  { unfold Tr,rna_rounded_norm;apply rna_prefix_abs_le;intros t Ht;destruct (Facts t Ht) as [_ [_ [_ [_ [P _]]]]];exact P. }
  destruct (tf32_chain_error_within n limit ltac:(unfold limit;lia) Room (rna_chain_rounded a) (rna_chain_rounded b) ra rb n
    ltac:(intros t Ht;destruct (Facts t Ht) as [_ [_ [? [? _]]]];split;assumption) ltac:(lia) ltac:(unfold limit;lia))
    as [y [Y Ey]].
  exists x,y;split;[exact X|split;[exact Y|]].
  (* The triangle in units of 2^-298. *)
  assert (Gap:Z.abs (tf32_prefix_sum (fun t=>ua t*ub t) n-tf32_prefix_sum (fun t=>ra t*rb t) n)<=rna_gap_norm a b n).
  { apply rna_prefix_sum_gap;intros t Ht;destruct (Facts t Ht) as [_ [_ [_ [_ [_ G]]]]];exact G. }
  assert (By:tf32_source_budget n (tf32_prefix_abs (fun t=>ra t*rb t) n)<=tf32_source_budget n Tr).
  { unfold tf32_source_budget;apply accumulation_norm_monotone;lia. }
  rewrite Rn in Ex.
  assert (Total:2^149*Z.abs (x-y)<=rna_chain_total a b n).
  { unfold rna_chain_total;fold Traw Tr.
    replace (2^149*Z.abs (x-y)) with (Z.abs (2^149*x-2^149*y)) by (rewrite <-Z.mul_sub_distr_l,Z.abs_mul;reflexivity).
    replace (2^149*x-2^149*y) with ((2^149*x-tf32_prefix_sum (fun t=>ua t*ub t) n)+
      (tf32_prefix_sum (fun t=>ua t*ub t) n-tf32_prefix_sum (fun t=>ra t*rb t) n)+
      -(2^149*y-tf32_prefix_sum (fun t=>ra t*rb t) n)) by ring.
    pose proof (Z.abs_triangle ((2^149*x-tf32_prefix_sum (fun t=>ua t*ub t) n)+
      (tf32_prefix_sum (fun t=>ua t*ub t) n-tf32_prefix_sum (fun t=>ra t*rb t) n))
      (-(2^149*y-tf32_prefix_sum (fun t=>ra t*rb t) n))).
    pose proof (Z.abs_triangle (2^149*x-tf32_prefix_sum (fun t=>ua t*ub t) n)
      (tf32_prefix_sum (fun t=>ua t*ub t) n-tf32_prefix_sum (fun t=>ra t*rb t) n)).
    rewrite Z.abs_opp in *;lia. }
  unfold rna_chain_budget;apply Z.div_le_lower_bound;[lia|].
  pose proof (Z.abs_nonneg (x-y));lia.
Qed.

(** The budget is nonnegative. *)
Lemma rna_chain_budget_nonneg : forall a b n,0<=rna_chain_budget a b n.
Proof.
  intros a b n;unfold rna_chain_budget,rna_chain_total,rna_gap_norm.
  pose proof (tf32_prefix_abs_nonnegative (fun t=>rna_product_gap (sw_units (a t)) (sw_units (b t))) n).
  pose proof (accumulation_error_nonnegative n 16777216 (2^148) (rna_raw_norm a b n) ltac:(lia) ltac:(lia)
    (tf32_prefix_abs_nonnegative _ _)).
  pose proof (accumulation_error_nonnegative n 16777216 (2^148) (rna_rounded_norm a b n) ltac:(lia) ltac:(lia)
    (tf32_prefix_abs_nonnegative _ _)).
  unfold tf32_source_budget;apply Z.div_pos;lia.
Qed.

(** ** Room under the input-range premise

    Words of magnitude below [2^54] ([2^203] units, the premise of [tm_premise_power]) and at most
    [tm_free_kact_limit = 2^16] K positions keep both norms below [rna_premised_norm_limit], where the room holds. *)
Definition rna_unit_limit : Z := 2^203.
Definition rna_premised_steps : nat := Nat.pow 2 16.
Definition rna_premised_norm_limit : Z := 65536*rna_product_bound rna_unit_limit rna_unit_limit.
Lemma rna_premised_headroom :
  rna_premised_norm_limit+tf32_source_budget rna_premised_steps rna_premised_norm_limit<=2^425.
Proof. vm_compute;discriminate. Qed.

Lemma rna_unit_error_mono : forall u v,Z.abs u<=Z.abs v -> rna_unit_error u<=rna_unit_error v.
Proof. intros u v H;unfold rna_unit_error;apply Z.div_le_mono;lia. Qed.
Lemma rna_product_bound_mono : forall ua ub U,Z.abs ua<=U -> Z.abs ub<=U ->
  rna_product_bound ua ub<=rna_product_bound U U.
Proof.
  intros ua ub U Ha Hb;unfold rna_product_bound.
  assert (U0:0<=U) by (pose proof (Z.abs_nonneg ua);lia).
  pose proof (rna_unit_error_mono ua U ltac:(rewrite (Z.abs_eq U);lia)).
  pose proof (rna_unit_error_mono ub U ltac:(rewrite (Z.abs_eq U);lia)).
  pose proof (rna_unit_error_nonneg ua);pose proof (rna_unit_error_nonneg ub).
  rewrite (Z.abs_eq U) by lia.
  apply Z.mul_le_mono_nonneg;lia.
Qed.
Lemma rna_prefix_abs_const : forall (f:nat->Z) n bound,0<=bound -> (forall t,(t<n)%nat -> Z.abs (f t)<=bound) ->
  tf32_prefix_abs f n<=Z.of_nat n*bound.
Proof.
  intros f n bound B H;induction n;[cbn;lia|];cbn [tf32_prefix_abs].
  specialize (IHn ltac:(intros;apply H;lia));pose proof (H n ltac:(lia)) as Hn;rewrite Nat2Z.inj_succ,Z.mul_succ_l;lia.
Qed.

Theorem rna_chain_room_premised : forall (a b:nat->Z) n,(n<=rna_premised_steps)%nat ->
  (forall t,(t<n)%nat -> Z.abs (sw_units (a t))<=rna_unit_limit /\ Z.abs (sw_units (b t))<=rna_unit_limit) ->
  rna_chain_roomb a b n=true.
Proof.
  intros a b n Steps Small;unfold rna_chain_roomb;apply Z.leb_le.
  assert (StepsZ:Z.of_nat n<=65536) by (unfold rna_premised_steps in Steps;apply Nat2Z.inj_le in Steps;rewrite Nat2Z.inj_pow in Steps;exact Steps).
  assert (Pb:0<=rna_product_bound rna_unit_limit rna_unit_limit)
    by (unfold rna_product_bound;pose proof (rna_unit_error_nonneg rna_unit_limit);pose proof (Z.abs_nonneg rna_unit_limit);apply Z.mul_nonneg_nonneg;lia).
  assert (Raw:rna_raw_norm a b n<=rna_premised_norm_limit).
  { unfold rna_raw_norm,rna_premised_norm_limit.
    eapply Z.le_trans;[apply (rna_prefix_abs_const _ n (rna_product_bound rna_unit_limit rna_unit_limit) Pb)|].
    - intros t Ht;destruct (Small t Ht) as [Ha Hb].
      eapply Z.le_trans;[|apply (rna_product_bound_mono _ _ _ Ha Hb)].
      unfold rna_product_bound;rewrite Z.abs_mul.
      pose proof (rna_unit_error_nonneg (sw_units (a t)));pose proof (rna_unit_error_nonneg (sw_units (b t))).
      pose proof (Z.abs_nonneg (sw_units (a t)));pose proof (Z.abs_nonneg (sw_units (b t)));nia.
    - apply Z.mul_le_mono_nonneg_r;lia. }
  assert (Rounded:rna_rounded_norm a b n<=rna_premised_norm_limit).
  { unfold rna_rounded_norm,rna_premised_norm_limit.
    eapply Z.le_trans;[apply (rna_prefix_abs_const _ n (rna_product_bound rna_unit_limit rna_unit_limit) Pb)|].
    - intros t Ht;destruct (Small t Ht) as [Ha Hb].
      assert (0<=rna_product_bound (sw_units (a t)) (sw_units (b t))) by
        (unfold rna_product_bound;pose proof (rna_unit_error_nonneg (sw_units (a t)));
         pose proof (rna_unit_error_nonneg (sw_units (b t)));
         pose proof (Z.abs_nonneg (sw_units (a t)));pose proof (Z.abs_nonneg (sw_units (b t)));nia).
      rewrite Z.abs_eq by lia;apply rna_product_bound_mono;assumption.
    - apply Z.mul_le_mono_nonneg_r;lia. }
  set (limit:=Z.max (rna_raw_norm a b n) (rna_rounded_norm a b n)).
  assert (L:0<=limit<=rna_premised_norm_limit) by
    (unfold limit;pose proof (tf32_prefix_abs_nonnegative (fun t=>sw_units (a t)*sw_units (b t)) n);
     fold (rna_raw_norm a b n) in *;lia).
  assert (Bud:tf32_source_budget n limit<=tf32_source_budget rna_premised_steps rna_premised_norm_limit).
  { unfold tf32_source_budget;eapply Z.le_trans;
      [apply accumulation_steps_monotone with (second:=rna_premised_steps);lia|].
    apply accumulation_norm_monotone;lia. }
  pose proof rna_premised_headroom;lia.
Qed.

(** ** The ordered GEMM chains *)
From Kcert.Spec.machine Require Import OrderedTileGemm.
Lemma gt_chain_fma_word : forall s A B kact r c,gt_arith s=GtFma ->
  gt_chain s A B kact r c=tf32_chain_word (fun t=>A (gt_a_index s r t)) (fun t=>B (gt_b_index s r t c)) kact.
Proof. intros s A B kact r c Arith;unfold gt_chain,tf32_chain_word,gt_step;rewrite Arith;reflexivity. Qed.
Lemma gt_chain_tf32_word : forall s A B kact r c,gt_arith s=GtTf32 ->
  gt_chain s A B kact r c=tf32_chain_word (rna_chain_rounded (fun t=>A (gt_a_index s r t)))
    (rna_chain_rounded (fun t=>B (gt_b_index s r t c))) kact.
Proof. intros s A B kact r c Arith;unfold gt_chain,tf32_chain_word,gt_step;rewrite Arith;reflexivity. Qed.
