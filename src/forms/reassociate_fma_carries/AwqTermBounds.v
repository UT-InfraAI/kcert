(** * FP16 value-premise bounds and 32-lane partitioning for AWQ FMA terms.
    1. Proves that FP16 value premises [|scale| < 2^Bs] and [|x| < 2^Bx] with
       4-bit nibbles [0 <= q, z <= 15] imply finite FP32 operands [(dequant, x)]
       with [|u_dequant * u_x| <= 2^(Bs + Bx + 4 + 298)].
    2. Proves the combinatorial identity that 32-lane tiled + tail traversal
       of 4-word (32-element) blocks matches [lane_terms (fun k => (k/32) mod 32)]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingCompute FloatingConversions FloatingNumericalBudget.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingUnits FloatingArithmetic FloatingComputeBridge FloatingConversionBridge HalfProducts.
From Kcert.Analyses.base Require Import RoundedReductionTree.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Forms.reassociate_fma_carries Require Import Provenance.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Value premise -> FP32 operand bounds *)
Theorem half_value_premise_extend_units : forall power raw extended,
  floating_raw_valid Binary16 raw ->
  half_value_premise_wordb power raw = true ->
  floating_compute_format Binary16 Binary32 NearestEven raw = Some extended ->
  exists units, floating_finite_units Binary32 extended = Some units /\
    Z.abs units < 2^(power + 149) /\
    (Rabs (reference_real Binary32 (reference_from_bits Binary32 extended)) < bpow radix2 power)%R.
Proof.
  intros power raw extended Valid Prem Extend.
  unfold half_value_premise_wordb in Prem.
  destruct (floating_finite_units Binary16 raw) as [u16|] eqn:U16;[|discriminate].
  destruct (0 <=? power + 24) eqn:Ppos;[|discriminate].
  apply Z.leb_le in Ppos;apply Z.ltb_lt in Prem.
  destruct (finite_units_reference Binary16 raw u16 U16) as [Fin16 Real16].
  destruct (compute_half_widen_finite _ _ _ Valid Fin16 Extend) as [Val32 [Fin32 Real32]].
  destruct (finite_units_complete Binary32 extended Val32 Fin32) as [u32 U32].
  destruct (finite_units_reference Binary32 extended u32 U32) as [_ Real32u].
  rewrite Real32u,Real16 in Real32;change (floating_unit_exponent Binary32) with (-149) in Real32;
    change (floating_unit_exponent Binary16) with (-24) in Real32.
  assert (EqU:u32 = u16 * 2^125).
  { apply fp32_units_injective.
    rewrite Real32,mult_IZR,(IZR_Zpower radix2) by lia.
    replace (IZR u16 * bpow radix2 125 * bpow radix2 (-149))%R
      with (IZR u16 * (bpow radix2 125 * bpow radix2 (-149)))%R by ring.
    rewrite <-bpow_plus;replace (125 + (-149)) with (-24) by ring;reflexivity. }
  exists u32;split;[exact U32|split].
  - rewrite EqU,Z.abs_mul,(Z.abs_eq (2^125)) by (apply Z.pow_nonneg;lia).
    assert (P125:0 < 2^125) by (apply Z.pow_pos_nonneg;lia).
    replace (power + 149) with ((power + 24) + 125) by lia.
    rewrite Z.pow_add_r by lia.
    apply Z.mul_lt_mono_pos_r;[exact P125|exact Prem].
  - rewrite Real32u;change (floating_unit_exponent Binary32) with (-149).
    rewrite EqU,Rabs_mult,(Rabs_pos_eq (bpow radix2 (-149))) by apply bpow_ge_0.
    rewrite <-abs_IZR,Z.abs_mul,(Z.abs_eq (2^125)) by (apply Z.pow_nonneg;lia).
    rewrite mult_IZR,(IZR_Zpower radix2) by lia.
    replace (IZR (Z.abs u16) * bpow radix2 125 * bpow radix2 (-149))%R
      with (IZR (Z.abs u16) * bpow radix2 (-24))%R.
    2:{ rewrite Rmult_assoc,<-bpow_plus;replace (125 + (-149)) with (-24) by ring;reflexivity. }
    apply IZR_lt in Prem;rewrite (IZR_Zpower radix2) in Prem by lia.
    apply Rmult_lt_reg_r with (bpow radix2 24);[apply bpow_gt_0|].
    rewrite Rmult_assoc,<-bpow_plus;change (-24 + 24) with 0;cbn [bpow];rewrite Rmult_1_r.
    rewrite bpow_plus in Prem;exact Prem.
Qed.

(** The raw FP32 word of [-1.0] is [3212836864 = 0xbf800000]. *)
Definition awq_neg_one_word : Z := 3212836864.

Lemma awq_neg_one_spec :
  reference_finite Binary32 (reference_from_bits Binary32 awq_neg_one_word) = true /\
  reference_real Binary32 (reference_from_bits Binary32 awq_neg_one_word) = (-1)%R.
Proof.
  assert (U:floating_finite_units Binary32 awq_neg_one_word = Some (- 2^149)) by (vm_compute;reflexivity).
  destruct (finite_units_reference Binary32 awq_neg_one_word (- 2^149) U) as [Fin Real].
  split;[exact Fin|].
  rewrite Real;change (floating_unit_exponent Binary32) with (-149).
  rewrite opp_IZR,(IZR_Zpower radix2) by lia.
  rewrite <-Ropp_mult_distr_l,<-bpow_plus;change (149 + -149) with 0;cbn [bpow];ring.
Qed.

Lemma awq_small_int_format : forall k,
  -16 <= k <= 16 ->
  generic_format radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32)) (IZR k).
Proof.
  intros k Hk.
  destruct (Z.eq_dec k 0) as [->|Nz];[apply generic_format_0|].
  replace (IZR k) with (F2R (Float radix2 k 0)) by (unfold F2R;cbn;ring).
  apply generic_format_F2R;intros _;unfold cexp,SpecFloat.fexp,SpecFloat.emin,FLT_exp;
    change (reference_precision Binary32) with 24;change (reference_emax Binary32) with 128;
    cbn [Fnum Fexp];rewrite mag_F2R_Zdigits by exact Nz.
  assert (Zd:Zdigits radix2 k <= 5) by (apply Zdigits_le_Zpower;change (Z.abs k < 2^5);lia).
  lia.
Qed.

Lemma awq_small_int_fp32 : forall k,
  -16 <= k <= 16 ->
  let w := floating_compute_from_integer Binary32 NearestEven k in
  reference_finite Binary32 (reference_from_bits Binary32 w) = true /\
  reference_real Binary32 (reference_from_bits Binary32 w) = IZR k.
Proof.
  intros k Hk w;unfold w;rewrite compute_from_integer_reference.
  pose proof (BinarySingleNaN.binary_normalize_correct _ _ (reference_precision_positive Binary32)
    (reference_precision_bounded Binary32) (reference_mode NearestEven) k 0 false) as C;cbv zeta in C.
  assert (V:F2R (Float radix2 k 0) = IZR k) by (unfold F2R;cbn [Fnum Fexp bpow];apply Rmult_1_r).
  rewrite V in C.
  assert (Rnd:round radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32))
    (round_mode (reference_mode NearestEven)) (IZR k) = IZR k).
  { apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|apply awq_small_int_format;exact Hk]. }
  rewrite Rnd in C.
  assert (Lt:(Rabs (IZR k) < bpow radix2 (reference_emax Binary32))%R).
  { rewrite <-abs_IZR;change (reference_emax Binary32) with 128.
    eapply Rle_lt_trans;[apply IZR_le with (m:=16);lia|].
    change (IZR 16) with (bpow radix2 4);apply bpow_lt;lia. }
  rewrite Rlt_bool_true in C by exact Lt.
  destruct C as [Real [Fin _]].
  rewrite reference_value_roundtrip;unfold reference_finite,reference_real,reference_from_integer.
  rewrite Binary.is_finite_BSN2B,Binary.B2R_BSN2B;auto.
Qed.

Theorem awq_nibble_diff_units : forall q z neg_zp diff,
  0 <= q < 16 -> 0 <= z < 16 ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply
    (floating_compute_from_integer Binary32 NearestEven z) awq_neg_one_word = Some neg_zp ->
  floating_compute_binary Binary32 NearestEven ComputeAdd
    (floating_compute_from_integer Binary32 NearestEven q) neg_zp = Some diff ->
  exists u, floating_finite_units Binary32 diff = Some u /\
    (Rabs (reference_real Binary32 (reference_from_bits Binary32 diff)) <= bpow radix2 4)%R.
Proof.
  intros q z neg_zp diff Hq Hz Hneg Hdiff.
  destruct (awq_small_int_fp32 z ltac:(lia)) as [FinZ RealZ].
  destruct (awq_small_int_fp32 q ltac:(lia)) as [FinQ RealQ].
  destruct awq_neg_one_spec as [FinM RealM].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Hneg.
  pose proof (floating_binary_valid _ _ _ _ _ _ Hneg) as ValNeg.
  apply floating_binary_decoded in Hneg.
  set (Z_b:=reference_from_bits Binary32 (floating_compute_from_integer Binary32 NearestEven z)) in *.
  set (M_b:=reference_from_bits Binary32 awq_neg_one_word) in *.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32) (reference_precision_bounded Binary32)
    (fun _ _ => reference_nan Binary32) (reference_mode NearestEven) Z_b M_b) as Cm.
  assert (Rm:(reference_real Binary32 Z_b * reference_real Binary32 M_b = IZR (-z))%R).
  { rewrite RealZ,RealM,opp_IZR;ring. }
  assert (RndN:round radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32))
    (round_mode (reference_mode NearestEven)) (Binary.B2R _ _ Z_b * Binary.B2R _ _ M_b) = IZR (-z)).
  { change (Binary.B2R _ _ Z_b) with (reference_real Binary32 Z_b);
    change (Binary.B2R _ _ M_b) with (reference_real Binary32 M_b).
    rewrite Rm;apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|apply awq_small_int_format;lia]. }
  rewrite RndN in Cm.
  rewrite Rlt_bool_true in Cm.
  2:{ rewrite <-abs_IZR;change (reference_emax Binary32) with 128;
      eapply Rle_lt_trans;[apply IZR_le with (m:=16);lia|change (IZR 16) with (bpow radix2 4);apply bpow_lt;lia]. }
  destruct Cm as [RealNeg [FinNeg _]].
  assert (FinNegB:reference_finite Binary32 (reference_from_bits Binary32 neg_zp) = true).
  { rewrite Hneg;unfold reference_finite,reference_binary;rewrite FinNeg;unfold reference_finite in FinZ,FinM;rewrite FinZ,FinM;reflexivity. }
  assert (RealNegB:reference_real Binary32 (reference_from_bits Binary32 neg_zp) = IZR (-z)).
  { rewrite Hneg;unfold reference_real at 1,reference_binary;exact RealNeg. }
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingAdd) in Hdiff.
  pose proof (floating_binary_valid _ _ _ _ _ _ Hdiff) as ValDiff.
  apply floating_binary_decoded in Hdiff.
  set (Q_b:=reference_from_bits Binary32 (floating_compute_from_integer Binary32 NearestEven q)) in *.
  set (N_b:=reference_from_bits Binary32 neg_zp) in *.
  pose proof (Binary.Bplus_correct _ _ (reference_precision_positive Binary32) (reference_precision_bounded Binary32)
    (fun _ _ => reference_nan Binary32) (reference_mode NearestEven) Q_b N_b FinQ FinNegB) as Cp.
  assert (Rp:(reference_real Binary32 Q_b + reference_real Binary32 N_b = IZR (q - z))%R).
  { rewrite RealQ,RealNegB,minus_IZR,opp_IZR;ring. }
  assert (RndD:round radix2 (SpecFloat.fexp (reference_precision Binary32) (reference_emax Binary32))
    (round_mode (reference_mode NearestEven)) (Binary.B2R _ _ Q_b + Binary.B2R _ _ N_b) = IZR (q - z)).
  { change (Binary.B2R _ _ Q_b) with (reference_real Binary32 Q_b);
    change (Binary.B2R _ _ N_b) with (reference_real Binary32 N_b).
    rewrite Rp;apply round_generic;[apply BinarySingleNaN.valid_rnd_round_mode|apply awq_small_int_format;lia]. }
  rewrite RndD in Cp.
  rewrite Rlt_bool_true in Cp.
  2:{ rewrite <-abs_IZR;change (reference_emax Binary32) with 128;
      eapply Rle_lt_trans;[apply IZR_le with (m:=16);lia|change (IZR 16) with (bpow radix2 4);apply bpow_lt;lia]. }
  destruct Cp as [RealDiff [FinDiff _]].
  assert (FinDiffB:reference_finite Binary32 (reference_from_bits Binary32 diff) = true).
  { rewrite Hdiff;exact FinDiff. }
  destruct (finite_units_complete Binary32 diff ValDiff FinDiffB) as [u U].
  exists u;split;[exact U|].
  rewrite Hdiff;unfold reference_real at 1,reference_binary;rewrite RealDiff,<-abs_IZR.
  change (bpow radix2 4) with (IZR 16);apply IZR_le;lia.
Qed.

(** Multiplying a bounded FP32 scale [|scale| < 2^Bs] by an exact nibble difference
    [|diff| <= 16] gives a finite FP32 word [dequant] with [|u_dequant| <= 2^(Bs + 4 + 149)]. *)
Theorem awq_dequant_units : forall Bs scale diff dequant us ud,
  -24 <= Bs <= 16 ->
  floating_finite_units Binary32 scale = Some us ->
  floating_finite_units Binary32 diff = Some ud ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 scale)) < bpow radix2 Bs)%R ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 diff)) <= bpow radix2 4)%R ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply scale diff = Some dequant ->
  exists u, floating_finite_units Binary32 dequant = Some u /\ Z.abs u <= 2^(Bs + 4 + 149).
Proof.
  intros Bs scale diff dequant us ud HBs Us Ud Bscale Bdiff Prod.
  destruct (finite_units_reference Binary32 scale us Us) as [FinS _].
  destruct (finite_units_reference Binary32 diff ud Ud) as [FinD _].
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Prod.
  pose proof (floating_binary_valid _ _ _ _ _ _ Prod) as Valid.
  apply floating_binary_decoded in Prod.
  set (X:=reference_from_bits Binary32 scale) in *.
  set (Y:=reference_from_bits Binary32 diff) in *.
  assert (Exact:(Rabs (reference_real Binary32 X * reference_real Binary32 Y) <= bpow radix2 (Bs + 4))%R).
  { rewrite Rabs_mult,bpow_plus;apply Rmult_le_compat;try apply Rabs_pos;[apply Rlt_le;exact Bscale|exact Bdiff]. }
  pose proof (fp32_round_bound _ _ Exact ltac:(lia)) as Round.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32) (reference_precision_bounded Binary32)
    (fun _ _ => reference_nan Binary32) (reference_mode NearestEven) X Y) as C.
  assert (NoOvf:(Rabs (reference_round Binary32 NearestEven (reference_real Binary32 X * reference_real Binary32 Y)) < bpow radix2 128)%R).
  { eapply Rle_lt_trans;[exact Round|apply bpow_lt;lia]. }
  rewrite Rlt_bool_true in C by exact NoOvf.
  destruct C as [Real [Finite _]].
  assert (FinW:reference_finite Binary32 (reference_from_bits Binary32 dequant) = true).
  { rewrite Prod;unfold reference_finite,reference_binary;rewrite Finite;unfold reference_finite in FinS,FinD;
    rewrite FinS,FinD;reflexivity. }
  destruct (finite_units_complete Binary32 dequant Valid FinW) as [u U].
  exists u;split;[exact U|].
  destruct (finite_units_reference Binary32 dequant u U) as [_ RealU].
  assert (BoundR:(Rabs (reference_real Binary32 (reference_from_bits Binary32 dequant)) <= bpow radix2 (Bs + 4))%R).
  { rewrite Prod;unfold reference_real at 1,reference_binary;rewrite Real;exact Round. }
  rewrite RealU in BoundR;change (floating_unit_exponent Binary32) with (-149) in BoundR.
  rewrite Rabs_mult,<-abs_IZR,(Rabs_pos_eq (bpow radix2 (-149))) in BoundR by apply bpow_ge_0.
  apply le_IZR;rewrite (IZR_Zpower radix2) by lia;rewrite bpow_plus.
  apply Rmult_le_reg_r with (bpow radix2 (-149));[apply bpow_gt_0|].
  rewrite Rmult_assoc,<-bpow_plus;change (149 + -149) with 0;cbn [bpow];rewrite Rmult_1_r;exact BoundR.
Qed.

(** Product norm bound for a list of bounded terms. *)
Lemma awq_terms_norm_bound : forall terms cap,
  0 <= cap ->
  Forall (fun t => term_finiteb t = true /\ Z.abs (term_product t) <= cap) terms ->
  Forall (fun t => term_finiteb t = true) terms /\
  term_units_norm terms <= Z.of_nat (length terms) * cap.
Proof.
  induction terms as [|t rest IH];intros cap Hcap H;cbn [length];unfold term_units_norm in *.
  - split;[constructor|cbn;lia].
  - inversion H as [|? ? [Ft Bt] Hrest];subst.
    destruct (IH cap Hcap Hrest) as [FinR NormR].
    split;[constructor;assumption|].
    cbn [map reduction_terms_norm];rewrite Nat2Z.inj_succ;lia.
Qed.

(** ** 2. Combinatorial lane partitioning: tiled + tail 4-word blocks = lane_terms *)
Definition awq_lane_assign (k:nat) : nat := ((k / 32) mod 32)%nat.

Lemma filter_combine_app : forall {A} (f:nat*A->bool) (s:nat) (xs ys:list A),
  filter f (combine (seq s (length (xs ++ ys))) (xs ++ ys)) =
  filter f (combine (seq s (length xs)) xs) ++
  filter f (combine (seq (s + length xs) (length ys)) ys).
Proof.
  intros A f s xs;revert s;induction xs as [|x xs IH];intros s ys;cbn [length app seq combine filter].
  - rewrite Nat.add_0_r;reflexivity.
  - specialize (IH (S s) ys);rewrite Nat.add_succ_r;destruct (f (s, x));[cbn [app];f_equal;exact IH|exact IH].
Qed.

Lemma awq_block32_lane_terms : forall (xs:list (Z*Z)) (base block l:nat),
  length xs = 32%nat ->
  base = (block * 32)%nat ->
  map snd (filter (fun p => Nat.eqb (awq_lane_assign (fst p)) l) (combine (seq base (length xs)) xs)) =
  if Nat.eqb (block mod 32) l then xs else [].
Proof.
  intros xs base block l Hlen Hbase.
  assert (All:forall p, In p (combine (seq base (length xs)) xs) -> awq_lane_assign (fst p) = (block mod 32)%nat).
  { intros [i v] Hin.
    pose proof (in_combine_l _ _ _ _ Hin) as Iseq.
    apply in_seq in Iseq;cbn [fst];unfold awq_lane_assign.
    replace (i / 32)%nat with block.
    - reflexivity.
    - apply Nat.div_unique with (r:=(i - block * 32)%nat);lia. }
  destruct (Nat.eqb (block mod 32) l) eqn:Eq.
  - assert (Hf:filter (fun p => Nat.eqb (awq_lane_assign (fst p)) l) (combine (seq base (length xs)) xs) =
               combine (seq base (length xs)) xs).
    { clear Hlen Hbase;induction (combine (seq base (length xs)) xs) as [|p ps IH];[reflexivity|].
      cbn [filter];rewrite (All p (or_introl eq_refl)),Eq,IH;[reflexivity|intros q Hq;apply All;right;exact Hq]. }
    rewrite Hf;apply map_snd_combine_seq.
  - assert (Hf:filter (fun p => Nat.eqb (awq_lane_assign (fst p)) l) (combine (seq base (length xs)) xs) = []).
    { clear Hlen Hbase;induction (combine (seq base (length xs)) xs) as [|p ps IH];[reflexivity|].
      cbn [filter];rewrite (All p (or_introl eq_refl)),Eq,IH;[reflexivity|intros q Hq;apply All;right;exact Hq]. }
    rewrite Hf;reflexivity.
Qed.

Lemma awq_blocks_lane_terms_prefix : forall (blk:nat->list (Z*Z)) (count base_blk l:nat),
  (forall b, length (blk b) = 32%nat) ->
  (count <= 32)%nat ->
  (base_blk mod 32 = 0)%nat ->
  map snd (filter (fun p => Nat.eqb (awq_lane_assign (fst p)) l)
    (combine (seq (base_blk * 32) (length (flat_map blk (seq base_blk count)))) (flat_map blk (seq base_blk count)))) =
  if (l <? count)%nat then blk (base_blk + l)%nat else [].
Proof.
  intros blk count base_blk l Hlen Hcnt Hmod.
  induction count as [|c IH].
  - cbn [seq flat_map length combine filter map];destruct (Nat.ltb_spec l 0);[lia|reflexivity].
  - rewrite seq_S,flat_map_app;cbn [flat_map];rewrite app_nil_r.
    rewrite filter_combine_app,map_app.
    assert (Lpre:length (flat_map blk (seq base_blk c)) = (c * 32)%nat).
    { clear IH Hcnt Hmod;induction c as [|c' IHc];[reflexivity|].
      rewrite seq_S,flat_map_app;cbn [flat_map];rewrite app_nil_r,length_app,IHc,Hlen;lia. }
    rewrite (IH ltac:(lia)).
    replace (base_blk * 32 + length (flat_map blk (seq base_blk c)))%nat with ((base_blk + c) * 32)%nat by lia.
    rewrite (awq_block32_lane_terms (blk (base_blk + c)%nat) ((base_blk + c) * 32)%nat (base_blk + c)%nat l (Hlen _) eq_refl).
    assert (Hmodc:((base_blk + c) mod 32 = c)%nat).
    { rewrite Nat.Div0.add_mod,Hmod,Nat.add_0_l,Nat.Div0.mod_mod,Nat.mod_small by lia;reflexivity. }
    rewrite Hmodc.
    destruct (Nat.ltb_spec l c);destruct (Nat.eqb_spec c l);destruct (Nat.ltb_spec l (S c));try lia;
      try (rewrite app_nil_r;reflexivity);try (subst l;reflexivity).
Qed.

Theorem awq_lane_terms_tiled_tail : forall (blk:nat->list (Z*Z)) (full tail l:nat),
  (forall b, length (blk b) = 32%nat) ->
  (tail < 32)%nat -> (l < 32)%nat ->
  lane_terms awq_lane_assign l (flat_map blk (seq 0 (full * 32 + tail))) =
  flat_map (fun t => blk (t * 32 + l)%nat) (seq 0 full) ++
  (if (l <? tail)%nat then blk (full * 32 + l)%nat else []).
Proof.
  intros blk full tail l Hlen Htail Hl.
  unfold lane_terms.
  rewrite seq_app,flat_map_app,Nat.add_0_l,filter_combine_app,map_app.
  assert (Lblk:forall start cnt, length (flat_map blk (seq start cnt)) = (cnt * 32)%nat).
  { intros start cnt;induction cnt as [|c IHc];[reflexivity|].
    rewrite seq_S,flat_map_app;cbn [flat_map];rewrite app_nil_r,length_app,IHc,Hlen;lia. }
  assert (Htail_part:
    map snd (filter (fun p => Nat.eqb (awq_lane_assign (fst p)) l)
      (combine (seq (0 + length (flat_map blk (seq 0 (full * 32)))) (length (flat_map blk (seq (full * 32) tail))))
        (flat_map blk (seq (full * 32) tail)))) =
    if (l <? tail)%nat then blk (full * 32 + l)%nat else []).
  { rewrite Nat.add_0_l,Lblk.
    apply awq_blocks_lane_terms_prefix;[exact Hlen|lia|rewrite Nat.Div0.mod_mul;reflexivity]. }
  rewrite Htail_part;f_equal.
  clear Htail_part Htail tail.
  induction full as [|f IH].
  - cbn [seq flat_map length combine filter map];reflexivity.
  - replace (S f * 32)%nat with (f * 32 + 32)%nat by lia.
  rewrite seq_app,flat_map_app,Nat.add_0_l,filter_combine_app,map_app,IH.
  rewrite (seq_S f 0),flat_map_app;cbn [flat_map];rewrite app_nil_r,Nat.add_0_l.
  f_equal;rewrite Nat.add_0_l,Lblk.
  pose proof (awq_blocks_lane_terms_prefix blk 32 (f * 32) l Hlen ltac:(lia) (Nat.Div0.mod_mul f 32)) as H32.
  destruct (Nat.ltb_spec l 32);[exact H32|lia].
Qed.
