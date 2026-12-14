(** * Blockwise-scaled FP8 tensors (#1549).
    A tensor stores FP8 words and one [Binary32] scale per block of [block]
    consecutive elements. Dequantization widens each word exactly and
    multiplies it by its block scale in [Binary32]; quantization multiplies by
    the block's inverse scale in [Binary32] and narrows with saturation. The
    file proves per-element error bounds (FP32 rounding: 2^-24 relative plus
    2^-150 absolute; FP8 rounding from [Fp8Quantize]), the saturating case,
    a round-trip bound, and that both operations preserve length and succeed
    on valid words. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Reals.Reals Lra List Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingUnits FloatingRounding
  Fp8Quantize.
Import ListNotations.
Open Scope Z_scope.

Local Notation D f raw := (floating_compute_decode_desc (floating_format_desc f) raw).
Local Notation real f raw := (specfloat_real (floating_compute_decode_desc (floating_format_desc f) raw)).
Local Notation finite f raw := (specfloat_finite (floating_compute_decode_desc (floating_format_desc f) raw)).

(** ** Format constants *)
Definition fp8_max_real (fp8 : floating_format) : R :=
  match fp8 with Float8E4M3FN => 448 | Float8E5M2 => 57344 | _ => 0 end%R.
Definition fp8_precision (fp8 : floating_format) : Z :=
  match fp8 with Float8E4M3FN => 4 | Float8E5M2 => 3 | _ => 0 end.
Definition fp8_unit_exponent (fp8 : floating_format) : Z :=
  match fp8 with Float8E4M3FN => -9 | Float8E5M2 => -16 | _ => 0 end.

(** ** Indexed elementwise map with failure *)
Fixpoint map_index_opt (f : nat -> Z -> option Z) (start : nat) (xs : list Z) : option (list Z) :=
  match xs with
  | [] => Some []
  | x :: rest =>
      match f start x with
      | Some y => match map_index_opt f (S start) rest with Some ys => Some (y :: ys) | None => None end
      | None => None
      end
  end.

Lemma map_index_opt_spec : forall f xs start ys, map_index_opt f start xs = Some ys ->
  length ys = length xs /\
  forall i x, nth_error xs i = Some x -> exists y, f (start + i)%nat x = Some y /\ nth_error ys i = Some y.
Proof.
  intros f xs. induction xs as [|x rest IH]; intros start ys H; cbn in H.
  - injection H as <-. split; [reflexivity|]. intros [|i] ? Hi; discriminate.
  - destruct (f start x) as [y|] eqn:Hf; [|discriminate].
    destruct (map_index_opt f (S start) rest) as [ys'|] eqn:Hr; [|discriminate].
    injection H as <-. destruct (IH _ _ Hr) as [Hl Hn]. split; [cbn; lia|].
    intros [|i] x' Hi; cbn in Hi.
    + injection Hi as <-. exists y. rewrite Nat.add_0_r. split; [exact Hf|reflexivity].
    + destruct (Hn i x' Hi) as [y' [Hy' Hny']]. exists y'.
      replace (start + S i)%nat with (S start + i)%nat by lia. split; assumption.
Qed.

Lemma map_index_opt_total : forall f xs start,
  (forall i x, nth_error xs i = Some x -> exists y, f (start + i)%nat x = Some y) ->
  exists ys, map_index_opt f start xs = Some ys.
Proof.
  intros f xs. induction xs as [|x rest IH]; intros start H; cbn.
  - eexists; reflexivity.
  - destruct (H 0%nat x eq_refl) as [y Hy]. rewrite Nat.add_0_r in Hy. rewrite Hy.
    destruct (IH (S start)) as [ys Hys].
    + intros i x' Hi. destruct (H (S i) x' Hi) as [y' Hy'].
      exists y'. replace (S start + i)%nat with (start + S i)%nat by lia. exact Hy'.
    + rewrite Hys. eexists; reflexivity.
Qed.

(** ** The operations *)
Definition fp8_dequantize_element fp8 block scales i q : option Z :=
  match nth_error scales (i / block)%nat with
  | Some s =>
      match floating_compute_format_sat fp8 Binary32 NearestEven false q with
      | Some w => floating_compute_binary Binary32 NearestEven ComputeMultiply w s
      | None => None
      end
  | None => None
  end.

Definition fp8_block_dequantize fp8 (block : nat) (scales values : list Z) : option (list Z) :=
  if (block =? 0)%nat then None
  else map_index_opt (fp8_dequantize_element fp8 block scales) 0 values.

Definition fp8_quantize_element fp8 block inverse_scales i x : option Z :=
  match nth_error inverse_scales (i / block)%nat with
  | Some s =>
      match floating_compute_binary Binary32 NearestEven ComputeMultiply x s with
      | Some m => floating_compute_format_sat Binary32 fp8 NearestEven true m
      | None => None
      end
  | None => None
  end.

Definition fp8_block_quantize fp8 (block : nat) (inverse_scales xs : list Z) : option (list Z) :=
  if (block =? 0)%nat then None
  else map_index_opt (fp8_quantize_element fp8 block inverse_scales) 0 xs.

(** ** Elementary facts *)
Lemma fp32_multiply_valid_args : forall x y r,
  floating_compute_binary Binary32 NearestEven ComputeMultiply x y = Some r ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y.
Proof.
  intros x y r H. unfold floating_compute_binary in H.
  destruct (floating_raw_validb Binary32 x) eqn:Hx, (floating_raw_validb Binary32 y) eqn:Hy;
    cbn in H; try discriminate.
  split; apply floating_raw_validb_spec; assumption.
Qed.

(** FP32 multiplication, read through the descriptor codec. *)
Theorem fp32_multiply_error : forall x y r,
  floating_compute_binary Binary32 NearestEven ComputeMultiply x y = Some r ->
  finite Binary32 x = true -> finite Binary32 y = true ->
  reference_below_overflow Binary32 NearestEven (real Binary32 x * real Binary32 y)%R = true ->
  finite Binary32 r = true /\
  (Rabs (real Binary32 r - real Binary32 x * real Binary32 y) <=
    bpow radix2 (-24) * Rabs (real Binary32 x * real Binary32 y) + bpow radix2 (-150))%R.
Proof.
  intros x y r H Fx Fy Ho.
  destruct (fp32_multiply_valid_args _ _ _ H) as [Vx Vy].
  rewrite !(floating_compute_decode_desc_tagged Binary32) in *.
  rewrite !compute_decode_finite in *. rewrite !compute_decode_real in *.
  exact (compute_multiply_nearest_error Binary32 x y r Vx Vy Fx Fy Ho H).
Qed.

(** FP8 narrowing in the uniform constants. *)
Lemma fp8_narrow_spec : forall fp8 source raw q,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  floating_compute_format_sat source fp8 NearestEven true raw = Some q ->
  finite source raw = true ->
  finite fp8 q = true /\
  ((Rabs (real source raw) <= fp8_max_real fp8)%R ->
    (Rabs (real fp8 q - real source raw) <=
      Rmax (bpow radix2 (- fp8_precision fp8) * Rabs (real source raw))
        (bpow radix2 (fp8_unit_exponent fp8 - 1)))%R) /\
  ((fp8_max_real fp8 < Rabs (real source raw))%R ->
    real fp8 q = if Rlt_bool (real source raw) 0 then (- fp8_max_real fp8)%R else fp8_max_real fp8).
Proof.
  intros fp8 source raw q Hfp8 Hq Hf.
  assert (Hfin : finite fp8 q = true).
  { assert (Hv : floating_raw_valid_desc (floating_format_desc source) raw).
    { unfold floating_compute_format_sat, floating_compute_format_sat_desc in Hq.
      destruct (0 <=? raw) eqn:H1, (raw <? floating_capacity_desc (floating_format_desc source)) eqn:H2;
        cbn in Hq; try discriminate.
      apply Z.leb_le in H1. apply Z.ltb_lt in H2. split; assumption. }
    assert (Hn : D source raw <> S754_nan) by (intro E; rewrite E in Hf; discriminate).
    destruct (fp8_satfinite_finite source fp8 raw Hfp8 Hv Hn) as [q' [Hq' [_ Hf']]].
    rewrite Hq in Hq'. injection Hq' as ->. exact Hf'. }
  split; [exact Hfin|].
  destruct Hfp8; subst fp8; split; intro Hx.
  - exact (e4m3fn_satfinite_error source raw q Hq Hf Hx).
  - exact (e4m3fn_satfinite_saturates source raw q Hq Hf Hx).
  - exact (e5m2_satfinite_error source raw q Hq Hf Hx).
  - exact (e5m2_satfinite_saturates source raw q Hq Hf Hx).
Qed.

(** ** 1. Dequantization error *)
Theorem fp8_block_dequantize_error : forall fp8 block scales values ys i q s,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  fp8_block_dequantize fp8 block scales values = Some ys ->
  nth_error values i = Some q ->
  nth_error scales (i / block)%nat = Some s ->
  finite fp8 q = true -> finite Binary32 s = true ->
  reference_below_overflow Binary32 NearestEven (real fp8 q * real Binary32 s)%R = true ->
  exists y, nth_error ys i = Some y /\ finite Binary32 y = true /\
    (Rabs (real Binary32 y - real fp8 q * real Binary32 s) <=
      bpow radix2 (-24) * Rabs (real fp8 q * real Binary32 s) + bpow radix2 (-150))%R.
Proof.
  intros fp8 block scales values ys i q s Hfp8 Hd Hq Hs Fq Fs Ho.
  unfold fp8_block_dequantize in Hd. destruct (block =? 0)%nat; [discriminate|].
  destruct (map_index_opt_spec _ _ _ _ Hd) as [_ Hn].
  destruct (Hn i q Hq) as [y [Hy Hny]]. exists y. split; [exact Hny|].
  unfold fp8_dequantize_element in Hy. cbn [Nat.add] in Hy. rewrite Hs in Hy.
  destruct (floating_compute_format_sat fp8 Binary32 NearestEven false q) as [w|] eqn:Hw; [|discriminate].
  assert (Vq : floating_raw_valid_desc (floating_format_desc fp8) q).
  { unfold floating_compute_format_sat, floating_compute_format_sat_desc in Hw.
    destruct (0 <=? q) eqn:H1, (q <? floating_capacity_desc (floating_format_desc fp8)) eqn:H2;
      cbn in Hw; try discriminate.
    apply Z.leb_le in H1. apply Z.ltb_lt in H2. split; assumption. }
  assert (Nq : D fp8 q <> S754_nan) by (intro E; rewrite E in Fq; discriminate).
  destruct (fp8_widen_exact fp8 q Hfp8 Vq Nq) as [w' [Hw' [Rw [Fw _]]]].
  rewrite Hw in Hw'. injection Hw' as <-.
  rewrite <- Rw in Ho |- *. rewrite <- Fw in Fq.
  exact (fp32_multiply_error w s y Hy Fq Fs Ho).
Qed.

(** ** 2. Quantization error and saturation *)
Theorem fp8_block_quantize_error : forall fp8 block inverse_scales xs qs i x s,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  fp8_block_quantize fp8 block inverse_scales xs = Some qs ->
  nth_error xs i = Some x ->
  nth_error inverse_scales (i / block)%nat = Some s ->
  finite Binary32 x = true -> finite Binary32 s = true ->
  reference_below_overflow Binary32 NearestEven (real Binary32 x * real Binary32 s)%R = true ->
  exists m q,
    floating_compute_binary Binary32 NearestEven ComputeMultiply x s = Some m /\
    nth_error qs i = Some q /\ finite fp8 q = true /\
    (Rabs (real Binary32 m - real Binary32 x * real Binary32 s) <=
      bpow radix2 (-24) * Rabs (real Binary32 x * real Binary32 s) + bpow radix2 (-150))%R /\
    ((Rabs (real Binary32 m) <= fp8_max_real fp8)%R ->
      (Rabs (real fp8 q - real Binary32 x * real Binary32 s) <=
        (bpow radix2 (-24) * Rabs (real Binary32 x * real Binary32 s) + bpow radix2 (-150)) +
        Rmax (bpow radix2 (- fp8_precision fp8) * Rabs (real Binary32 m))
          (bpow radix2 (fp8_unit_exponent fp8 - 1)))%R) /\
    ((fp8_max_real fp8 < Rabs (real Binary32 m))%R ->
      real fp8 q = if Rlt_bool (real Binary32 m) 0 then (- fp8_max_real fp8)%R else fp8_max_real fp8).
Proof.
  intros fp8 block inverse_scales xs qs i x s Hfp8 Hd Hx Hs Fx Fs Ho.
  unfold fp8_block_quantize in Hd. destruct (block =? 0)%nat; [discriminate|].
  destruct (map_index_opt_spec _ _ _ _ Hd) as [_ Hn].
  destruct (Hn i x Hx) as [q [Hq Hnq]].
  unfold fp8_quantize_element in Hq. cbn [Nat.add] in Hq. rewrite Hs in Hq.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply x s) as [m|] eqn:Hm; [|discriminate].
  exists m, q.
  destruct (fp32_multiply_error x s m Hm Fx Fs Ho) as [Fm Em].
  destruct (fp8_narrow_spec fp8 Binary32 m q Hfp8 Hq Fm) as [Fq [Eq Sq]].
  split; [reflexivity|split; [exact Hnq|split; [exact Fq|split; [exact Em|split; [|exact Sq]]]]].
  intros Hr. specialize (Eq Hr).
  replace (real fp8 q - real Binary32 x * real Binary32 s)%R with
    ((real Binary32 m - real Binary32 x * real Binary32 s) + (real fp8 q - real Binary32 m))%R by ring.
  eapply Rle_trans; [apply Rabs_triang|]. lra.
Qed.

(** ** 3. Round trip of one element *)
Theorem fp8_block_round_trip_error : forall fp8 block inverse_scales scales xs qs ys i x m_inv s,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  fp8_block_quantize fp8 block inverse_scales xs = Some qs ->
  fp8_block_dequantize fp8 block scales qs = Some ys ->
  nth_error xs i = Some x ->
  nth_error inverse_scales (i / block)%nat = Some m_inv ->
  nth_error scales (i / block)%nat = Some s ->
  finite Binary32 x = true -> finite Binary32 m_inv = true -> finite Binary32 s = true ->
  reference_below_overflow Binary32 NearestEven (real Binary32 x * real Binary32 m_inv)%R = true ->
  exists m q y,
    floating_compute_binary Binary32 NearestEven ComputeMultiply x m_inv = Some m /\
    nth_error qs i = Some q /\ nth_error ys i = Some y /\
    (reference_below_overflow Binary32 NearestEven (real fp8 q * real Binary32 s)%R = true ->
     (Rabs (real Binary32 m) <= fp8_max_real fp8)%R ->
     finite Binary32 y = true /\
     (Rabs (real Binary32 y - real Binary32 x * real Binary32 m_inv * real Binary32 s) <=
       (bpow radix2 (-24) * Rabs (real fp8 q * real Binary32 s) + bpow radix2 (-150)) +
       Rabs (real Binary32 s) *
         ((bpow radix2 (-24) * Rabs (real Binary32 x * real Binary32 m_inv) + bpow radix2 (-150)) +
          Rmax (bpow radix2 (- fp8_precision fp8) * Rabs (real Binary32 m))
            (bpow radix2 (fp8_unit_exponent fp8 - 1))))%R).
Proof.
  intros fp8 block inverse_scales scales xs qs ys i x m_inv s Hfp8 Hq Hd Hx Hm Hs Fx Fm Fs Ho.
  destruct (fp8_block_quantize_error fp8 block inverse_scales xs qs i x m_inv Hfp8 Hq Hx Hm Fx Fm Ho)
    as [m [q [Hmul [Hnq [Fq [_ [Eq _]]]]]]].
  unfold fp8_block_dequantize in Hd. destruct (block =? 0)%nat eqn:Hb; [discriminate|].
  destruct (map_index_opt_spec _ _ _ _ Hd) as [_ Hn].
  destruct (Hn i q Hnq) as [y [_ Hny]].
  exists m, q, y. split; [exact Hmul|split; [exact Hnq|split; [exact Hny|]]].
  intros Ho2 Hr.
  assert (Hd' : fp8_block_dequantize fp8 block scales qs = Some ys)
    by (unfold fp8_block_dequantize; rewrite Hb; exact Hd).
  destruct (fp8_block_dequantize_error fp8 block scales qs ys i q s Hfp8 Hd' Hnq Hs Fq Fs Ho2)
    as [y' [Hy' [Fy Ey]]].
  rewrite Hny in Hy'. injection Hy' as <-.
  split; [exact Fy|]. specialize (Eq Hr).
  replace (real Binary32 y - real Binary32 x * real Binary32 m_inv * real Binary32 s)%R with
    ((real Binary32 y - real fp8 q * real Binary32 s) +
     real Binary32 s * (real fp8 q - real Binary32 x * real Binary32 m_inv))%R by ring.
  eapply Rle_trans; [apply Rabs_triang|]. rewrite Rabs_mult.
  apply Rplus_le_compat; [exact Ey|]. apply Rmult_le_compat_l; [apply Rabs_pos|exact Eq].
Qed.

(** ** 4. Structure: length and totality *)
Theorem fp8_block_dequantize_length : forall fp8 block scales values ys,
  fp8_block_dequantize fp8 block scales values = Some ys -> length ys = length values.
Proof.
  intros fp8 block scales values ys H. unfold fp8_block_dequantize in H.
  destruct (block =? 0)%nat; [discriminate|]. exact (proj1 (map_index_opt_spec _ _ _ _ H)).
Qed.

Theorem fp8_block_quantize_length : forall fp8 block inverse_scales xs qs,
  fp8_block_quantize fp8 block inverse_scales xs = Some qs -> length qs = length xs.
Proof.
  intros fp8 block inverse_scales xs qs H. unfold fp8_block_quantize in H.
  destruct (block =? 0)%nat; [discriminate|]. exact (proj1 (map_index_opt_spec _ _ _ _ H)).
Qed.

Lemma block_scale_exists : forall (scales : list Z) block i n,
  (0 < block)%nat -> (i < n)%nat -> (n <= length scales * block)%nat ->
  exists s, nth_error scales (i / block)%nat = Some s.
Proof.
  intros scales block i n Hb Hi Hn.
  destruct (nth_error scales (i / block)) eqn:E; [eexists; reflexivity|].
  apply nth_error_None in E. exfalso.
  assert (i / block < length scales)%nat by (apply Nat.Div0.div_lt_upper_bound; lia). lia.
Qed.

Theorem fp8_block_dequantize_total : forall fp8 block scales values,
  (0 < block)%nat -> (length values <= length scales * block)%nat ->
  Forall (floating_raw_valid_desc (floating_format_desc fp8)) values ->
  Forall (floating_raw_valid Binary32) scales ->
  exists ys, fp8_block_dequantize fp8 block scales values = Some ys.
Proof.
  intros fp8 block scales values Hb Hlen Hv Hs.
  unfold fp8_block_dequantize. destruct (block =? 0)%nat eqn:E; [apply Nat.eqb_eq in E; lia|].
  apply map_index_opt_total. intros i q Hq. cbn [Nat.add].
  assert (Hi : (i < length values)%nat) by (apply nth_error_Some; congruence).
  destruct (block_scale_exists scales block i (length values) Hb Hi Hlen) as [s Hsi].
  unfold fp8_dequantize_element. rewrite Hsi.
  pose proof (proj1 (Forall_forall _ _) Hv q (nth_error_In _ _ Hq)) as Vq.
  pose proof (proj1 (Forall_forall _ _) Hs s (nth_error_In _ _ Hsi)) as Vs.
  destruct (fp8_satfinite_exists (floating_format_desc fp8) (floating_format_desc Binary32) q Vq)
    as [w [_ _]].
  unfold floating_compute_format_sat.
  unfold floating_compute_format_sat_desc. unfold floating_raw_valid_desc in Vq.
  replace ((0 <=? q) && (q <? floating_capacity_desc (floating_format_desc fp8))) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  apply floating_compute_binary_total; [apply fp8_sat_value_valid|exact Vs].
Qed.

Theorem fp8_block_quantize_total : forall fp8 block inverse_scales xs,
  (0 < block)%nat -> (length xs <= length inverse_scales * block)%nat ->
  Forall (floating_raw_valid Binary32) xs ->
  Forall (floating_raw_valid Binary32) inverse_scales ->
  exists qs, fp8_block_quantize fp8 block inverse_scales xs = Some qs.
Proof.
  intros fp8 block inverse_scales xs Hb Hlen Hv Hs.
  unfold fp8_block_quantize. destruct (block =? 0)%nat eqn:E; [apply Nat.eqb_eq in E; lia|].
  apply map_index_opt_total. intros i x Hx. cbn [Nat.add].
  assert (Hi : (i < length xs)%nat) by (apply nth_error_Some; congruence).
  destruct (block_scale_exists inverse_scales block i (length xs) Hb Hi Hlen) as [s Hsi].
  unfold fp8_quantize_element. rewrite Hsi.
  pose proof (proj1 (Forall_forall _ _) Hv x (nth_error_In _ _ Hx)) as Vx.
  pose proof (proj1 (Forall_forall _ _) Hs s (nth_error_In _ _ Hsi)) as Vs.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply x s Vx Vs) as [m Hm].
  rewrite Hm. pose proof (floating_compute_binary_valid _ _ _ _ _ _ Hm) as Vm.
  destruct (fp8_satfinite_exists (floating_format_desc Binary32) (floating_format_desc fp8) m Vm)
    as [q [Hq _]].
  exists q. exact Hq.
Qed.
