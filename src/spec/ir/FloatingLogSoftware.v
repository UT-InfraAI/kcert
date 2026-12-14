(** * Declared FP32 natural logarithm and log1p engines.
    [fp32-log-approx/v1] and [fp32-log1p-approx/v1] are defined as the
    reference execution of fixed straight graphs of strict nearest-even FP32
    FMA, addition and multiplication, exact 32-bit integer operations and
    selections. Arithmetic sites are the SSA identifiers of the printed
    expansion. The scalar error bounds are separate numerical theorems. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices
 FloatingChoicePatch FloatingExpSoftware FloatingExpExpansionTrace FloatingApproxSoftware.
Open Scope Z_scope.

(** Signed reading and exact word steps of the exponent/mantissa split. *)
Definition fp32_signed_word word := if 2147483648 <=? word then word-4294967296 else word.
(** [e = (bits - 0x3f3504f3) >>s 23]. *)
Definition fp32_log_exponent word :=
 fp32_word_wrap (Z.shiftr (fp32_signed_word (fp32_word_wrap (word-1060439283))) 23).
(** [bits(m) = bits - (e << 23)], so [m] lies in [[0x3f3504f3, 2*0x3f3504f3)]. *)
Definition fp32_log_mantissa word :=
 fp32_word_wrap (word-fp32_word_wrap (Z.shiftl (fp32_log_exponent word) 23)).
(** [bits(1.5*2^23 + e) = e + 0x4b400000]. *)
Definition fp32_log_exponent_word word := fp32_word_wrap (fp32_log_exponent word+1262485504).

(** The kernel [f + f^2*Q(f)]: seven Horner FMAs on the coefficients
    [0x3db60889 0xbe13457e 0x3e18882b 0xbe298f6b 0x3e4c6bfa 0xbe800303
    0x3eaaab75 0xbefffffb], then [fma(q0, s, f)] with [s = f*f]. *)
Definition fp32_log_poly (choices:fp32_arithmetic_choices) (site:nat) (f s:Z) : Z :=
 let q6:=fp32_choice_fma choices site 1035339913 f 3188934014 in
 let q5:=fp32_choice_fma choices (site+2) q6 f 1041795115 in
 let q4:=fp32_choice_fma choices (site+4) q5 f 3190394731 in
 let q3:=fp32_choice_fma choices (site+6) q4 f 1045195770 in
 let q2:=fp32_choice_fma choices (site+8) q3 f 3196060419 in
 let q1:=fp32_choice_fma choices (site+10) q2 f 1051372405 in
 let q0:=fp32_choice_fma choices (site+12) q1 f 3204448251 in
 fp32_choice_fma choices (site+13) q0 s f.

(** Graph of [fp32-log-approx/v1]: subnormal inputs are scaled by 2^23;
    [x = m*2^e'] with [e'] read back as a float; [f = m-1];
    [r = fma(e', ln2, f+f^2*Q(f))]; exact selections for [+infinity], NaN
    and negative inputs, and zeros. *)
Definition fp32_log_approx_graph (choices:fp32_arithmetic_choices) raw : Z :=
 let subnormal:=raw <? 8388608 in
 let scaled:=fp32_choice_binary choices 6 ComputeMultiply raw 1258291200 in
 let input:=if subnormal then scaled else raw in
 let bias:=if subnormal then 3409969175 else 3409969152 in
 let exponent:=fp32_choice_binary choices 22 ComputeAdd (fp32_log_exponent_word input) bias in
 let reduced:=fp32_choice_binary choices 24 ComputeAdd (fp32_log_mantissa input) 3212836864 in
 let square:=fp32_choice_binary choices 25 ComputeMultiply reduced reduced in
 let polynomial:=fp32_log_poly choices 28 reduced square in
 let result:=fp32_choice_fma choices 43 exponent 1060205080 polynomial in
 if raw mod 2147483648 =? 0 then 4286578688 else
 if 2139095040 <? raw then 2143289344 else
 if raw =? 2139095040 then 2139095040 else result.
Definition fp32_log_approx raw : option Z :=
 if floating_raw_validb Binary32 raw then Some (fp32_log_approx_graph fp32_reference_choices raw) else None.

(** Graph of [fp32-log1p-approx/v1]: [u = x+1]; the split of [u]; the kernel
    argument is [x] itself when the exponent of [u] is zero and [m-1]
    otherwise; exact selections for [-0], NaN, [x < -1], [x = -1] and
    [+infinity]. *)
Definition fp32_log1p_approx_graph (choices:fp32_arithmetic_choices) raw : Z :=
 let sum:=fp32_choice_binary choices 4 ComputeAdd raw 1065353216 in
 let exponent:=fp32_choice_binary choices 17 ComputeAdd (fp32_log_exponent_word sum) 3409969152 in
 let shifted:=fp32_choice_binary choices 19 ComputeAdd (fp32_log_mantissa sum) 3212836864 in
 let reduced:=if fp32_log_exponent sum =? 0 then raw else shifted in
 let square:=fp32_choice_binary choices 23 ComputeMultiply reduced reduced in
 let polynomial:=fp32_log_poly choices 26 reduced square in
 let result:=fp32_choice_fma choices 41 exponent 1060205080 polynomial in
 if raw =? 2147483648 then raw else
 if 2139095040 <? raw mod 2147483648 then 2143289344 else
 if 3212836864 <? raw then 2143289344 else
 if raw =? 3212836864 then 4286578688 else
 if raw =? 2139095040 then 2139095040 else result.
Definition fp32_log1p_approx raw : option Z :=
 if floating_raw_validb Binary32 raw then Some (fp32_log1p_approx_graph fp32_reference_choices raw) else None.

Lemma fp32_log_exponent_valid : forall word,floating_raw_valid Binary32 (fp32_log_exponent word).
Proof. intros;apply fp32_word_wrap_valid. Qed.
Lemma fp32_log_mantissa_valid : forall word,floating_raw_valid Binary32 (fp32_log_mantissa word).
Proof. intros;apply fp32_word_wrap_valid. Qed.
Lemma fp32_log_exponent_word_valid : forall word,floating_raw_valid Binary32 (fp32_log_exponent_word word).
Proof. intros;apply fp32_word_wrap_valid. Qed.
Lemma fp32_log_poly_valid : forall choices site f s,
 floating_raw_valid Binary32 f -> floating_raw_valid Binary32 s ->
 floating_raw_valid Binary32 (fp32_log_poly choices site f s).
Proof.
 intros choices site f s F S;unfold fp32_log_poly.
 repeat (apply fp32_choice_fma_valid;try assumption;try (apply fp32_constant_valid;lia)).
Qed.
Ltac fp32_log_valid_step :=
 first [assumption|apply fp32_log_poly_valid|apply fp32_choice_fma_valid|apply fp32_choice_binary_valid
  |apply fp32_log_mantissa_valid|apply fp32_log_exponent_word_valid|apply fp32_word_wrap_valid
  |apply fp32_constant_valid;lia].
Theorem fp32_log_approx_graph_valid : forall choices raw,
 floating_raw_valid Binary32 raw -> floating_raw_valid Binary32 (fp32_log_approx_graph choices raw).
Proof.
 intros choices raw Valid;unfold fp32_log_approx_graph;cbv zeta.
 repeat match goal with |- context[if ?test then _ else _]=>destruct test end;repeat fp32_log_valid_step.
Qed.
Theorem fp32_log1p_approx_graph_valid : forall choices raw,
 floating_raw_valid Binary32 raw -> floating_raw_valid Binary32 (fp32_log1p_approx_graph choices raw).
Proof.
 intros choices raw Valid;unfold fp32_log1p_approx_graph;cbv zeta.
 repeat match goal with |- context[if ?test then _ else _]=>destruct test end;repeat fp32_log_valid_step.
Qed.

Theorem fp32_log_approx_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_log_approx raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;unfold fp32_log_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 eexists;split;[reflexivity|apply fp32_log_approx_graph_valid;exact Valid].
Qed.
Theorem fp32_log1p_approx_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_log1p_approx raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;unfold fp32_log1p_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 eexists;split;[reflexivity|apply fp32_log1p_approx_graph_valid;exact Valid].
Qed.
Theorem fp32_log_approx_valid : forall raw result,
 fp32_log_approx raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed;unfold fp32_log_approx in Computed.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|discriminate].
 apply floating_raw_validb_spec in Valid.
 injection Computed as <-;apply fp32_log_approx_graph_valid;exact Valid.
Qed.
Theorem fp32_log1p_approx_valid : forall raw result,
 fp32_log1p_approx raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed;unfold fp32_log1p_approx in Computed.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|discriminate].
 apply floating_raw_validb_spec in Valid.
 injection Computed as <-;apply fp32_log1p_approx_graph_valid;exact Valid.
Qed.
Theorem fp32_log_approx_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_log_approx raw=None.
Proof.
 intros raw Invalid;unfold fp32_log_approx.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[apply floating_raw_validb_spec in Valid;contradiction|reflexivity].
Qed.
Theorem fp32_log1p_approx_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_log1p_approx raw=None.
Proof.
 intros raw Invalid;unfold fp32_log1p_approx.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[apply floating_raw_validb_spec in Valid;contradiction|reflexivity].
Qed.

(** NaN inputs give the canonical NaN. *)
Theorem fp32_log_approx_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_log_approx raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;apply floating_nanb_spec in NaN;rewrite fp32_nan_guard_magnitude in NaN by assumption.
 apply Z.ltb_lt in NaN.
 unfold fp32_log_approx,fp32_log_approx_graph;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);cbv zeta.
 assert (Magnitude:=Z.mod_pos_bound raw 2147483648 ltac:(lia)).
 assert (Bound:raw mod 2147483648<=raw) by (apply Z.mod_le;unfold floating_raw_valid in Valid;cbn in Valid;lia).
 rewrite (proj2 (Z.eqb_neq (raw mod 2147483648) 0) ltac:(lia)),(proj2 (Z.ltb_lt 2139095040 raw) ltac:(lia)).
 reflexivity.
Qed.
Theorem fp32_log1p_approx_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_log1p_approx raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;apply floating_nanb_spec in NaN;rewrite fp32_nan_guard_magnitude in NaN by assumption.
 unfold fp32_log1p_approx,fp32_log1p_approx_graph;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);cbv zeta.
 rewrite NaN.
 destruct (raw =? 2147483648) eqn:Zero;[|reflexivity].
 apply Z.eqb_eq in Zero;subst raw;discriminate.
Qed.
Theorem fp32_log_approx_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_log_approx first=fp32_log_approx second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 rewrite fp32_log_approx_nan,fp32_log_approx_nan by assumption;reflexivity.
Qed.
Theorem fp32_log1p_approx_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_log1p_approx first=fp32_log1p_approx second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 rewrite fp32_log1p_approx_nan,fp32_log1p_approx_nan by assumption;reflexivity.
Qed.

(** Exact special values. *)
Theorem fp32_log_approx_positive_infinity : fp32_log_approx 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_log_approx_signed_zero : forall (negative:bool),
 fp32_log_approx (if negative then 2147483648 else 0)=Some 4286578688.
Proof. intros [];vm_compute;reflexivity. Qed.
Theorem fp32_log_approx_one : fp32_log_approx 1065353216=Some 0.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_log_approx_negative : forall raw,2147483648<raw<4294967296 ->
 fp32_log_approx raw=Some 2143289344.
Proof.
 intros raw Range;unfold fp32_log_approx,fp32_log_approx_graph.
 rewrite (proj2 (floating_raw_validb_spec Binary32 raw) ltac:(unfold floating_raw_valid;cbn;lia));cbv zeta.
 assert (Magnitude:raw mod 2147483648=raw-2147483648).
 { rewrite Z.mod_eq by lia;assert (Q:raw/2147483648=1) by (symmetry;apply Z.div_unique with (raw-2147483648);lia).
   rewrite Q;lia. }
 rewrite Magnitude,(proj2 (Z.eqb_neq (raw-2147483648) 0) ltac:(lia)),(proj2 (Z.ltb_lt 2139095040 raw) ltac:(lia)).
 reflexivity.
Qed.
Theorem fp32_log1p_approx_positive_infinity : fp32_log1p_approx 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_log1p_approx_minus_one : fp32_log1p_approx 3212836864=Some 4286578688.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_log1p_approx_signed_zero : forall (negative:bool),
 fp32_log1p_approx (if negative then 2147483648 else 0)=Some (if negative then 2147483648 else 0).
Proof. intros [];vm_compute;reflexivity. Qed.
Theorem fp32_log1p_approx_below_minus_one : forall raw,3212836864<raw<4294967296 ->
 fp32_log1p_approx raw=Some 2143289344.
Proof.
 intros raw Range;unfold fp32_log1p_approx,fp32_log1p_approx_graph.
 rewrite (proj2 (floating_raw_validb_spec Binary32 raw) ltac:(unfold floating_raw_valid;cbn;lia));cbv zeta.
 rewrite (proj2 (Z.eqb_neq raw 2147483648) ltac:(lia)).
 destruct (2139095040 <? raw mod 2147483648);[reflexivity|].
 rewrite (proj2 (Z.ltb_lt 3212836864 raw) ltac:(lia));reflexivity.
Qed.
