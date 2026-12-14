(** * Declared FP32 error function engine.
    [fp32-erf-approx/v1] is defined as the reference execution of a fixed
    graph of strict nearest-even FP32 FMA, addition and multiplication, exact
    32-bit integer operations and selections. The graph has two straight
    paths that share an integer classification of [|x|]; the printed
    expansion runs only the selected path. Arithmetic sites are the SSA
    identifiers of the printed expansion. The scalar error bound is a
    separate numerical theorem. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices
 FloatingChoicePatch FloatingExpSoftware FloatingExpExpansionTrace FloatingApproxSoftware.
Open Scope Z_scope.

(** [|x| < 1]: [s = x*x], six Horner FMAs in [s] on the words
    [0x38a4b519 0xba51fb80 0x3baa02d9 0xbcdbfc87 0x3de7167c 0xbec0939f
    0x3e0375d4], then [fma(p, x, x)]. *)
Definition fp32_erf_small_poly (choices:fp32_arithmetic_choices) (s:Z) : Z :=
 let q5:=fp32_choice_fma choices 10 950318361 s 3125934976 in
 let q4:=fp32_choice_fma choices 12 q5 s 1000997593 in
 let q3:=fp32_choice_fma choices 14 q4 s 3168533639 in
 let q2:=fp32_choice_fma choices 16 q3 s 1038554748 in
 let q1:=fp32_choice_fma choices 18 q2 s 3200291743 in
 fp32_choice_fma choices 20 q1 s 1040414164.
Definition fp32_erf_small_graph (choices:fp32_arithmetic_choices) raw : Z :=
 let square:=fp32_choice_binary choices 7 ComputeMultiply raw raw in
 let polynomial:=fp32_erf_small_poly choices square in
 fp32_choice_fma choices 21 polynomial raw raw.

(** [1 <= |x| < 4]: [v = |x| - 2.5] (exact), fourteen Horner FMAs in [v]
    for [-erfc(|x|)] on the words [0x35708dfd 0x3508b914 0xb7844584
    0x3794533b 0x38aa6850 0xb98dc439 0x398784b3 0x3a12d147 0xbb3753ba
    0x3bc8308c 0xbc0d462b 0x3c08d5a2 0xbbb271a3 0x3b0ebff4 0xb9d55c4c],
    then [+1]. *)
Definition fp32_erf_large_poly (choices:fp32_arithmetic_choices) (v:Z) : Z :=
 let q13:=fp32_choice_fma choices 27 896568829 v 889764116 in
 let q12:=fp32_choice_fma choices 29 q13 v 3078899076 in
 let q11:=fp32_choice_fma choices 31 q12 v 932467515 in
 let q10:=fp32_choice_fma choices 33 q11 v 950691920 in
 let q9:=fp32_choice_fma choices 35 q10 v 3113075769 in
 let q8:=fp32_choice_fma choices 37 q9 v 965182643 in
 let q7:=fp32_choice_fma choices 39 q8 v 974311751 in
 let q6:=fp32_choice_fma choices 41 q7 v 3140965306 in
 let q5:=fp32_choice_fma choices 43 q6 v 1002975372 in
 let q4:=fp32_choice_fma choices 45 q5 v 3154986539 in
 let q3:=fp32_choice_fma choices 47 q4 v 1007211938 in
 let q2:=fp32_choice_fma choices 49 q3 v 3149033891 in
 let q1:=fp32_choice_fma choices 51 q2 v 990822388 in
 fp32_choice_fma choices 53 q1 v 3117767756.
(** The large path. [|x| >= 4], including infinity, gives exactly 1; the
    sign of [x] is added back as an integer; NaN gives the canonical NaN. *)
Definition fp32_erf_large_graph (choices:fp32_arithmetic_choices) raw : Z :=
 let magnitude:=raw mod 2147483648 in
 let shifted:=fp32_choice_binary choices 24 ComputeAdd magnitude 3223322624 in
 let polynomial:=fp32_erf_large_poly choices shifted in
 let unsigned:=fp32_choice_binary choices 55 ComputeAdd polynomial 1065353216 in
 let saturated:=if 1082130431 <? magnitude then 1065353216 else unsigned in
 let signed:=fp32_word_wrap (saturated+(raw-magnitude)) in
 if 2139095040 <? magnitude then 2143289344 else signed.
(** Graph of [fp32-erf-approx/v1]: the small path for [|x| < 1] and the
    large path otherwise. *)
Definition fp32_erf_approx_graph (choices:fp32_arithmetic_choices) raw : Z :=
 if raw mod 2147483648 <? 1065353216 then fp32_erf_small_graph choices raw else fp32_erf_large_graph choices raw.
Definition fp32_erf_approx raw : option Z :=
 if floating_raw_validb Binary32 raw then Some (fp32_erf_approx_graph fp32_reference_choices raw) else None.

Lemma fp32_erf_small_poly_valid : forall choices s,
 floating_raw_valid Binary32 s -> floating_raw_valid Binary32 (fp32_erf_small_poly choices s).
Proof.
 intros choices s S;unfold fp32_erf_small_poly.
 repeat (apply fp32_choice_fma_valid;try assumption;try (apply fp32_constant_valid;lia)).
Qed.
Lemma fp32_erf_large_poly_valid : forall choices v,
 floating_raw_valid Binary32 v -> floating_raw_valid Binary32 (fp32_erf_large_poly choices v).
Proof.
 intros choices v V;unfold fp32_erf_large_poly.
 repeat (apply fp32_choice_fma_valid;try assumption;try (apply fp32_constant_valid;lia)).
Qed.
Lemma fp32_erf_magnitude_valid : forall raw,floating_raw_valid Binary32 (raw mod 2147483648).
Proof. intros raw;apply fp32_constant_valid;pose proof (Z.mod_pos_bound raw 2147483648 ltac:(lia));lia. Qed.
Theorem fp32_erf_approx_graph_valid : forall choices raw,
 floating_raw_valid Binary32 raw -> floating_raw_valid Binary32 (fp32_erf_approx_graph choices raw).
Proof.
 intros choices raw Valid;unfold fp32_erf_approx_graph,fp32_erf_small_graph,fp32_erf_large_graph;cbv zeta.
 destruct (raw mod 2147483648 <? 1065353216).
 - apply fp32_choice_fma_valid;try assumption.
   apply fp32_erf_small_poly_valid,fp32_choice_binary_valid;assumption.
 - destruct (2139095040 <? raw mod 2147483648);[apply fp32_constant_valid;lia|apply fp32_word_wrap_valid].
Qed.
Theorem fp32_erf_approx_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_erf_approx raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;unfold fp32_erf_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 eexists;split;[reflexivity|apply fp32_erf_approx_graph_valid;exact Valid].
Qed.
Theorem fp32_erf_approx_valid : forall raw result,
 fp32_erf_approx raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed;unfold fp32_erf_approx in Computed.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|discriminate].
 apply floating_raw_validb_spec in Valid.
 injection Computed as <-;apply fp32_erf_approx_graph_valid;exact Valid.
Qed.
Theorem fp32_erf_approx_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_erf_approx raw=None.
Proof.
 intros raw Invalid;unfold fp32_erf_approx.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[apply floating_raw_validb_spec in Valid;contradiction|reflexivity].
Qed.

(** NaN inputs give the canonical NaN. *)
Theorem fp32_erf_approx_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_erf_approx raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;apply floating_nanb_spec in NaN;rewrite fp32_nan_guard_magnitude in NaN by assumption.
 apply Z.ltb_lt in NaN.
 unfold fp32_erf_approx,fp32_erf_approx_graph,fp32_erf_large_graph;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 cbv zeta.
 rewrite (proj2 (Z.ltb_ge (raw mod 2147483648) 1065353216) ltac:(lia)).
 rewrite (proj2 (Z.ltb_lt 2139095040 (raw mod 2147483648)) NaN);reflexivity.
Qed.
Theorem fp32_erf_approx_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_erf_approx first=fp32_erf_approx second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 rewrite fp32_erf_approx_nan,fp32_erf_approx_nan by assumption;reflexivity.
Qed.

(** Exact special values. *)
Theorem fp32_erf_approx_positive_infinity : fp32_erf_approx 2139095040=Some 1065353216.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_erf_approx_negative_infinity : fp32_erf_approx 4286578688=Some 3212836864.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_erf_approx_signed_zero : forall (negative:bool),
 fp32_erf_approx (if negative then 2147483648 else 0)=Some (if negative then 2147483648 else 0).
Proof. intros [];vm_compute;reflexivity. Qed.
