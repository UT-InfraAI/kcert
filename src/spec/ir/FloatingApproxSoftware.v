(** * Declared approximate FP32 exponential and division engines.
    [fp32-exp-approx/v1] and [fp32-div-approx/v1] are defined as the reference
    execution of fixed straight graphs of strict nearest-even FP32 FMA,
    addition and multiplication, exact 32-bit integer operations and
    selections. Arithmetic sites are the SSA identifiers of the printed
    expansion. The scalar error bounds are separate numerical theorems. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingResult FloatingScalarChoices
 FloatingChoicePatch FloatingExpSoftware FloatingExpExpansionTrace.
Open Scope Z_scope.

(** Exact unsigned 32-bit word arithmetic of the expansion. *)
Definition fp32_word_wrap value := value mod 4294967296.
Definition fp32_exp_approx_scale polynomial shifter :=
 fp32_word_wrap (polynomial+fp32_word_wrap (Z.shiftl shifter 23)).

(** Graph of [fp32-exp-approx/v1]: [t = fma(x,log2e,1.5*2^23)], [k = t-1.5*2^23],
    [r = fma(k,-ln2,x)], a degree-six Taylor polynomial in Horner form, and the
    exponent field shifted in by an integer addition of [bits(t) << 23]. *)
Definition fp32_exp_approx_graph (choices:fp32_arithmetic_choices) raw : Z :=
 let shifter:=fp32_choice_fma choices 5 raw 1069066811 1262485504 in
 let integer:=fp32_choice_binary choices 7 ComputeAdd shifter 3409969152 in
 let reduced:=fp32_choice_fma choices 9 integer 3207688728 raw in
 let q5:=fp32_choice_fma choices 12 985008993 reduced 1007192201 in
 let q4:=fp32_choice_fma choices 14 q5 reduced 1026206379 in
 let q3:=fp32_choice_fma choices 16 q4 reduced 1042983595 in
 let q2:=fp32_choice_fma choices 18 q3 reduced 1056964608 in
 let q1:=fp32_choice_fma choices 20 q2 reduced 1065353216 in
 let polynomial:=fp32_choice_fma choices 21 q1 reduced 1065353216 in
 let core:=fp32_exp_approx_scale polynomial shifter in
 if 2139095040 <? raw mod 2147483648 then 2143289344 else
 if 3266183168 <? raw then 0 else
 if (1118925336 <=? raw) && (raw <? 2147483648) then 2139095040 else core.
Definition fp32_exp_approx raw : option Z :=
 if floating_raw_validb Binary32 raw then Some (fp32_exp_approx_graph fp32_reference_choices raw) else None.

(** Graph of [fp32-div-approx/v1]: an integer reciprocal seed, one quadratic and
    one cubic FMA Newton step, explicit reciprocal classes for zero/subnormal
    and large or infinite divisors, one strict product, and a canonical NaN for
    NaN divisors. *)
Definition fp32_div_approx_reciprocal_class divisor refined :=
 let magnitude:=divisor mod 2147483648 in
 let sign:=divisor-magnitude in
 if magnitude <? 8388608 then sign+2139095040 else
 if 2113929216 <=? magnitude then sign else refined.
Definition fp32_div_approx_refined (choices:fp32_arithmetic_choices) divisor : Z :=
 let seed:=fp32_word_wrap (2129859011-divisor) in
 let negated:=fp32_choice_binary choices 8 ComputeMultiply divisor 3212836864 in
 let e0:=fp32_choice_fma choices 10 negated seed 1065353216 in
 let r1:=fp32_choice_fma choices 11 seed e0 seed in
 let e1:=fp32_choice_fma choices 12 negated r1 1065353216 in
 let t1:=fp32_choice_fma choices 13 e1 e1 e1 in
 fp32_choice_fma choices 14 r1 t1 r1.
Definition fp32_div_approx_graph (choices:fp32_arithmetic_choices) numerator divisor : Z :=
 let reciprocal:=fp32_div_approx_reciprocal_class divisor (fp32_div_approx_refined choices divisor) in
 let quotient:=fp32_choice_binary choices 29 ComputeMultiply numerator reciprocal in
 if 2139095040 <? divisor mod 2147483648 then 2143289344 else quotient.
Definition fp32_div_approx numerator divisor : option Z :=
 if floating_raw_validb Binary32 numerator && floating_raw_validb Binary32 divisor
 then Some (fp32_div_approx_graph fp32_reference_choices numerator divisor) else None.

Lemma fp32_word_wrap_valid : forall value,floating_raw_valid Binary32 (fp32_word_wrap value).
Proof.
 intros value;unfold fp32_word_wrap,floating_raw_valid.
 change (floating_capacity Binary32) with 4294967296;apply Z.mod_pos_bound;lia.
Qed.
Lemma fp32_constant_valid : forall raw,(0<=raw<4294967296) -> floating_raw_valid Binary32 raw.
Proof. intros;exact H. Qed.
Theorem fp32_exp_approx_graph_valid : forall choices raw,
 floating_raw_valid Binary32 (fp32_exp_approx_graph choices raw).
Proof.
 intros choices raw;unfold fp32_exp_approx_graph,fp32_exp_approx_scale.
 repeat match goal with |- context[if ?test then _ else _]=>destruct test end;
  try apply fp32_word_wrap_valid;apply fp32_constant_valid;lia.
Qed.
Lemma fp32_div_approx_class_valid : forall divisor refined,
 floating_raw_valid Binary32 divisor -> floating_raw_valid Binary32 refined ->
 floating_raw_valid Binary32 (fp32_div_approx_reciprocal_class divisor refined).
Proof.
 intros divisor refined Divisor Refined;unfold fp32_div_approx_reciprocal_class,floating_raw_valid in *.
 change (floating_capacity Binary32) with 4294967296 in *.
 pose proof (Z.mod_pos_bound divisor 2147483648 ltac:(lia)) as Magnitude.
 assert (Sign:divisor-divisor mod 2147483648=0 \/ divisor-divisor mod 2147483648=2147483648).
 { pose proof (Z.div_mod divisor 2147483648 ltac:(lia)) as Decomposition.
   assert (Quotient:0<=divisor/2147483648<2) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
   assert (divisor/2147483648=0 \/ divisor/2147483648=1) as [Q|Q] by lia;rewrite Q in Decomposition;lia. }
 repeat match goal with |- context[if ?test then _ else _]=>destruct test end;lia.
Qed.
Theorem fp32_div_approx_refined_valid : forall choices divisor,
 floating_raw_valid Binary32 divisor -> floating_raw_valid Binary32 (fp32_div_approx_refined choices divisor).
Proof.
 intros choices divisor Divisor;unfold fp32_div_approx_refined.
 assert (MinusOne:floating_raw_valid Binary32 3212836864) by (apply fp32_constant_valid;lia).
 assert (One:floating_raw_valid Binary32 1065353216) by (apply fp32_constant_valid;lia).
 pose proof (fp32_word_wrap_valid (2129859011-divisor)) as Seed.
 set (seed:=fp32_word_wrap (2129859011-divisor)) in *.
 pose proof (fp32_choice_binary_valid choices 8 ComputeMultiply divisor 3212836864 Divisor MinusOne) as Negated.
 set (negated:=fp32_choice_binary choices 8 ComputeMultiply divisor 3212836864) in *.
 pose proof (fp32_choice_fma_valid choices 10 negated seed 1065353216 Negated Seed One) as E0.
 set (e0:=fp32_choice_fma choices 10 negated seed 1065353216) in *.
 pose proof (fp32_choice_fma_valid choices 11 seed e0 seed Seed E0 Seed) as R1.
 set (r1:=fp32_choice_fma choices 11 seed e0 seed) in *.
 pose proof (fp32_choice_fma_valid choices 12 negated r1 1065353216 Negated R1 One) as E1.
 set (e1:=fp32_choice_fma choices 12 negated r1 1065353216) in *.
 pose proof (fp32_choice_fma_valid choices 13 e1 e1 e1 E1 E1 E1) as T1.
 apply fp32_choice_fma_valid;assumption.
Qed.
Theorem fp32_div_approx_graph_valid : forall choices numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 floating_raw_valid Binary32 (fp32_div_approx_graph choices numerator divisor).
Proof.
 intros choices numerator divisor Numerator Divisor;unfold fp32_div_approx_graph.
 pose proof (fp32_div_approx_class_valid divisor _ Divisor (fp32_div_approx_refined_valid choices divisor Divisor))
  as Reciprocal.
 destruct (2139095040 <? divisor mod 2147483648);[apply fp32_constant_valid;lia|].
 apply fp32_choice_binary_valid;assumption.
Qed.

Theorem fp32_exp_approx_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_exp_approx raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;unfold fp32_exp_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
 eexists;split;[reflexivity|apply fp32_exp_approx_graph_valid].
Qed.
Theorem fp32_exp_approx_valid : forall raw result,
 fp32_exp_approx raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed;unfold fp32_exp_approx in Computed.
 destruct (floating_raw_validb Binary32 raw);[|discriminate].
 injection Computed as <-;apply fp32_exp_approx_graph_valid.
Qed.
Theorem fp32_exp_approx_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_exp_approx raw=None.
Proof.
 intros raw Invalid;unfold fp32_exp_approx.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid;[apply floating_raw_validb_spec in Valid;contradiction|reflexivity].
Qed.
Lemma fp32_nan_guard_magnitude : forall raw,
 floating_raw_valid Binary32 raw -> floating_nanb Binary32 raw=(2139095040 <? raw mod 2147483648).
Proof. intros;apply fp32_exp_unsigned_nan_guard;assumption. Qed.
Theorem fp32_exp_approx_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_exp_approx raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;pose proof Valid as ValidB;apply floating_raw_validb_spec in ValidB.
 apply floating_nanb_spec in NaN;rewrite fp32_nan_guard_magnitude in NaN by assumption.
 unfold fp32_exp_approx,fp32_exp_approx_graph;rewrite ValidB,NaN;reflexivity.
Qed.
Theorem fp32_exp_approx_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_exp_approx first=fp32_exp_approx second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 rewrite fp32_exp_approx_nan,fp32_exp_approx_nan by assumption;reflexivity.
Qed.

Theorem fp32_div_approx_defined : forall numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 exists result,fp32_div_approx numerator divisor=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros numerator divisor Numerator Divisor;unfold fp32_div_approx.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor).
 eexists;split;[reflexivity|apply fp32_div_approx_graph_valid;assumption].
Qed.
Theorem fp32_div_approx_valid : forall numerator divisor result,
 fp32_div_approx numerator divisor=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros numerator divisor result Computed;unfold fp32_div_approx in Computed.
 destruct (floating_raw_validb Binary32 numerator) eqn:Numerator;[|discriminate].
 destruct (floating_raw_validb Binary32 divisor) eqn:Divisor;[|discriminate].
 apply floating_raw_validb_spec in Numerator,Divisor.
 injection Computed as <-;apply fp32_div_approx_graph_valid;assumption.
Qed.
Theorem fp32_div_approx_invalid : forall numerator divisor,
 ~(floating_raw_valid Binary32 numerator /\ floating_raw_valid Binary32 divisor) ->
 fp32_div_approx numerator divisor=None.
Proof.
 intros numerator divisor Invalid;unfold fp32_div_approx.
 destruct (floating_raw_validb Binary32 numerator) eqn:Numerator;[|reflexivity].
 destruct (floating_raw_validb Binary32 divisor) eqn:Divisor;[|reflexivity].
 apply floating_raw_validb_spec in Numerator,Divisor;tauto.
Qed.
Theorem fp32_div_approx_nan_divisor : forall numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor -> floating_is_nan Binary32 divisor ->
 fp32_div_approx numerator divisor=Some (floating_compute_nan Binary32).
Proof.
 intros numerator divisor Numerator Divisor NaN.
 apply floating_nanb_spec in NaN;rewrite fp32_nan_guard_magnitude in NaN by assumption.
 unfold fp32_div_approx,fp32_div_approx_graph.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor),NaN.
 reflexivity.
Qed.
Lemma fp32_reference_binary_congruent : forall site operation first second first' second',
 floating_result_equiv Binary32 first first' -> floating_result_equiv Binary32 second second' ->
 fp32_reference_binary site operation first second=fp32_reference_binary site operation first' second'.
Proof.
 intros site operation first second first' second' First Second;unfold fp32_reference_binary.
 rewrite (floating_compute_binary_congruent Binary32 NearestEven operation first first' second second' First Second).
 reflexivity.
Qed.
Theorem fp32_div_approx_congruent : forall numerator numerator' divisor divisor',
 floating_result_equiv Binary32 numerator numerator' -> floating_result_equiv Binary32 divisor divisor' ->
 fp32_div_approx numerator divisor=fp32_div_approx numerator' divisor'.
Proof.
 intros numerator numerator' divisor divisor' Numerator Divisor.
 pose proof Numerator as [NValid [NValid' _]];pose proof Divisor as [DValid [DValid' DRelation]].
 destruct DRelation as [Equal|[NaN NaN']].
 - subst divisor';unfold fp32_div_approx.
   rewrite (proj2 (floating_raw_validb_spec _ _) NValid),(proj2 (floating_raw_validb_spec _ _) NValid'),
    (proj2 (floating_raw_validb_spec _ _) DValid);cbn [andb];f_equal.
   unfold fp32_div_approx_graph;destruct (2139095040 <? divisor mod 2147483648);[reflexivity|].
   apply fp32_reference_binary_congruent;[assumption|].
   apply floating_result_equiv_refl;apply fp32_div_approx_class_valid;[assumption|].
   apply fp32_div_approx_refined_valid;assumption.
 - rewrite fp32_div_approx_nan_divisor,fp32_div_approx_nan_divisor by assumption;reflexivity.
Qed.

(** Exact special values and clipping classes of the approximate exponential. *)
Theorem fp32_exp_approx_positive_infinity : fp32_exp_approx 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_exp_approx_negative_infinity : fp32_exp_approx 4286578688=Some 0.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_exp_approx_signed_zero : forall (negative:bool),
 fp32_exp_approx (if negative then 2147483648 else 0)=Some 1065353216.
Proof. intros [];vm_compute;reflexivity. Qed.
Theorem fp32_exp_approx_underflow : forall raw,
 floating_raw_valid Binary32 raw -> raw mod 2147483648<=2139095040 -> 3266183168<raw ->
 fp32_exp_approx raw=Some 0.
Proof.
 intros raw Valid NotNaN Under;unfold fp32_exp_approx,fp32_exp_approx_graph.
 rewrite (proj2 (floating_raw_validb_spec _ _) Valid);cbv zeta.
 rewrite (proj2 (Z.ltb_ge 2139095040 (raw mod 2147483648)) NotNaN),(proj2 (Z.ltb_lt _ _) Under);reflexivity.
Qed.
Theorem fp32_exp_approx_overflow : forall raw,1118925336<=raw<=2139095040 ->
 fp32_exp_approx raw=Some 2139095040.
Proof.
 intros raw Range;unfold fp32_exp_approx,fp32_exp_approx_graph.
 rewrite (proj2 (floating_raw_validb_spec Binary32 raw) ltac:(unfold floating_raw_valid;cbn;lia));cbv zeta.
 rewrite Z.mod_small by lia.
 rewrite (proj2 (Z.ltb_ge 2139095040 raw) ltac:(lia)),(proj2 (Z.ltb_ge 3266183168 raw) ltac:(lia)).
 rewrite (proj2 (Z.leb_le 1118925336 raw) ltac:(lia)),(proj2 (Z.ltb_lt raw 2147483648) ltac:(lia));reflexivity.
Qed.

(** In-range divisors: every numerator class (zero, subnormal, infinity, NaN)
    follows the strict product with the refined reciprocal. *)
Theorem fp32_div_approx_normal_divisor : forall numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 8388608<=divisor mod 2147483648<2113929216 ->
 fp32_div_approx numerator divisor=floating_compute_binary Binary32 NearestEven ComputeMultiply numerator
  (fp32_div_approx_refined fp32_reference_choices divisor).
Proof.
 intros numerator divisor Numerator Divisor Range;unfold fp32_div_approx.
 rewrite (proj2 (floating_raw_validb_spec _ _) Numerator),(proj2 (floating_raw_validb_spec _ _) Divisor);cbn [andb].
 unfold fp32_div_approx_graph;cbv zeta.
 rewrite (proj2 (Z.ltb_ge 2139095040 (divisor mod 2147483648)) ltac:(lia)).
 unfold fp32_div_approx_reciprocal_class;cbv zeta.
 rewrite (proj2 (Z.ltb_ge (divisor mod 2147483648) 8388608) ltac:(lia)),
  (proj2 (Z.leb_gt 2113929216 (divisor mod 2147483648)) ltac:(lia)).
 pose proof (fp32_div_approx_refined_valid fp32_reference_choices divisor Divisor) as Valid.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply numerator _ Numerator Valid) as [q Q].
 rewrite Q;cbn [fp32_choice_binary fp32_reference_choices];unfold fp32_reference_binary;rewrite Q;reflexivity.
Qed.
