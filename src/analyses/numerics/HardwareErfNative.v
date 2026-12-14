(** Word trace of the middle branch. The strict instruction sites use the
    same per-site nearest-even choices as the declared software expansions.
    Only the multiply by log2(e) feeds a device instruction. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingResult FloatingCompute
 FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware FloatingErfSoftware FloatingErfHardware FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome.
From Kcert.Analyses.numerics Require Import SoftwareUnaryNative SoftwareErfNativeCoupling.
From Kcert.Analyses.software Require Import FP32ErfExpansion.
Import ListNotations.
Local Open Scope Z_scope.

Definition erh_native_argument ch x :=
 let v:=fp32_choice_binary ch 12 ComputeAdd (erh_magnitude x) 3212836864 in
 let q:=fp32_choice_fma ch 15 1004111798 v 3173142397 in
 let q:=fp32_choice_fma ch 17 q v 3210210301 in
 let q:=fp32_choice_fma ch 19 q v 3223905467 in
 fp32_choice_fma ch 21 q v 0.

Definition erh_native_middle (ex2:Z->Z->Prop) x y :=
 exists ch e, ex2 (fp32_choice_binary ch 23 ComputeMultiply (erh_native_argument ch x) fp32_hw_log2e) e /\
   y=fp32_word_wrap (fp32_choice_fma ch 27 3189838603 e 1065353216 + (x-erh_magnitude x)).

Local Lemma erh_binary_equiv : forall op ch site a a' b b',
 floating_result_equiv Binary32 a a' -> floating_result_equiv Binary32 b b' ->
 floating_result_equiv Binary32 (fp32_reference_binary 0 op a b) (fp32_choice_binary ch site op a' b').
Proof.
 intros op ch site a a' b b' A B. unfold fp32_reference_binary.
 rewrite (floating_compute_binary_congruent _ _ _ _ _ _ _ A B).
 destruct (floating_compute_binary_total Binary32 NearestEven op a' b' (proj1 (proj2 A)) (proj1 (proj2 B))) as [y E].
 rewrite E. apply fp32_choice_binary_coupled;[exact (proj1 (proj2 A))|exact (proj1 (proj2 B))|exact E].
Qed.

Local Lemma erh_fma_equiv : forall ch site a a' b b' c c',
 floating_result_equiv Binary32 a a' -> floating_result_equiv Binary32 b b' -> floating_result_equiv Binary32 c c' ->
 floating_result_equiv Binary32 (fp32_reference_fma 0 a b c) (fp32_choice_fma ch site a' b' c').
Proof.
 intros ch site a a' b b' c c' A B C. unfold fp32_reference_fma.
 rewrite (floating_compute_fma_congruent _ _ _ _ _ _ _ _ A B C).
 destruct (floating_compute_fma_total Binary32 NearestEven a' b' c'
   (proj1 (proj2 A)) (proj1 (proj2 B)) (proj1 (proj2 C))) as [y E].
 rewrite E. apply fp32_choice_fma_coupled;try exact E;first [exact (proj1 (proj2 A))|exact (proj1 (proj2 B))|exact (proj1 (proj2 C))].
Qed.

Local Ltac same_word := apply floating_result_equiv_refl;first [apply fp32_erf_magnitude_valid|apply fp32_constant_valid;lia].
Local Lemma erh_argument_equiv : forall ch x,
 floating_result_equiv Binary32 (erh_argument x) (erh_native_argument ch x).
Proof.
 intros. unfold erh_argument,erh_shift,erh_native_argument.
 repeat first [apply erh_fma_equiv|apply erh_binary_equiv|same_word].
Qed.

(** Adding the sign bit modulo 2^32 preserves a NaN payload's class. *)
Local Lemma erh_sign_equiv : forall x a b, floating_raw_valid Binary32 x ->
 floating_result_equiv Binary32 a b ->
 floating_result_equiv Binary32 (fp32_word_wrap (a+(x-erh_magnitude x))) (fp32_word_wrap (b+(x-erh_magnitude x))).
Proof.
 intros x a b X [A [B [<-|[AN BN]]]];[apply floating_result_equiv_refl,fp32_word_wrap_valid|].
 assert (Sign:forall w, floating_raw_valid Binary32 w -> floating_is_nan Binary32 w ->
                        floating_is_nan Binary32 (fp32_word_wrap (w+(x-erh_magnitude x)))).
 { intros w W N. apply floating_nanb_spec in N. apply floating_nanb_spec.
   rewrite fp32_nan_guard_magnitude in N by exact W. rewrite fp32_nan_guard_magnitude by apply fp32_word_wrap_valid.
   unfold fp32_word_wrap,erh_magnitude. rewrite Z.mod_mod_divide by (exists 2;lia).
   replace (x-x mod 2147483648) with ((x/2147483648)*2147483648) by
     (pose proof (Z.div_mod x 2147483648 ltac:(lia));lia).
   rewrite Z.mod_add by lia. exact N. }
 split;[apply fp32_word_wrap_valid|split;[apply fp32_word_wrap_valid|right;split;apply Sign;assumption]].
Qed.

Theorem erh_native_middle_refines : forall hw ex2 rcp lg2,
 fp32_approx_instructions_conformance hw ex2 rcp lg2 -> forall x y,
 floating_raw_valid Binary32 x -> erh_middle x=true -> erh_native_middle ex2 x y ->
 exists model, fp32_erf_hw_compute hw x=Some model /\ floating_result_equiv Binary32 model y.
Proof.
 intros hw ex2 rcp lg2 [Doc Dev] x y X Middle [ch [e [Ex ->]]].
 pose proof (erh_binary_equiv ComputeMultiply ch 23 _ _ _ _ (erh_argument_equiv ch x)
   (floating_result_equiv_refl _ _ fp32_hw_log2e_valid)) as Eq.
 unfold fp32_reference_binary in Eq.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply (erh_argument x) fp32_hw_log2e
   (erh_argument_valid x) fp32_hw_log2e_valid) as [t Product]. rewrite Product in Eq.
 pose proof (device_ex2_is_hw_ex2 _ _ _ _ Dev _ e (proj1 (proj2 Eq)) Ex) as E.
 pose proof (floating_result_equiv_trans _ _ _ _ (hardware_ex2_congruent hw Doc _ _ Eq) E) as Exp.
 unfold fp32_erf_hw_compute,fp32_erf_hw_compute_with. rewrite Middle,(proj2 (floating_raw_validb_spec _ _) X).
 unfold fp32_exp_hw_compute. rewrite Product,(hardware_ex2_register hw Doc t (proj1 Eq)).
 eexists;split;[reflexivity|]. unfold erh_signed,erh_unsigned.
 apply erh_sign_equiv;[exact X|apply erh_fma_equiv;[same_word|exact Exp|same_word]].
Qed.

(** The unmodified fallback uses its existing renamed instruction traces.
    Capture the actual per-site choices before comparing FP32 results. *)
Local Lemma erh_capture_fallback : forall iw args actual,
 software_erfa_macro_execution iw args actual ->
 exists x ch, args=[FloatingBinding (FloatBits Binary32 x)] /\
 actual=FloatingBinding (FloatBits Binary32 (fp32_erf_approx_graph ch x)).
Proof.
 intros iw args actual Trace;destruct Trace as
  [x rename renamed env final actual Injective Rename Valid Input Fresh Permitted Flag Output|
   x rename renamed env final actual Injective Rename Valid Input Fresh Permitted Flag Output].
 - destruct (software_erfa_small_every_renamed_trace iw rename renamed x env final
     Injective Rename Valid Input Fresh Permitted) as [ch Both].
   cbn [lookup_bindings] in Both,Flag,Output.
   destruct (final (rename 21%nat));[|discriminate].
   destruct (final (rename 6%nat));[|discriminate].
   cbn [bind_execution] in Both,Flag,Output.
   injection Both as First Second;injection Flag as FlagEq;injection Output as OutputEq.
   rewrite Second in FlagEq;injection FlagEq as FlagValue.
   exists x,ch;split;[reflexivity|]. unfold fp32_erf_approx_graph,software_erfa_flag in *.
   destruct (x mod 2147483648 <? 1065353216);[|discriminate].
   rewrite <-OutputEq,First;reflexivity.
 - destruct (software_erfa_large_every_renamed_trace iw rename renamed x env final
     Injective Rename Valid Input Fresh Permitted) as [ch Both].
   cbn [lookup_bindings] in Both,Flag,Output.
   destruct (final (rename 67%nat));[|discriminate].
   destruct (final (rename 6%nat));[|discriminate].
   cbn [bind_execution] in Both,Flag,Output.
   injection Both as First Second;injection Flag as FlagEq;injection Output as OutputEq.
   rewrite Second in FlagEq;injection FlagEq as FlagValue.
   exists x,ch;split;[reflexivity|]. unfold fp32_erf_approx_graph,software_erfa_flag in *.
   destruct (x mod 2147483648 <? 1065353216);[discriminate|].
   rewrite <-OutputEq,First;reflexivity.
Qed.

Theorem erh_native_fallback_refines : forall iw x actual model,
 floating_raw_valid Binary32 x -> erh_middle x=false -> fp32_erf_approx x=Some model ->
 software_erfa_macro_execution iw [FloatingBinding (FloatBits Binary32 x)] actual ->
 exists y,actual=FloatingBinding (FloatBits Binary32 y) /\ floating_result_equiv Binary32 model y.
Proof.
 intros iw x actual model X Middle Model Native.
 destruct (erh_capture_fallback _ _ _ Native) as [raw [ch [Args ->]]].
 injection Args as <-. eexists;split;[reflexivity|].
 unfold fp32_erf_approx in Model;rewrite (proj2 (floating_raw_validb_spec _ _) X) in Model.
 injection Model as <-. unfold fp32_erf_approx_graph.
 destruct (x mod 2147483648 <? 1065353216) eqn:S.
 - unfold fp32_erf_small_graph,fp32_erf_small_poly.
   repeat first [apply erh_fma_equiv|apply erh_binary_equiv|apply floating_result_equiv_refl;exact X|same_word].
 - unfold erh_middle,erh_magnitude in Middle.
   assert (1065353216 <=? x mod 2147483648 = true) as L by (apply Z.leb_le;apply Z.ltb_ge;exact S).
   rewrite L in Middle;cbn in Middle. apply Z.ltb_ge in Middle.
   assert (1082130431 <? x mod 2147483648 = true) as Sat by (apply Z.ltb_lt;lia).
   unfold fp32_erf_large_graph;rewrite Sat. destruct (2139095040 <? x mod 2147483648);
     apply floating_result_equiv_refl;first [apply fp32_word_wrap_valid|apply fp32_constant_valid;lia].
Qed.
