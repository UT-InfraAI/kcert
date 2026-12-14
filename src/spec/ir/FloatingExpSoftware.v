(** * Integer-only candidate software exponential.
    This is a defined strict-arithmetic algorithm, not yet a public math.exp
    primitive. Its real-exp error policy and source binding remain separate. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
From Kcert.Spec.ir Require Import FloatingCompute FloatingResult.
Import ListNotations.
Open Scope Z_scope.

(** Candidate FP32 coefficients for 1/k!, k=0,...,10, in increasing degree order.
    Their quantitative error instantiation is a separate numerical obligation. *)
Definition fp32_exp_coefficients : list Z :=
 [1065353216;1065353216;1056964608;1042983595;1026206379;1007192201;
  985008993;961547521;936381697;909700893;882111102].
Fixpoint fp32_exp_horner argument coefficients : option Z := match coefficients with
 | []=>Some 0 | [coefficient]=>Some coefficient
 | coefficient::tail=>match fp32_exp_horner argument tail with
   | Some value=>floating_compute_fma Binary32 NearestEven argument value coefficient
   | None=>None end end.
Fixpoint fp32_exp_squares count value : option Z := match count with
 | O=>Some value | S count=>match fp32_exp_squares count value with
   | Some previous=>floating_compute_binary Binary32 NearestEven ComputeMultiply previous previous
   | None=>None end end.
Definition fp32_exp_core (negative:bool) magnitude : option Z :=
 match floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960 with
 | None=>None | Some reduced=>match fp32_exp_horner reduced fp32_exp_coefficients with
 | None=>None | Some polynomial=>match fp32_exp_squares 6 polynomial with
 | None=>None | Some half_power=>
   match (if negative then floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 half_power
          else Some half_power) with
   | None=>None | Some final_base=>floating_compute_binary Binary32 NearestEven ComputeMultiply final_base final_base
   end end end end.
Definition fp32_exp_magnitude raw := raw mod floating_sign_place Binary32.
Definition fp32_exp_software raw : option Z :=
 if floating_raw_validb Binary32 raw then
   if floating_nanb Binary32 raw then Some (floating_compute_nan Binary32) else
   let magnitude:=fp32_exp_magnitude raw in
   if Z.eqb magnitude 0 then Some 1065353216 else
   if Z.leb (floating_sign_place Binary32) raw then
     if Z.leb 1120927744 magnitude then Some 0 else fp32_exp_core true magnitude
   else if Z.leb 1118961664 magnitude then Some 2139095040 else fp32_exp_core false magnitude
 else None.

Lemma fp32_exp_coefficients_valid : Forall (floating_raw_valid Binary32) fp32_exp_coefficients.
Proof.
 apply Forall_forall;intros value Member;unfold fp32_exp_coefficients in Member;cbn in Member.
 repeat destruct Member as [<-|Member];try contradiction;vm_compute;intuition discriminate.
Qed.
Lemma fp32_exp_horner_defined : forall argument coefficients,
 floating_raw_valid Binary32 argument -> Forall (floating_raw_valid Binary32) coefficients ->
 exists result,fp32_exp_horner argument coefficients=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros argument coefficients Argument Coefficients;induction Coefficients as [|coefficient tail Coefficient Tail IH].
 - exists 0;split;[reflexivity|vm_compute;intuition discriminate].
 - destruct tail as [|next rest].
   + exists coefficient;split;[reflexivity|assumption].
   + destruct IH as [value [Value Valid]].
     destruct (floating_compute_fma_total Binary32 NearestEven argument value coefficient Argument Valid Coefficient)
       as [result Result].
     exists result;split.
     * change ((match fp32_exp_horner argument (next::rest) with Some value=>
         floating_compute_fma Binary32 NearestEven argument value coefficient | None=>None end)=Some result).
       rewrite Value;exact Result.
     *
     eapply floating_compute_fma_valid;eauto.
Qed.
Lemma fp32_exp_squares_defined : forall count value,
 floating_raw_valid Binary32 value ->
 exists result,fp32_exp_squares count value=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros count;induction count;intros value Valid.
 - exists value;split;[reflexivity|assumption].
 - destruct (IHcount _ Valid) as [previous [Previous PValid]].
   destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply previous previous PValid PValid)
    as [result Result].
   exists result;split;[cbn [fp32_exp_squares];rewrite Previous;exact Result|].
   eapply floating_compute_binary_valid;eauto.
Qed.
Lemma fp32_exp_core_defined : forall negative magnitude,
 floating_raw_valid Binary32 magnitude ->
 exists result,fp32_exp_core negative magnitude=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros negative magnitude Valid.
 assert (Scale:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 assert (One:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply magnitude 1006632960 Valid Scale)
  as [reduced Reduced].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Reduced) as RValid.
 destruct (fp32_exp_horner_defined _ _ RValid fp32_exp_coefficients_valid) as [polynomial [Polynomial PValid]].
 destruct (fp32_exp_squares_defined 6 _ PValid) as [power [Power PowerValid]].
 assert (Base:exists base,(if negative then floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power
   else Some power)=Some base /\ floating_raw_valid Binary32 base).
 { destruct negative.
   - destruct (floating_compute_binary_total Binary32 NearestEven ComputeDivide 1065353216 power One PowerValid)
       as [base Base];exists base;split;[assumption|eapply floating_compute_binary_valid;eauto].
   - exists power;split;[reflexivity|assumption]. }
 destruct Base as [base [Base BaseValid]].
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply base base BaseValid BaseValid)
  as [result Result].
 exists result;split.
 - unfold fp32_exp_core;rewrite Reduced,Polynomial,Power,Base;assumption.
 - eapply floating_compute_binary_valid;eauto.
Qed.
Lemma fp32_exp_magnitude_valid : forall raw,floating_raw_valid Binary32 (fp32_exp_magnitude raw).
Proof.
 intros raw;unfold fp32_exp_magnitude,floating_raw_valid.
 pose proof (Z.mod_pos_bound raw (floating_sign_place Binary32) ltac:(reflexivity)).
 change (0<=raw mod 2147483648<4294967296);change (0<=raw mod 2147483648<2147483648) in H;lia.
Qed.
Theorem fp32_exp_software_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_exp_software raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;apply floating_raw_validb_spec in Valid;unfold fp32_exp_software;rewrite Valid.
 destruct (floating_nanb Binary32 raw);[eexists;split;[reflexivity|vm_compute;intuition discriminate]|].
 destruct (Z.eqb (fp32_exp_magnitude raw) 0);[eexists;split;[reflexivity|vm_compute;intuition discriminate]|].
 destruct (Z.leb (floating_sign_place Binary32) raw).
 - destruct (Z.leb 1120927744 (fp32_exp_magnitude raw));[eexists;split;[reflexivity|vm_compute;intuition discriminate]|].
   apply fp32_exp_core_defined;apply fp32_exp_magnitude_valid.
 - destruct (Z.leb 1118961664 (fp32_exp_magnitude raw));[eexists;split;[reflexivity|vm_compute;intuition discriminate]|].
   apply fp32_exp_core_defined;apply fp32_exp_magnitude_valid.
Qed.
Theorem fp32_exp_software_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_exp_software raw=None.
Proof.
 intros raw Invalid;unfold fp32_exp_software;destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|reflexivity].
 apply floating_raw_validb_spec in Valid;contradiction.
Qed.
Theorem fp32_exp_software_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_exp_software first=fp32_exp_software second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 apply floating_raw_validb_spec in First;apply floating_raw_validb_spec in Second.
 apply floating_nanb_spec in FirstNaN;apply floating_nanb_spec in SecondNaN.
 unfold fp32_exp_software;rewrite First,Second,FirstNaN,SecondNaN;reflexivity.
Qed.
Theorem fp32_exp_software_valid : forall raw result,
 fp32_exp_software raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed.
 destruct (floating_raw_validb Binary32 raw) eqn:Valid.
 - apply floating_raw_validb_spec in Valid.
   destruct (fp32_exp_software_defined _ Valid) as [reference [Reference RValid]].
   rewrite Computed in Reference;inversion Reference;subst;assumption.
 - unfold fp32_exp_software in Computed;rewrite Valid in Computed;discriminate.
Qed.
Theorem fp32_exp_software_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_exp_software raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;apply floating_raw_validb_spec in Valid;apply floating_nanb_spec in NaN.
 unfold fp32_exp_software;rewrite Valid,NaN;reflexivity.
Qed.
Theorem fp32_exp_core_trace : forall (negative:bool) magnitude reduced polynomial power base result,
 floating_compute_binary Binary32 NearestEven ComputeMultiply magnitude 1006632960=Some reduced ->
 fp32_exp_horner reduced fp32_exp_coefficients=Some polynomial ->
 fp32_exp_squares 6 polynomial=Some power ->
 (if negative then floating_compute_binary Binary32 NearestEven ComputeDivide 1065353216 power
   else Some power)=Some base ->
 floating_compute_binary Binary32 NearestEven ComputeMultiply base base=Some result ->
 fp32_exp_core negative magnitude=Some result.
Proof. intros;unfold fp32_exp_core;rewrite H,H0,H1,H2;assumption. Qed.
