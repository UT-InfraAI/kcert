(** * Explicit version-two small-argument guard for the candidate exponential.
    The v1 engine and its recorded source traces are retained unchanged.
    Public math.exp admission still requires the complete numerical coupling. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingExpSoftware FloatingCompute FloatingResult.
Open Scope Z_scope.
Definition fp32_exp_guarded_version := 2%nat.
Definition fp32_exp_tiny_cutoff:Z := 897581056.
Definition fp32_exp_guarded raw : option Z :=
 if floating_raw_validb Binary32 raw then
   if floating_nanb Binary32 raw then Some (floating_compute_nan Binary32) else
   if Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff then Some 1065353216
   else fp32_exp_software raw
 else None.
Theorem fp32_exp_guarded_defined : forall raw,floating_raw_valid Binary32 raw ->
 exists result,fp32_exp_guarded raw=Some result /\ floating_raw_valid Binary32 result.
Proof.
 intros raw Valid;pose proof Valid as ValidProp;apply floating_raw_validb_spec in Valid.
 unfold fp32_exp_guarded;rewrite Valid.
 destruct (floating_nanb Binary32 raw);[eexists;split;[reflexivity|vm_compute;intuition discriminate]|].
 destruct (Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff);
 [eexists;split;[reflexivity|vm_compute;intuition discriminate]|apply fp32_exp_software_defined;assumption].
Qed.
Theorem fp32_exp_guarded_invalid : forall raw,~floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=None.
Proof.
 intros raw Invalid;unfold fp32_exp_guarded;destruct (floating_raw_validb Binary32 raw) eqn:Valid;[|reflexivity].
 apply floating_raw_validb_spec in Valid;contradiction.
Qed.
Theorem fp32_exp_guarded_valid : forall raw result,
 fp32_exp_guarded raw=Some result -> floating_raw_valid Binary32 result.
Proof.
 intros raw result Computed;destruct (floating_raw_validb Binary32 raw) eqn:Valid.
 - apply floating_raw_validb_spec in Valid.
   destruct (fp32_exp_guarded_defined _ Valid) as [reference [Reference RValid]].
   rewrite Computed in Reference;inversion Reference;subst;assumption.
 - unfold fp32_exp_guarded in Computed;rewrite Valid in Computed;discriminate.
Qed.
Theorem fp32_exp_guarded_congruent : forall first second,
 floating_result_equiv Binary32 first second -> fp32_exp_guarded first=fp32_exp_guarded second.
Proof.
 intros first second [First [Second [Equal|[FirstNaN SecondNaN]]]];[subst;reflexivity|].
 apply floating_raw_validb_spec in First;apply floating_raw_validb_spec in Second.
 apply floating_nanb_spec in FirstNaN;apply floating_nanb_spec in SecondNaN.
 unfold fp32_exp_guarded;rewrite First,Second,FirstNaN,SecondNaN;reflexivity.
Qed.
Theorem fp32_exp_guarded_core : forall raw,
 floating_raw_valid Binary32 raw -> floating_nanb Binary32 raw=false ->
 fp32_exp_tiny_cutoff<fp32_exp_magnitude raw -> fp32_exp_guarded raw=fp32_exp_software raw.
Proof.
 intros raw Valid NaN Large;apply floating_raw_validb_spec in Valid;unfold fp32_exp_guarded;rewrite Valid,NaN.
 assert (Small:Z.leb (fp32_exp_magnitude raw) fp32_exp_tiny_cutoff=false) by (apply Z.leb_gt;assumption).
 rewrite Small;reflexivity.
Qed.
Theorem fp32_exp_guarded_nan : forall raw,
 floating_raw_valid Binary32 raw -> floating_is_nan Binary32 raw ->
 fp32_exp_guarded raw=Some (floating_compute_nan Binary32).
Proof.
 intros raw Valid NaN;apply floating_raw_validb_spec in Valid;apply floating_nanb_spec in NaN.
 unfold fp32_exp_guarded;rewrite Valid,NaN;reflexivity.
Qed.
Theorem fp32_exp_guarded_positive_infinity : fp32_exp_guarded 2139095040=Some 2139095040.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_exp_guarded_negative_infinity : fp32_exp_guarded 4286578688=Some 0.
Proof. vm_compute;reflexivity. Qed.
Theorem fp32_exp_guarded_signed_zero : forall (negative:bool),
 fp32_exp_guarded (if negative then 2147483648 else 0)=Some 1065353216.
Proof. destruct negative;vm_compute;reflexivity. Qed.
