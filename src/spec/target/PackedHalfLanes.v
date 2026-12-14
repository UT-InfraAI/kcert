(** Two-lane binary16 packets: lane extraction, packing, and the lane-wise
    reference relation for packed arithmetic results. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute FloatingConversions FloatingResult.
Open Scope Z_scope.

Definition half2_pack low high := low + 65536 * high.
Definition half2_low packet := packet mod 65536.
Definition half2_high packet := packet / 65536.
Definition half2_valid packet := 0 <= packet < 4294967296.

Theorem half2_pack_valid : forall low high,
 floating_raw_valid Binary16 low -> floating_raw_valid Binary16 high ->
 half2_valid (half2_pack low high).
Proof.
 intros low high Low High;change (0 <= low < 65536) in Low;change (0 <= high < 65536) in High.
 unfold half2_valid,half2_pack;lia.
Qed.
Theorem half2_unpack_pack : forall low high,
 floating_raw_valid Binary16 low ->
 half2_low (half2_pack low high)=low /\ half2_high (half2_pack low high)=high.
Proof.
 intros low high Low;change (0 <= low < 65536) in Low.
 unfold half2_low,half2_high,half2_pack;replace (low + 65536 * high) with (low + high * 65536) by ring.
 rewrite Z.mod_add,Z.div_add by lia;rewrite Z.mod_small,Z.div_small by lia;split;[reflexivity|ring].
Qed.

Definition half2_binary rounding operation first second :=
 match floating_compute_binary Binary16 rounding operation (half2_low first) (half2_low second),
       floating_compute_binary Binary16 rounding operation (half2_high first) (half2_high second) with
 | Some low,Some high=>Some (half2_pack low high)
 | _,_=>None end.

Definition half2_result_equiv reference actual :=
 floating_result_equiv Binary16 (half2_low reference) (half2_low actual) /\
 floating_result_equiv Binary16 (half2_high reference) (half2_high actual).
Definition half2_binary_outcome rounding operation first second actual :=
 exists reference,half2_binary rounding operation first second=Some reference /\ half2_result_equiv reference actual.

Theorem half2_binary_lane_results : forall rounding operation first second low high,
 floating_compute_binary Binary16 rounding operation (half2_low first) (half2_low second)=Some low ->
 floating_compute_binary Binary16 rounding operation (half2_high first) (half2_high second)=Some high ->
 half2_binary rounding operation first second=Some (half2_pack low high) /\
 half2_low (half2_pack low high)=low /\ half2_high (half2_pack low high)=high /\
 half2_valid (half2_pack low high).
Proof.
 intros rounding operation first second low high Low High.
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ Low) as LowValid.
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ High) as HighValid.
 split;[unfold half2_binary;rewrite Low,High;reflexivity|].
 destruct (half2_unpack_pack low high LowValid);split;[assumption|];split;[assumption|].
 apply half2_pack_valid;assumption.
Qed.

Theorem half2_binary_outcome_lanes : forall rounding operation first second reference_low reference_high actual,
 floating_compute_binary Binary16 rounding operation (half2_low first) (half2_low second)=Some reference_low ->
 floating_compute_binary Binary16 rounding operation (half2_high first) (half2_high second)=Some reference_high ->
 half2_binary_outcome rounding operation first second actual <->
 floating_result_equiv Binary16 reference_low (half2_low actual) /\
 floating_result_equiv Binary16 reference_high (half2_high actual).
Proof.
 intros rounding operation first second reference_low reference_high actual Low High.
 destruct (half2_binary_lane_results _ _ _ _ _ _ Low High) as [Run [LowBits [HighBits Valid]]].
 unfold half2_binary_outcome,half2_result_equiv;split.
 - intros [reference [Execute [First Second]]];rewrite Run in Execute;injection Execute as <-.
   rewrite LowBits in First;rewrite HighBits in Second;auto.
 - intros [First Second];exists (half2_pack reference_low reference_high);split;[exact Run|].
   rewrite LowBits,HighBits;auto.
Qed.
