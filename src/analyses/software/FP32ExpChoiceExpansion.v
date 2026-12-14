(** * The actual decoded exp SSA graph under ordinary FP32 instruction outcomes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps
 FloatingScalarChoices FloatingExpChoices FloatingExpSoftware FloatingExpGuarded FloatingExpExpansionTrace
 RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps SoftwareChoiceExecution SoftwareChoiceRealization FP32ExpExpansion.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
Import ListNotations.
Open Scope nat_scope.
Theorem software_exp_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_exp_instructions [1]
 env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_choice_eager choices raw=Some result.
Proof.
 intros choices iw raw env Valid Input Fresh.
 set (magnitude:=(raw mod 2147483648)%Z).
 assert (MagnitudeValid:floating_raw_valid Binary32 magnitude) by (apply fp32_exp_magnitude_valid).
 assert (V3:floating_raw_valid Binary32 2147483647) by (vm_compute;intuition discriminate).
 assert (V6:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 set (v7:=fp32_choice_binary choices 7 ComputeMultiply magnitude 1006632960).
 assert (V7:floating_raw_valid Binary32 v7) by (apply fp32_choice_binary_valid;assumption).
 assert (V8:floating_raw_valid Binary32 882111102) by (vm_compute;intuition discriminate).
 assert (V9:floating_raw_valid Binary32 909700893) by (vm_compute;intuition discriminate).
 set (v10:=fp32_choice_fma choices 10 v7 882111102 909700893).
 assert (V10:floating_raw_valid Binary32 v10) by (apply fp32_choice_fma_valid;assumption).
 assert (V11:floating_raw_valid Binary32 936381697) by (vm_compute;intuition discriminate).
 set (v12:=fp32_choice_fma choices 12 v7 v10 936381697).
 assert (V12:floating_raw_valid Binary32 v12) by (apply fp32_choice_fma_valid;assumption).
 assert (V13:floating_raw_valid Binary32 961547521) by (vm_compute;intuition discriminate).
 set (v14:=fp32_choice_fma choices 14 v7 v12 961547521).
 assert (V14:floating_raw_valid Binary32 v14) by (apply fp32_choice_fma_valid;assumption).
 assert (V15:floating_raw_valid Binary32 985008993) by (vm_compute;intuition discriminate).
 set (v16:=fp32_choice_fma choices 16 v7 v14 985008993).
 assert (V16:floating_raw_valid Binary32 v16) by (apply fp32_choice_fma_valid;assumption).
 assert (V17:floating_raw_valid Binary32 1007192201) by (vm_compute;intuition discriminate).
 set (v18:=fp32_choice_fma choices 18 v7 v16 1007192201).
 assert (V18:floating_raw_valid Binary32 v18) by (apply fp32_choice_fma_valid;assumption).
 assert (V19:floating_raw_valid Binary32 1026206379) by (vm_compute;intuition discriminate).
 set (v20:=fp32_choice_fma choices 20 v7 v18 1026206379).
 assert (V20:floating_raw_valid Binary32 v20) by (apply fp32_choice_fma_valid;assumption).
 assert (V21:floating_raw_valid Binary32 1042983595) by (vm_compute;intuition discriminate).
 set (v22:=fp32_choice_fma choices 22 v7 v20 1042983595).
 assert (V22:floating_raw_valid Binary32 v22) by (apply fp32_choice_fma_valid;assumption).
 assert (V23:floating_raw_valid Binary32 1056964608) by (vm_compute;intuition discriminate).
 set (v24:=fp32_choice_fma choices 24 v7 v22 1056964608).
 assert (V24:floating_raw_valid Binary32 v24) by (apply fp32_choice_fma_valid;assumption).
 assert (V25:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 set (v26:=fp32_choice_fma choices 26 v7 v24 1065353216).
 assert (V26:floating_raw_valid Binary32 v26) by (apply fp32_choice_fma_valid;assumption).
 assert (V27:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 set (v28:=fp32_choice_fma choices 28 v7 v26 1065353216).
 assert (V28:floating_raw_valid Binary32 v28) by (apply fp32_choice_fma_valid;assumption).
 set (v29:=fp32_choice_binary choices 29 ComputeMultiply v28 v28).
 assert (V29:floating_raw_valid Binary32 v29) by (apply fp32_choice_binary_valid;assumption).
 set (v30:=fp32_choice_binary choices 30 ComputeMultiply v29 v29).
 assert (V30:floating_raw_valid Binary32 v30) by (apply fp32_choice_binary_valid;assumption).
 set (v31:=fp32_choice_binary choices 31 ComputeMultiply v30 v30).
 assert (V31:floating_raw_valid Binary32 v31) by (apply fp32_choice_binary_valid;assumption).
 set (v32:=fp32_choice_binary choices 32 ComputeMultiply v31 v31).
 assert (V32:floating_raw_valid Binary32 v32) by (apply fp32_choice_binary_valid;assumption).
 set (v33:=fp32_choice_binary choices 33 ComputeMultiply v32 v32).
 assert (V33:floating_raw_valid Binary32 v33) by (apply fp32_choice_binary_valid;assumption).
 set (v34:=fp32_choice_binary choices 34 ComputeMultiply v33 v33).
 assert (V34:floating_raw_valid Binary32 v34) by (apply fp32_choice_binary_valid;assumption).
 assert (V35:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 set (v36:=fp32_choice_binary choices 36 ComputeDivide 1065353216 v34).
 assert (V36:floating_raw_valid Binary32 v36) by (apply fp32_choice_binary_valid;assumption).
 set (v37:=fp32_choice_binary choices 37 ComputeMultiply v36 v36).
 assert (V37:floating_raw_valid Binary32 v37) by (apply fp32_choice_binary_valid;assumption).
 set (v38:=fp32_choice_binary choices 38 ComputeMultiply v34 v34).
 assert (V38:floating_raw_valid Binary32 v38) by (apply fp32_choice_binary_valid;assumption).
 assert (V39:floating_raw_valid Binary32 2139095040) by (vm_compute;intuition discriminate).
 set (flag40:=compare_bits iw (Integer W32) UGt magnitude 2139095040).
 assert (V41:floating_raw_valid Binary32 2147483648) by (vm_compute;intuition discriminate).
 set (flag42:=compare_bits iw (Integer W32) UGe raw 2147483648).
 assert (V43:floating_raw_valid Binary32 897581056) by (vm_compute;intuition discriminate).
 set (flag44:=compare_bits iw (Integer W32) ULe magnitude 897581056).
 assert (V45:floating_raw_valid Binary32 1120927744) by (vm_compute;intuition discriminate).
 set (flag46:=compare_bits iw (Integer W32) UGe magnitude 1120927744).
 assert (V47:floating_raw_valid Binary32 0) by (vm_compute;intuition discriminate).
 set (v48:=if flag46 then (0:Z) else (v37:Z)).
 assert (V48:floating_raw_valid Binary32 v48) by (unfold v48;destruct flag46;assumption).
 assert (V49:floating_raw_valid Binary32 1118961664) by (vm_compute;intuition discriminate).
 set (flag50:=compare_bits iw (Integer W32) UGe magnitude 1118961664).
 assert (V51:floating_raw_valid Binary32 2139095040) by (vm_compute;intuition discriminate).
 set (v52:=if flag50 then (2139095040:Z) else (v38:Z)).
 assert (V52:floating_raw_valid Binary32 v52) by (unfold v52;destruct flag50;assumption).
 set (v53:=if flag42 then (v48:Z) else (v52:Z)).
 assert (V53:floating_raw_valid Binary32 v53) by (unfold v53;destruct flag42;assumption).
 set (v54:=if flag44 then (1065353216:Z) else (v53:Z)).
 assert (V54:floating_raw_valid Binary32 v54) by (unfold v54;destruct flag44;assumption).
 assert (V55:floating_raw_valid Binary32 2143289344) by (vm_compute;intuition discriminate).
 set (v1:=if flag40 then (2143289344:Z) else (v54:Z)).
 assert (V1:floating_raw_valid Binary32 v1) by (unfold v1;destruct flag40;assumption).
 exists v1;split.
 - let program:=eval vm_compute in software_exp_instructions in change (
 software_choice_results choices iw program [1]
 env=Returned [FloatingBinding (FloatBits Binary32 v1)]).
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_to_word_bits iw Binary32 raw Valid)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 2147483647 V3).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_clear_sign iw raw Valid).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_from_word_bits iw Binary32 magnitude MagnitudeValid)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1006632960 V6)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 7 ComputeMultiply magnitude 1006632960 MagnitudeValid V6).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 882111102 V8)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 909700893 V9)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 10 v7 882111102 909700893 V7 V8 V9).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 936381697 V11)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 12 v7 v10 936381697 V7 V10 V11).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 961547521 V13)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 14 v7 v12 961547521 V7 V12 V13).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 985008993 V15)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 16 v7 v14 985008993 V7 V14 V15).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1007192201 V17)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 18 v7 v16 1007192201 V7 V16 V17).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1026206379 V19)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 20 v7 v18 1026206379 V7 V18 V19).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1042983595 V21)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 22 v7 v20 1042983595 V7 V20 V21).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1056964608 V23)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 24 v7 v22 1056964608 V7 V22 V23).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1065353216 V25)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 26 v7 v24 1065353216 V7 V24 V25).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1065353216 V27)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 28 v7 v26 1065353216 V7 V26 V27).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 29 ComputeMultiply v28 v28 V28 V28).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 30 ComputeMultiply v29 v29 V29 V29).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 31 ComputeMultiply v30 v30 V30 V30).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 32 ComputeMultiply v31 v31 V31 V31).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 33 ComputeMultiply v32 v32 V32 V32).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 34 ComputeMultiply v33 v33 V33 V33).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1065353216 V35)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 36 ComputeDivide 1065353216 v34 V35 V34).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 37 ComputeMultiply v36 v36 V36 V36).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 38 ComputeMultiply v34 v34 V34 V34).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 2139095040 V39).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGt magnitude 2139095040 MagnitudeValid V39).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 2147483648 V41).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGe raw 2147483648 Valid V41).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 897581056 V43).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw ULe magnitude 897581056 MagnitudeValid V43).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 1120927744 V45).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGe magnitude 1120927744 MagnitudeValid V45).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 0 V47)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_select iw Binary32 flag46 0 v37 V47 V37)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant iw 1118961664 V49).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGe magnitude 1118961664 MagnitudeValid V49).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 2139095040 V51)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_select iw Binary32 flag50 2139095040 v38 V51 V38)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_select iw Binary32 flag42 v48 v52 V48 V52)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_select iw Binary32 flag44 1065353216 v53 V35 V53)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 2143289344 V55)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_select iw Binary32 flag40 2143289344 v54 V55 V54)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb];reflexivity.
 - unfold fp32_exp_choice_eager.
   rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
   unfold fp32_exp_choice_core.
   cbn [fp32_exp_choice_horner fp32_exp_coefficients fp32_exp_choice_squares length].
   unfold v1,v54,v53,v52,flag50,v48,flag46,flag44,flag42,flag40,v38,v37,v36,v34,v33,v32,v31,v30,v29,v28,v26,v24,v22,v20,v18,v16,v14,v12,v10,v7.
   cbn [compare_bits].
   reflexivity.
Qed.
Theorem software_exp_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 exists result,software_choice_results choices iw software_exp_instructions [1]
 (software_exp_input_environment raw)=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_choice_eager choices raw=Some result.
Proof.
 intros choices iw raw Valid;apply software_exp_choice_capture_execution;try assumption;[reflexivity|].
 intros id Range;unfold software_exp_input_environment.
 destruct (Nat.eqb id 0) eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity].
Qed.
Theorem software_exp_choice_permitted : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 exists final result,software_permitted_sequence iw software_exp_instructions
  (software_exp_input_environment raw) final /\
 lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_exp_choice_eager choices raw=Some result.
Proof.
 intros choices iw raw Valid.
 destruct (software_exp_choice_execution choices iw raw Valid) as [result [Executed Computed]].
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence choices iw software_exp_instructions (software_exp_input_environment raw))
  as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists final,result;split;[eapply software_choice_sequence_permitted;exact Sequence|auto].
Qed.
Theorem software_exp_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_exp_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_exp_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_exp_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_exp_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_exp_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 56) software_exp_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 56) software_exp_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
