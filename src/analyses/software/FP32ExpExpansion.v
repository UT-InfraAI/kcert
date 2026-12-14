(** * Actual typed SSA expansion of the versioned software exponential. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps
 FloatingBitcast FloatingExpSoftware FloatingExpGuarded FloatingExpExpansionTrace RuntimeBinding RuntimeTypes
 ExecutionOutcome StaticTypes RuntimeStructured StructuredIR NormalizedPrimitive NormalizedVector NormalizedSoftware.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps.
From Kcert.Analyses.execution Require Import BoundedStraightRegion PrimitiveRegionRenaming.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
Import ListNotations.
Open Scope nat_scope.
Definition software_exp_type_environment : type_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingType Binary32) else None.
Definition software_exp_decoded :=
 decode_normalized_primitive_sequence Index64 software_exp_type_environment software_exp_canonical_expansion.
Theorem software_exp_decoded_defined : exists instructions final,software_exp_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_exp_instructions := match software_exp_decoded with Some(instructions,_)=>instructions|None=>[]end.
Definition software_exp_region := fold_right RegionDo (RegionEnd YieldExit [1]) software_exp_instructions.
Definition software_exp_input_environment raw : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 raw)) else None.
Theorem software_exp_region_bounded : bounded_straight_value_regionb 56 software_exp_region=true.
Proof. vm_compute;reflexivity. Qed.
Theorem software_exp_identity_rename :
 rename_primitive_value_region (fun id=>id) software_exp_region=Some software_exp_region.
Proof. vm_compute;reflexivity. Qed.

Theorem software_exp_canonical_execution : forall raw cfg context memory,
 floating_raw_valid Binary32 raw -> check_execution_context Index64 context=Returned tt ->
 exists result,eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_exp_region (software_exp_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory) /\ fp32_exp_guarded raw=Some result.
Proof.
 intros raw cfg context memory Valid Context.
 set (magnitude:=(raw mod 2147483648)%Z).
 assert (MagnitudeValid:floating_raw_valid Binary32 magnitude) by (apply fp32_exp_magnitude_valid).
 assert (V3:floating_raw_valid Binary32 2147483647) by (vm_compute;intuition discriminate).
 assert (V6:floating_raw_valid Binary32 1006632960) by (vm_compute;intuition discriminate).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply magnitude 1006632960 MagnitudeValid V6) as [v7 C7].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C7) as V7.
 assert (V8:floating_raw_valid Binary32 882111102) by (vm_compute;intuition discriminate).
 assert (V9:floating_raw_valid Binary32 909700893) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 882111102 909700893 V7 V8 V9) as [v10 C10].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C10) as V10.
 assert (V11:floating_raw_valid Binary32 936381697) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v10 936381697 V7 V10 V11) as [v12 C12].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C12) as V12.
 assert (V13:floating_raw_valid Binary32 961547521) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v12 961547521 V7 V12 V13) as [v14 C14].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C14) as V14.
 assert (V15:floating_raw_valid Binary32 985008993) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v14 985008993 V7 V14 V15) as [v16 C16].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C16) as V16.
 assert (V17:floating_raw_valid Binary32 1007192201) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v16 1007192201 V7 V16 V17) as [v18 C18].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C18) as V18.
 assert (V19:floating_raw_valid Binary32 1026206379) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v18 1026206379 V7 V18 V19) as [v20 C20].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C20) as V20.
 assert (V21:floating_raw_valid Binary32 1042983595) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v20 1042983595 V7 V20 V21) as [v22 C22].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C22) as V22.
 assert (V23:floating_raw_valid Binary32 1056964608) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v22 1056964608 V7 V22 V23) as [v24 C24].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C24) as V24.
 assert (V25:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v24 1065353216 V7 V24 V25) as [v26 C26].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C26) as V26.
 assert (V27:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 destruct (floating_compute_fma_total Binary32 NearestEven v7 v26 1065353216 V7 V26 V27) as [v28 C28].
 pose proof (floating_compute_fma_valid _ _ _ _ _ _ C28) as V28.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v28 v28 V28 V28) as [v29 C29].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C29) as V29.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v29 v29 V29 V29) as [v30 C30].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C30) as V30.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v30 v30 V30 V30) as [v31 C31].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C31) as V31.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v31 v31 V31 V31) as [v32 C32].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C32) as V32.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v32 v32 V32 V32) as [v33 C33].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C33) as V33.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v33 v33 V33 V33) as [v34 C34].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C34) as V34.
 assert (V35:floating_raw_valid Binary32 1065353216) by (vm_compute;intuition discriminate).
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeDivide 1065353216 v34 V35 V34) as [v36 C36].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C36) as V36.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v36 v36 V36 V36) as [v37 C37].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C37) as V37.
 destruct (floating_compute_binary_total Binary32 NearestEven ComputeMultiply v34 v34 V34 V34) as [v38 C38].
 pose proof (floating_compute_binary_valid _ _ _ _ _ _ C38) as V38.
 assert (V39:floating_raw_valid Binary32 2139095040) by (vm_compute;intuition discriminate).
 set (flag40:=compare_bits Index64 (Integer W32) UGt magnitude 2139095040).
 assert (V41:floating_raw_valid Binary32 2147483648) by (vm_compute;intuition discriminate).
 set (flag42:=compare_bits Index64 (Integer W32) UGe raw 2147483648).
 assert (V43:floating_raw_valid Binary32 897581056) by (vm_compute;intuition discriminate).
 set (flag44:=compare_bits Index64 (Integer W32) ULe magnitude 897581056).
 assert (V45:floating_raw_valid Binary32 1120927744) by (vm_compute;intuition discriminate).
 set (flag46:=compare_bits Index64 (Integer W32) UGe magnitude 1120927744).
 assert (V47:floating_raw_valid Binary32 0) by (vm_compute;intuition discriminate).
 set (v48:=if flag46 then (0:Z) else (v37:Z)).
 assert (V48:floating_raw_valid Binary32 v48) by (unfold v48;destruct flag46;assumption).
 assert (V49:floating_raw_valid Binary32 1118961664) by (vm_compute;intuition discriminate).
 set (flag50:=compare_bits Index64 (Integer W32) UGe magnitude 1118961664).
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
 - let program:=eval vm_compute in software_exp_region in change (
 eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32] program
 (software_exp_input_environment raw) memory=Returned ([FloatingBinding (FloatBits Binary32 v1)],memory)).
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_to_word_bits Index64 Binary32 raw Valid).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 2147483647 V3).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_clear_sign Index64 raw Valid).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_from_word_bits Index64 Binary32 magnitude MagnitudeValid).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1006632960 V6).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply magnitude 1006632960 v7 MagnitudeValid V6 C7).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 882111102 V8).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 909700893 V9).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 882111102 909700893 v10 V7 V8 V9 C10).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 936381697 V11).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v10 936381697 v12 V7 V10 V11 C12).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 961547521 V13).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v12 961547521 v14 V7 V12 V13 C14).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 985008993 V15).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v14 985008993 v16 V7 V14 V15 C16).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1007192201 V17).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v16 1007192201 v18 V7 V16 V17 C18).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1026206379 V19).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v18 1026206379 v20 V7 V18 V19 C20).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1042983595 V21).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v20 1042983595 v22 V7 V20 V21 C22).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1056964608 V23).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v22 1056964608 v24 V7 V22 V23 C24).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1065353216 V25).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v24 1065353216 v26 V7 V24 V25 C26).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1065353216 V27).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_fma_bits Index64 Binary32 NearestEven v7 v26 1065353216 v28 V7 V26 V27 C28).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v28 v28 v29 V28 V28 C29).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v29 v29 v30 V29 V29 C30).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v30 v30 v31 V30 V30 C31).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v31 v31 v32 V31 V31 C32).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v32 v32 v33 V32 V32 C33).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v33 v33 v34 V33 V33 C34).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 1065353216 V35).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeDivide 1065353216 v34 v36 V35 V34 C36).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v36 v36 v37 V36 V36 C37).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeMultiply v34 v34 v38 V34 V34 C38).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 2139095040 V39).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_compare Index64 UGt magnitude 2139095040 MagnitudeValid V39).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 2147483648 V41).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_compare Index64 UGe raw 2147483648 Valid V41).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 897581056 V43).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_compare Index64 ULe magnitude 897581056 MagnitudeValid V43).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 1120927744 V45).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_compare Index64 UGe magnitude 1120927744 MagnitudeValid V45).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 0 V47).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_select Index64 Binary32 flag46 0 v37 V47 V37).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_constant Index64 1118961664 V49).
 2:reflexivity.
 erewrite software_scalar_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_word_compare Index64 UGe magnitude 1118961664 MagnitudeValid V49).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 2139095040 V51).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_select Index64 Binary32 flag50 2139095040 v38 V51 V38).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_select Index64 Binary32 flag42 v48 v52 V48 V52).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_select Index64 Binary32 flag44 1065353216 v53 V35 V53).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_floating_constant_bits Index64 Binary32 2143289344 V55).
 2:reflexivity.
 erewrite software_floating_region_step.
 2:exact Context.
 2:reflexivity.
 2:exact (eval_software_select Index64 Binary32 flag40 2143289344 v54 V55 V54).
 2:reflexivity.
 cbn [eval_region_in_context];rewrite Context;cbn [bind_execution lookup_bindings software_bind Nat.eqb].
 fold v1.
   pose proof (proj2 (floating_raw_validb_spec Binary32 v1) V1) as FinalValid.
   cbn [exit_eqb check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
     floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
   rewrite FinalValid;reflexivity.
 - rewrite <-fp32_exp_eager_correct.
   unfold fp32_exp_eager,fp32_exp_eager_core.
   assert (RawB:floating_raw_validb Binary32 raw=true) by (apply floating_raw_validb_spec;assumption).
   rewrite RawB.
   change (fp32_exp_magnitude raw) with magnitude.
   rewrite C7;cbn [fp32_exp_horner fp32_exp_coefficients].
   rewrite C10,C12,C14,C16,C18,C20,C22,C24,C26,C28.
   cbn [fp32_exp_squares].
   rewrite C29,C30,C31,C32,C33,C34,C36,C37,C38.
   rewrite (fp32_exp_unsigned_nan_guard raw Valid).
   unfold v1,v54,v53,v48,v52,flag40,flag42,flag44,flag46,flag50.
   cbn [compare_bits].
   reflexivity.
Qed.

Theorem software_exp_canonical_result : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_exp_region (software_exp_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 destruct (software_exp_canonical_execution raw cfg context memory Valid Context) as [actual [Executed Expected]].
 rewrite Computed in Expected;injection Expected as Equal;subst;assumption.
Qed.
Theorem software_exp_capture_execution : forall raw result cfg context memory env,
 floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
 software_exp_region env memory=Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory env Valid Computed Context Input Fresh.
 eapply renamed_primitive_value_region with (bound:=56) (rename:=fun id=>id)
   (body:=software_exp_region) (first:=software_exp_input_environment raw).
 - exact Context.
 - unfold vector_renaming_injective;auto.
 - unfold vector_renamed_environment,environments_agree_below;intros id Bound.
   unfold software_exp_input_environment;destruct (Nat.eqb id 0) eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst;symmetry;assumption.
   + apply Nat.eqb_neq in Zero;symmetry;apply Fresh;lia.
 - exact software_exp_region_bounded.
 - exact software_exp_identity_rename.
 - apply software_exp_canonical_result;assumption.
Qed.
Definition software_exp_true_environment raw :=
 software_bind (software_exp_input_environment raw) 56 (ScalarBinding (Bits (Integer W1) 1%Z)).
Definition software_exp_wrapper := IfInstruction 56 [1] [FloatingType Binary32]
 software_exp_region (RegionEnd YieldExit [0]).
Theorem software_exp_wrapper_execution : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 60 (eval_region_in_context 60 Index64 cfg context)
 software_exp_wrapper (software_exp_true_environment raw) memory=
 Returned (software_bind (software_exp_true_environment raw) 1 (FloatingBinding (FloatBits Binary32 result)),memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 assert (Core:eval_region_in_context 60 Index64 cfg context YieldExit [FloatingType Binary32]
  software_exp_region (software_exp_true_environment raw) memory=
  Returned ([FloatingBinding (FloatBits Binary32 result)],memory)).
 { apply software_exp_capture_execution with (raw:=raw);try assumption.
   - reflexivity.
   - intros id Range;unfold software_exp_true_environment,software_bind,software_exp_input_environment.
     assert (NotTrue:Nat.eqb id 56=false) by (apply Nat.eqb_neq;lia).
     assert (NotInput:Nat.eqb id 0=false) by (apply Nat.eqb_neq;lia).
     rewrite NotTrue,NotInput;reflexivity. }
 unfold software_exp_wrapper;unfold eval_instruction_in_context at 1.
 rewrite Context;cbn [bind_execution].
 change (lookup_scalar (software_exp_true_environment raw) 56) with (Returned (Bits (Integer W1) 1%Z)).
 cbn [bind_execution];rewrite software_true_if,Core.
 pose proof (fp32_exp_guarded_valid _ _ Computed) as ResultValid.
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [bind_instruction_results bind_runtime_values bind_execution bind_fresh
   software_exp_true_environment software_exp_input_environment software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_exp_wrapper_frame : forall raw result cfg context memory final after,
 floating_raw_valid Binary32 raw -> fp32_exp_guarded raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 60 (eval_region_in_context 60 Index64 cfg context)
 software_exp_wrapper (software_exp_true_environment raw) memory=Returned(final,after) ->
 after=memory /\ forall id,id<>1 -> final id=software_exp_true_environment raw id.
Proof.
 intros raw result cfg context memory final after Valid Computed Context Executed.
 rewrite (software_exp_wrapper_execution raw result cfg context memory Valid Computed Context) in Executed.
 injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind.
 rewrite (proj2 (Nat.eqb_neq id 1) Different);reflexivity.
Qed.
