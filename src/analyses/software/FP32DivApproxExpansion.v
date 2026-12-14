(** * Actual typed SSA expansion of the declared approximate division.
    The graph is executed under arbitrary per-site FP32 arithmetic choices;
    the reference choices give the ordinary region execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps
 FloatingBitcast FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware RuntimeBinding RuntimeTypes
 ExecutionOutcome StaticTypes RuntimeStructured StructuredIR NormalizedPrimitive NormalizedVector
 NormalizedSoftwareApprox.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareApproxSteps.
From Kcert.Analyses.execution Require Import BoundedStraightRegion PrimitiveRegionRenaming.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
Import ListNotations.
Open Scope nat_scope.
Definition software_diva_type_environment : type_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingType Binary32) else
  if Nat.eqb id 1 then Some (FloatingType Binary32) else None.
Definition software_diva_decoded :=
 decode_normalized_primitive_sequence Index64 software_diva_type_environment software_div_approx_expansion.
Theorem software_diva_decoded_defined : exists instructions final,software_diva_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_diva_instructions :=
 match software_diva_decoded with Some(instructions,_)=>instructions|None=>[]end.
Definition software_diva_region := fold_right RegionDo (RegionEnd YieldExit [2]) software_diva_instructions.
Definition software_diva_input_environment numerator divisor : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 numerator)) else
  if Nat.eqb id 1 then Some (FloatingBinding (FloatBits Binary32 divisor)) else None.
Theorem software_diva_region_bounded : bounded_straight_value_regionb 32 software_diva_region=true.
Proof. vm_compute;reflexivity. Qed.
Theorem software_diva_identity_rename :
 rename_primitive_value_region (fun id=>id) software_diva_region=Some software_diva_region.
Proof. vm_compute;reflexivity. Qed.
Theorem software_diva_instructions_length : List.length software_diva_instructions=30.
Proof. vm_compute;reflexivity. Qed.


Theorem software_diva_choice_capture_execution : forall choices iw numerator divisor env,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env 0=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env 1=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_diva_instructions [2] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ result=fp32_div_approx_graph choices numerator divisor.
Proof.
 intros choices iw numerator divisor env NumeratorValid DivisorValid Numerator Divisor Fresh.
 assert (C4:floating_raw_valid Binary32 2129859011) by (apply fp32_constant_valid;lia).
 set (w5:=fp32_word_wrap (2129859011-divisor)).
 assert (W5:floating_raw_valid Binary32 w5) by (apply fp32_word_wrap_valid).
 assert (C7:floating_raw_valid Binary32 3212836864) by (apply fp32_constant_valid;lia).
 set (v8:=fp32_choice_binary choices 8 ComputeMultiply divisor 3212836864).
 assert (V8:floating_raw_valid Binary32 v8) by (apply fp32_choice_binary_valid;assumption).
 assert (C9:floating_raw_valid Binary32 1065353216) by (apply fp32_constant_valid;lia).
 set (v10:=fp32_choice_fma choices 10 v8 w5 1065353216).
 assert (V10:floating_raw_valid Binary32 v10) by (apply fp32_choice_fma_valid;assumption).
 set (v11:=fp32_choice_fma choices 11 w5 v10 w5).
 assert (V11:floating_raw_valid Binary32 v11) by (apply fp32_choice_fma_valid;assumption).
 set (v12:=fp32_choice_fma choices 12 v8 v11 1065353216).
 assert (V12:floating_raw_valid Binary32 v12) by (apply fp32_choice_fma_valid;assumption).
 set (v13:=fp32_choice_fma choices 13 v12 v12 v12).
 assert (V13:floating_raw_valid Binary32 v13) by (apply fp32_choice_fma_valid;assumption).
 set (v14:=fp32_choice_fma choices 14 v11 v13 v11).
 assert (V14:floating_raw_valid Binary32 v14) by (apply fp32_choice_fma_valid;assumption).
 assert (C15:floating_raw_valid Binary32 2147483647) by (apply fp32_constant_valid;lia).
 set (w16:=fp32_word_wrap (Z.land divisor 2147483647)).
 assert (W16:floating_raw_valid Binary32 w16) by (apply fp32_word_wrap_valid).
 assert (C17:floating_raw_valid Binary32 2147483648) by (apply fp32_constant_valid;lia).
 set (w18:=fp32_word_wrap (Z.land divisor 2147483648)).
 assert (W18:floating_raw_valid Binary32 w18) by (apply fp32_word_wrap_valid).
 assert (C20:floating_raw_valid Binary32 2113929216) by (apply fp32_constant_valid;lia).
 set (f21:=compare_bits iw (Integer W32) UGe w16 2113929216).
 set (v22:=if f21 then (w18:Z) else (v14:Z)).
 assert (V22:floating_raw_valid Binary32 v22) by (unfold v22;destruct f21;assumption).
 assert (C23:floating_raw_valid Binary32 2139095040) by (apply fp32_constant_valid;lia).
 set (w24:=fp32_word_wrap (Z.lor w18 2139095040)).
 assert (W24:floating_raw_valid Binary32 w24) by (apply fp32_word_wrap_valid).
 assert (C26:floating_raw_valid Binary32 8388608) by (apply fp32_constant_valid;lia).
 set (f27:=compare_bits iw (Integer W32) ULt w16 8388608).
 set (v28:=if f27 then (w24:Z) else (v22:Z)).
 assert (V28:floating_raw_valid Binary32 v28) by (unfold v28;destruct f27;assumption).
 set (v29:=fp32_choice_binary choices 29 ComputeMultiply numerator v28).
 assert (V29:floating_raw_valid Binary32 v29) by (apply fp32_choice_binary_valid;assumption).
 set (f30:=compare_bits iw (Integer W32) UGt w16 2139095040).
 assert (C31:floating_raw_valid Binary32 2143289344) by (apply fp32_constant_valid;lia).
 set (v2:=if f30 then (2143289344:Z) else (v29:Z)).
 assert (V2:floating_raw_valid Binary32 v2) by (unfold v2;destruct f30;assumption).
 exists v2;split;[|repeat match goal with x:=_ |- _ => subst x end;
  unfold fp32_div_approx_graph,fp32_div_approx_reciprocal_class,fp32_div_approx_refined;
  rewrite (fp32_word_magnitude divisor DivisorValid),(fp32_word_sign divisor DivisorValid),
   (fp32_word_sign_infinity divisor DivisorValid);
  cbn [compare_bits];reflexivity].
 let program:=eval vm_compute in software_diva_instructions in change (
 software_choice_results choices iw program [2] env=Returned [FloatingBinding (FloatBits Binary32 v2)]).
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_to_word iw divisor DivisorValid)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2129859011 C4).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_subtract iw 2129859011 divisor C4 DivisorValid).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_from_word iw w5 W5)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 3212836864 C7)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_binary choices iw 8 ComputeMultiply divisor 3212836864 DivisorValid C7).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1065353216 C9)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_fma choices iw 10 v8 w5 1065353216 V8 W5 C9).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_fma choices iw 11 w5 v10 w5 W5 V10 W5).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_fma choices iw 12 v8 v11 1065353216 V8 V11 C9).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_fma choices iw 13 v12 v12 v12 V12 V12 V12).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_fma choices iw 14 v11 v13 v11 V11 V13 V11).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2147483647 C15).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_and iw divisor 2147483647 DivisorValid C15).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2147483648 C17).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_and iw divisor 2147483648 DivisorValid C17).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_from_word iw w18 W18)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2113929216 C20).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_compare iw UGe w16 2113929216 W16 C20).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f21 w18 v14 W18 V14)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2139095040 C23).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_or iw w18 2139095040 W18 C23).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_from_word iw w24 W24)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_constant_bits iw 8388608 C26).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_compare iw ULt w16 8388608 W16 C26).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f27 w24 v22 W24 V22)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (software_choice_binary choices iw 29 ComputeMultiply numerator v28 NumeratorValid V28).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:exact (eval_software_word_compare iw UGt w16 2139095040 W16 C23).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 2143289344 C31)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Numerator,?Divisor;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f30 2143289344 v29 C31 V29)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb];reflexivity.
Qed.
Lemma software_diva_input_fresh : forall numerator divisor id,(2<=id<32)%nat ->
 software_diva_input_environment numerator divisor id=None.
Proof.
 intros numerator divisor id Range;unfold software_diva_input_environment.
 destruct (Nat.eqb id 0) eqn:Zero;[apply Nat.eqb_eq in Zero;lia|].
 destruct (Nat.eqb id 1) eqn:One;[apply Nat.eqb_eq in One;lia|reflexivity].
Qed.
Theorem software_diva_choice_execution : forall choices iw numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 software_choice_results choices iw software_diva_instructions [2] (software_diva_input_environment numerator divisor)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_div_approx_graph choices numerator divisor))].
Proof.
 intros choices iw numerator divisor NumeratorValid DivisorValid.
 destruct (software_diva_choice_capture_execution choices iw numerator divisor
  (software_diva_input_environment numerator divisor) NumeratorValid DivisorValid eq_refl eq_refl
  (software_diva_input_fresh numerator divisor)) as [result [Executed ->]].
 exact Executed.
Qed.
Theorem software_diva_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_diva_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_diva_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_diva_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_diva_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_diva_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 32) software_diva_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 32) software_diva_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
Theorem software_diva_choice_permitted : forall choices iw numerator divisor,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 exists final,software_permitted_sequence iw software_diva_instructions
  (software_diva_input_environment numerator divisor) final /\
 lookup_bindings final [2]=Returned [FloatingBinding (FloatBits Binary32 (fp32_div_approx_graph choices numerator divisor))].
Proof.
 intros choices iw numerator divisor NumeratorValid DivisorValid.
 pose proof (software_diva_choice_execution choices iw numerator divisor NumeratorValid DivisorValid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence choices iw software_diva_instructions (software_diva_input_environment numerator divisor))
  as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists final;split;[eapply software_choice_sequence_permitted;exact Sequence|exact Executed].
Qed.

(** Reference execution of the actual decoded region and its private frame. *)
Theorem software_diva_canonical_execution : forall numerator divisor cfg context memory,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 check_execution_context Index64 context=Returned tt ->
 exists result,eval_region_in_context 35 Index64 cfg context YieldExit [FloatingType Binary32]
 software_diva_region (software_diva_input_environment numerator divisor) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory) /\ fp32_div_approx numerator divisor=Some result.
Proof.
 intros numerator divisor cfg context memory NumeratorValid DivisorValid Context.
 pose proof (software_diva_choice_execution fp32_reference_choices Index64 numerator divisor NumeratorValid DivisorValid)
  as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence fp32_reference_choices Index64 software_diva_instructions
  (software_diva_input_environment numerator divisor)) as [final| | | |] eqn:Sequence;
  cbn [bind_execution] in Executed;try discriminate.
 exists (fp32_div_approx_graph fp32_reference_choices numerator divisor);split.
 - unfold software_diva_region;rewrite (software_reference_region software_diva_instructions 35 Index64 cfg context
    [FloatingType Binary32] [2] (software_diva_input_environment numerator divisor) memory final Context
    software_diva_instructions_realizable Sequence ltac:(rewrite software_diva_instructions_length;lia)).
   rewrite Executed;cbn [bind_execution].
   pose proof (fp32_div_approx_graph_valid fp32_reference_choices numerator divisor NumeratorValid DivisorValid)
    as ResultValid.
   apply floating_raw_validb_spec in ResultValid.
   cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
     floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
   rewrite ResultValid;reflexivity.
 - unfold fp32_div_approx;rewrite (proj2 (floating_raw_validb_spec _ _) NumeratorValid),
    (proj2 (floating_raw_validb_spec _ _) DivisorValid);reflexivity.
Qed.
Theorem software_diva_canonical_result : forall numerator divisor result cfg context memory,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 fp32_div_approx numerator divisor=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_region_in_context 35 Index64 cfg context YieldExit [FloatingType Binary32]
 software_diva_region (software_diva_input_environment numerator divisor) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros numerator divisor result cfg context memory NumeratorValid DivisorValid Computed Context.
 destruct (software_diva_canonical_execution numerator divisor cfg context memory NumeratorValid DivisorValid Context)
  as [actual [Executed Expected]].
 rewrite Computed in Expected;injection Expected as Equal;subst;assumption.
Qed.
Theorem software_diva_capture_execution : forall numerator divisor result cfg context memory env,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 fp32_div_approx numerator divisor=Some result ->
 check_execution_context Index64 context=Returned tt ->
 env 0=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env 1=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env id=None) ->
 eval_region_in_context 35 Index64 cfg context YieldExit [FloatingType Binary32]
 software_diva_region env memory=Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros numerator divisor result cfg context memory env NumeratorValid DivisorValid Computed Context
  Numerator Divisor Fresh.
 eapply renamed_primitive_value_region with (bound:=32) (rename:=fun id=>id)
   (body:=software_diva_region) (first:=software_diva_input_environment numerator divisor).
 - exact Context.
 - unfold vector_renaming_injective;auto.
 - unfold vector_renamed_environment,environments_agree_below;intros id Bound.
   unfold software_diva_input_environment;destruct (Nat.eqb id 0) eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst;symmetry;assumption.
   + destruct (Nat.eqb id 1) eqn:One.
     * apply Nat.eqb_eq in One;subst;symmetry;assumption.
     * apply Nat.eqb_neq in Zero,One;symmetry;apply Fresh;lia.
 - exact software_diva_region_bounded.
 - exact software_diva_identity_rename.
 - apply software_diva_canonical_result;assumption.
Qed.
Definition software_diva_true_environment numerator divisor :=
 software_bind (software_diva_input_environment numerator divisor) 32 (ScalarBinding (Bits (Integer W1) 1%Z)).
Definition software_diva_wrapper := IfInstruction 32 [2] [FloatingType Binary32]
 software_diva_region (RegionEnd YieldExit [0]).
Theorem software_diva_wrapper_execution : forall numerator divisor result cfg context memory,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 fp32_div_approx numerator divisor=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 35 (eval_region_in_context 35 Index64 cfg context)
 software_diva_wrapper (software_diva_true_environment numerator divisor) memory=
 Returned (software_bind (software_diva_true_environment numerator divisor) 2
  (FloatingBinding (FloatBits Binary32 result)),memory).
Proof.
 intros numerator divisor result cfg context memory NumeratorValid DivisorValid Computed Context.
 assert (Core:eval_region_in_context 35 Index64 cfg context YieldExit [FloatingType Binary32]
  software_diva_region (software_diva_true_environment numerator divisor) memory=
  Returned ([FloatingBinding (FloatBits Binary32 result)],memory)).
 { apply software_diva_capture_execution with (numerator:=numerator) (divisor:=divisor);try assumption;
    try reflexivity.
   intros id Range;unfold software_diva_true_environment,software_bind.
   assert (NotTrue:Nat.eqb id 32=false) by (apply Nat.eqb_neq;lia).
   rewrite NotTrue;apply software_diva_input_fresh;lia. }
 unfold software_diva_wrapper;unfold eval_instruction_in_context at 1.
 rewrite Context;cbn [bind_execution].
 change (lookup_scalar (software_diva_true_environment numerator divisor) 32) with (Returned (Bits (Integer W1) 1%Z)).
 cbn [bind_execution];rewrite software_true_if,Core.
 pose proof (fp32_div_approx_valid _ _ _ Computed) as ResultValid.
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [bind_instruction_results bind_runtime_values bind_execution bind_fresh
   software_diva_true_environment software_diva_input_environment software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_diva_wrapper_frame : forall numerator divisor result cfg context memory final after,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 fp32_div_approx numerator divisor=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 35 (eval_region_in_context 35 Index64 cfg context)
 software_diva_wrapper (software_diva_true_environment numerator divisor) memory=Returned(final,after) ->
 after=memory /\ forall id,id<>2 -> final id=software_diva_true_environment numerator divisor id.
Proof.
 intros numerator divisor result cfg context memory final after NumeratorValid DivisorValid Computed Context Executed.
 rewrite (software_diva_wrapper_execution numerator divisor result cfg context memory NumeratorValid DivisorValid
  Computed Context) in Executed.
 injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind.
 rewrite (proj2 (Nat.eqb_neq id 2) Different);reflexivity.
Qed.
