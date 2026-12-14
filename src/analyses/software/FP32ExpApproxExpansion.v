(** * Actual typed SSA expansion of the declared approximate exponential.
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
Definition software_expa_type_environment : type_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingType Binary32) else None.
Definition software_expa_decoded :=
 decode_normalized_primitive_sequence Index64 software_expa_type_environment software_exp_approx_expansion.
Theorem software_expa_decoded_defined : exists instructions final,software_expa_decoded=Some(instructions,final).
Proof. vm_compute;eexists;eexists;reflexivity. Qed.
Definition software_expa_instructions :=
 match software_expa_decoded with Some(instructions,_)=>instructions|None=>[]end.
Definition software_expa_region := fold_right RegionDo (RegionEnd YieldExit [1]) software_expa_instructions.
Definition software_expa_input_environment raw : runtime_environment :=
 fun id=>if Nat.eqb id 0 then Some (FloatingBinding (FloatBits Binary32 raw)) else None.
Theorem software_expa_region_bounded : bounded_straight_value_regionb 41 software_expa_region=true.
Proof. vm_compute;reflexivity. Qed.
Theorem software_expa_identity_rename :
 rename_primitive_value_region (fun id=>id) software_expa_region=Some software_expa_region.
Proof. vm_compute;reflexivity. Qed.
Theorem software_expa_instructions_length : List.length software_expa_instructions=40.
Proof. vm_compute;reflexivity. Qed.

Theorem software_expa_choice_capture_execution : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<41)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_expa_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ result=fp32_exp_approx_graph choices raw.
Proof.
 intros choices iw raw env Valid Input Fresh.
 assert (C3:floating_raw_valid Binary32 1069066811) by (apply fp32_constant_valid;lia).
 assert (C4:floating_raw_valid Binary32 1262485504) by (apply fp32_constant_valid;lia).
 set (v5:=fp32_choice_fma choices 5 raw 1069066811 1262485504).
 assert (V5:floating_raw_valid Binary32 v5) by (apply fp32_choice_fma_valid;assumption).
 assert (C6:floating_raw_valid Binary32 3409969152) by (apply fp32_constant_valid;lia).
 set (v7:=fp32_choice_binary choices 7 ComputeAdd v5 3409969152).
 assert (V7:floating_raw_valid Binary32 v7) by (apply fp32_choice_binary_valid;assumption).
 assert (C8:floating_raw_valid Binary32 3207688728) by (apply fp32_constant_valid;lia).
 set (v9:=fp32_choice_fma choices 9 v7 3207688728 raw).
 assert (V9:floating_raw_valid Binary32 v9) by (apply fp32_choice_fma_valid;assumption).
 assert (C10:floating_raw_valid Binary32 985008993) by (apply fp32_constant_valid;lia).
 assert (C11:floating_raw_valid Binary32 1007192201) by (apply fp32_constant_valid;lia).
 set (v12:=fp32_choice_fma choices 12 985008993 v9 1007192201).
 assert (V12:floating_raw_valid Binary32 v12) by (apply fp32_choice_fma_valid;assumption).
 assert (C13:floating_raw_valid Binary32 1026206379) by (apply fp32_constant_valid;lia).
 set (v14:=fp32_choice_fma choices 14 v12 v9 1026206379).
 assert (V14:floating_raw_valid Binary32 v14) by (apply fp32_choice_fma_valid;assumption).
 assert (C15:floating_raw_valid Binary32 1042983595) by (apply fp32_constant_valid;lia).
 set (v16:=fp32_choice_fma choices 16 v14 v9 1042983595).
 assert (V16:floating_raw_valid Binary32 v16) by (apply fp32_choice_fma_valid;assumption).
 assert (C17:floating_raw_valid Binary32 1056964608) by (apply fp32_constant_valid;lia).
 set (v18:=fp32_choice_fma choices 18 v16 v9 1056964608).
 assert (V18:floating_raw_valid Binary32 v18) by (apply fp32_choice_fma_valid;assumption).
 assert (C19:floating_raw_valid Binary32 1065353216) by (apply fp32_constant_valid;lia).
 set (v20:=fp32_choice_fma choices 20 v18 v9 1065353216).
 assert (V20:floating_raw_valid Binary32 v20) by (apply fp32_choice_fma_valid;assumption).
 set (v21:=fp32_choice_fma choices 21 v20 v9 1065353216).
 assert (V21:floating_raw_valid Binary32 v21) by (apply fp32_choice_fma_valid;assumption).
 assert (C24:floating_raw_valid Binary32 23) by (apply fp32_constant_valid;lia).
 set (w25:=fp32_word_wrap (Z.shiftl v5 23)).
 assert (W25:floating_raw_valid Binary32 w25) by (apply fp32_word_wrap_valid).
 set (w26:=fp32_word_wrap (v21+w25)).
 assert (W26:floating_raw_valid Binary32 w26) by (apply fp32_word_wrap_valid).
 assert (C28:floating_raw_valid Binary32 1118925336) by (apply fp32_constant_valid;lia).
 set (f29:=compare_bits iw (Integer W32) SGe raw 1118925336).
 assert (C30:floating_raw_valid Binary32 2139095040) by (apply fp32_constant_valid;lia).
 set (v31:=if f29 then (2139095040:Z) else (w26:Z)).
 assert (V31:floating_raw_valid Binary32 v31) by (unfold v31;destruct f29;assumption).
 assert (C32:floating_raw_valid Binary32 3266183168) by (apply fp32_constant_valid;lia).
 set (f33:=compare_bits iw (Integer W32) UGt raw 3266183168).
 assert (C34:floating_raw_valid Binary32 0) by (apply fp32_constant_valid;lia).
 set (v35:=if f33 then (0:Z) else (v31:Z)).
 assert (V35:floating_raw_valid Binary32 v35) by (unfold v35;destruct f33;assumption).
 assert (C36:floating_raw_valid Binary32 2147483647) by (apply fp32_constant_valid;lia).
 set (w37:=fp32_word_wrap (Z.land raw 2147483647)).
 assert (W37:floating_raw_valid Binary32 w37) by (apply fp32_word_wrap_valid).
 assert (C38:floating_raw_valid Binary32 2139095040) by (apply fp32_constant_valid;lia).
 set (f39:=compare_bits iw (Integer W32) UGt w37 2139095040).
 assert (C40:floating_raw_valid Binary32 2143289344) by (apply fp32_constant_valid;lia).
 set (v1:=if f39 then (2143289344:Z) else (v35:Z)).
 assert (V1:floating_raw_valid Binary32 v1) by (unfold v1;destruct f39;assumption).
 exists v1;split;[|repeat match goal with x:=_ |- _ => subst x end;unfold fp32_exp_approx_graph,fp32_exp_approx_scale;
  rewrite (fp32_word_magnitude raw Valid),(fp32_word_signed_ge iw raw 1118925336 Valid ltac:(lia));
  cbn [compare_bits];reflexivity].
 let program:=eval vm_compute in software_expa_instructions in change (
 software_choice_results choices iw program [1] env=Returned [FloatingBinding (FloatBits Binary32 v1)]).
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_to_word iw raw Valid)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1069066811 C3)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1262485504 C4)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 5 raw 1069066811 1262485504 Valid C3 C4).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 3409969152 C6)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_binary choices iw 7 ComputeAdd v5 3409969152 V5 C6).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 3207688728 C8)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 9 v7 3207688728 raw V7 C8 Valid).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 985008993 C10)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1007192201 C11)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 12 985008993 v9 1007192201 C10 V9 C11).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1026206379 C13)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 14 v12 v9 1026206379 V12 V9 C13).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1042983595 C15)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 16 v14 v9 1042983595 V14 V9 C15).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1056964608 C17)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 18 v16 v9 1056964608 V16 V9 C17).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 1065353216 C19)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 20 v18 v9 1065353216 V18 V9 C19).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (software_choice_fma choices iw 21 v20 v9 1065353216 V20 V9 C19).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_to_word iw v21 V21)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_to_word iw v5 V5)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant_bits iw 23 C24).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_shift23 iw v5 V5).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_add iw v21 w25 V21 W25).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_from_word iw w26 W26)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant_bits iw 1118925336 C28).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw SGe raw 1118925336 Valid C28).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 2139095040 C30)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f29 2139095040 w26 C30 W26)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant_bits iw 3266183168 C32).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGt raw 3266183168 Valid C32).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 0 C34)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f33 0 v31 C34 V31)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2147483647 C36).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_and iw raw 2147483647 Valid C36).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_constant_bits iw 2139095040 C38).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_scalar_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:exact (eval_software_word_compare iw UGt w37 2139095040 W37 C38).
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_floating_constant_bits iw Binary32 2143289344 C40)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 erewrite software_choice_floating_step_at.
 2:cbn [lookup_bindings lookup_scalars software_bind Nat.eqb];rewrite ?Input;reflexivity.
 2:eapply software_choice_transport_returned;[reflexivity|exact (eval_software_flag_select iw f39 2143289344 v35 C40 V35)].
 2:cbn [software_bind Nat.eqb];apply Fresh;lia.
 unfold software_choice_results;cbn [software_choice_sequence bind_execution lookup_bindings software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_expa_choice_execution : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 software_choice_results choices iw software_expa_instructions [1] (software_expa_input_environment raw)=
 Returned [FloatingBinding (FloatBits Binary32 (fp32_exp_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 destruct (software_expa_choice_capture_execution choices iw raw (software_expa_input_environment raw) Valid
  eq_refl ltac:(intros id Range;unfold software_expa_input_environment;
   destruct (Nat.eqb id 0) eqn:Equal;[apply Nat.eqb_eq in Equal;lia|reflexivity])) as [result [Executed ->]].
 exact Executed.
Qed.
Theorem software_expa_instructions_realizable :
 Forall SoftwareChoiceRealization.software_instruction_realizable software_expa_instructions.
Proof. vm_compute;repeat constructor. Qed.
Theorem software_expa_instruction_sites_unique :
 NoDup (map SoftwareChoiceRealization.software_instruction_site software_expa_instructions).
Proof.
 let ids:=eval vm_compute in (map SoftwareChoiceRealization.software_instruction_site software_expa_instructions) in
 change (NoDup (nodup Nat.eq_dec ids));apply NoDup_nodup.
Qed.
Theorem software_expa_instruction_ids_bounded :
 Forall (BodyCorrespondence.bounded_elementwise_instruction 41) software_expa_instructions.
Proof.
 apply Forall_forall;intros instruction Member.
 apply BodyCorrespondence.bounded_elementwise_instructionb_sound.
 assert (Checked:forallb (BodyCorrespondence.bounded_elementwise_instructionb 41) software_expa_instructions=true)
  by (vm_compute;reflexivity).
 rewrite forallb_forall in Checked;apply Checked;assumption.
Qed.
Theorem software_expa_choice_permitted : forall choices iw raw,
 floating_raw_valid Binary32 raw ->
 exists final,software_permitted_sequence iw software_expa_instructions (software_expa_input_environment raw) final /\
 lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 (fp32_exp_approx_graph choices raw))].
Proof.
 intros choices iw raw Valid.
 pose proof (software_expa_choice_execution choices iw raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence choices iw software_expa_instructions (software_expa_input_environment raw))
  as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists final;split;[eapply software_choice_sequence_permitted;exact Sequence|exact Executed].
Qed.

(** Reference execution of the actual decoded region and its private frame. *)
Theorem software_expa_canonical_execution : forall raw cfg context memory,
 floating_raw_valid Binary32 raw -> check_execution_context Index64 context=Returned tt ->
 exists result,eval_region_in_context 45 Index64 cfg context YieldExit [FloatingType Binary32]
 software_expa_region (software_expa_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory) /\ fp32_exp_approx raw=Some result.
Proof.
 intros raw cfg context memory Valid Context.
 pose proof (software_expa_choice_execution fp32_reference_choices Index64 raw Valid) as Executed.
 unfold software_choice_results in Executed.
 destruct (software_choice_sequence fp32_reference_choices Index64 software_expa_instructions
  (software_expa_input_environment raw)) as [final| | | |] eqn:Sequence;cbn [bind_execution] in Executed;try discriminate.
 exists (fp32_exp_approx_graph fp32_reference_choices raw);split.
 - unfold software_expa_region;rewrite (software_reference_region software_expa_instructions 45 Index64 cfg context
    [FloatingType Binary32] [1] (software_expa_input_environment raw) memory final Context
    software_expa_instructions_realizable Sequence ltac:(rewrite software_expa_instructions_length;lia)).
   rewrite Executed;cbn [bind_execution].
   pose proof (fp32_exp_approx_graph_valid fp32_reference_choices raw) as ResultValid.
   apply floating_raw_validb_spec in ResultValid.
   cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
     floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
   rewrite ResultValid;reflexivity.
 - unfold fp32_exp_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid);reflexivity.
Qed.
Theorem software_expa_canonical_result : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_exp_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_region_in_context 45 Index64 cfg context YieldExit [FloatingType Binary32]
 software_expa_region (software_expa_input_environment raw) memory=
 Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 destruct (software_expa_canonical_execution raw cfg context memory Valid Context) as [actual [Executed Expected]].
 rewrite Computed in Expected;injection Expected as Equal;subst;assumption.
Qed.
Theorem software_expa_capture_execution : forall raw result cfg context memory env,
 floating_raw_valid Binary32 raw -> fp32_exp_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<41)%nat -> env id=None) ->
 eval_region_in_context 45 Index64 cfg context YieldExit [FloatingType Binary32]
 software_expa_region env memory=Returned ([FloatingBinding (FloatBits Binary32 result)],memory).
Proof.
 intros raw result cfg context memory env Valid Computed Context Input Fresh.
 eapply renamed_primitive_value_region with (bound:=41) (rename:=fun id=>id)
   (body:=software_expa_region) (first:=software_expa_input_environment raw).
 - exact Context.
 - unfold vector_renaming_injective;auto.
 - unfold vector_renamed_environment,environments_agree_below;intros id Bound.
   unfold software_expa_input_environment;destruct (Nat.eqb id 0) eqn:Zero.
   + apply Nat.eqb_eq in Zero;subst;symmetry;assumption.
   + apply Nat.eqb_neq in Zero;symmetry;apply Fresh;lia.
 - exact software_expa_region_bounded.
 - exact software_expa_identity_rename.
 - apply software_expa_canonical_result;assumption.
Qed.
Definition software_expa_true_environment raw :=
 software_bind (software_expa_input_environment raw) 41 (ScalarBinding (Bits (Integer W1) 1%Z)).
Definition software_expa_wrapper := IfInstruction 41 [1] [FloatingType Binary32]
 software_expa_region (RegionEnd YieldExit [0]).
Theorem software_expa_wrapper_execution : forall raw result cfg context memory,
 floating_raw_valid Binary32 raw -> fp32_exp_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 45 (eval_region_in_context 45 Index64 cfg context)
 software_expa_wrapper (software_expa_true_environment raw) memory=
 Returned (software_bind (software_expa_true_environment raw) 1 (FloatingBinding (FloatBits Binary32 result)),memory).
Proof.
 intros raw result cfg context memory Valid Computed Context.
 assert (Core:eval_region_in_context 45 Index64 cfg context YieldExit [FloatingType Binary32]
  software_expa_region (software_expa_true_environment raw) memory=
  Returned ([FloatingBinding (FloatBits Binary32 result)],memory)).
 { apply software_expa_capture_execution with (raw:=raw);try assumption.
   - reflexivity.
   - intros id Range;unfold software_expa_true_environment,software_bind,software_expa_input_environment.
     assert (NotTrue:Nat.eqb id 41=false) by (apply Nat.eqb_neq;lia).
     assert (NotInput:Nat.eqb id 0=false) by (apply Nat.eqb_neq;lia).
     rewrite NotTrue,NotInput;reflexivity. }
 unfold software_expa_wrapper;unfold eval_instruction_in_context at 1.
 rewrite Context;cbn [bind_execution].
 change (lookup_scalar (software_expa_true_environment raw) 41) with (Returned (Bits (Integer W1) 1%Z)).
 cbn [bind_execution];rewrite software_true_if,Core.
 pose proof (fp32_exp_approx_valid _ _ Computed) as ResultValid.
 apply floating_raw_validb_spec in ResultValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite ResultValid;cbn [bind_instruction_results bind_runtime_values bind_execution bind_fresh
   software_expa_true_environment software_expa_input_environment software_bind Nat.eqb];reflexivity.
Qed.
Theorem software_expa_wrapper_frame : forall raw result cfg context memory final after,
 floating_raw_valid Binary32 raw -> fp32_exp_approx raw=Some result ->
 check_execution_context Index64 context=Returned tt ->
 eval_instruction_in_context Index64 cfg context 45 (eval_region_in_context 45 Index64 cfg context)
 software_expa_wrapper (software_expa_true_environment raw) memory=Returned(final,after) ->
 after=memory /\ forall id,id<>1 -> final id=software_expa_true_environment raw id.
Proof.
 intros raw result cfg context memory final after Valid Computed Context Executed.
 rewrite (software_expa_wrapper_execution raw result cfg context memory Valid Computed Context) in Executed.
 injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind.
 rewrite (proj2 (Nat.eqb_neq id 1) Different);reflexivity.
Qed.
