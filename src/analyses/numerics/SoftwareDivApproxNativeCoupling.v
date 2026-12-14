(** * Source-bound approximate division expansion under existing native choices.
    Every permitted trace of the actual decoded graph, including arbitrary
    alpha-renaming, returns the declared [fp32-div-approx/v1] result up to the
    existing arithmetic NaN relation (only the final strict product may be a
    NaN). No division or approximate device instruction is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingResult FloatingOps
 FloatingSoftware FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware RuntimeBinding RuntimeTypes
 RuntimeStructured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingDivApproxBound FloatingSoftwareContract.
From Kcert.Analyses.software Require Import FloatingNativeChoices SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareChoiceRenaming FP32DivApproxExpansion.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
Import ListNotations.
Theorem software_diva_choice_capture_related : forall choices iw numerator divisor env,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env 0=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env 1=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env id=None) ->
 exists actual reference,software_choice_results choices iw software_diva_instructions [2] env=
 Returned [FloatingBinding (FloatBits Binary32 actual)] /\ fp32_div_approx numerator divisor=Some reference /\
 floating_result_equiv Binary32 reference actual.
Proof.
 intros choices iw numerator divisor env NumeratorValid DivisorValid Numerator Divisor Fresh.
 destruct (software_diva_choice_capture_execution choices iw numerator divisor env NumeratorValid DivisorValid
  Numerator Divisor Fresh) as [actual [Executed Graph]].
 exists actual,(fp32_div_approx_graph fp32_reference_choices numerator divisor);split;[exact Executed|split].
 - unfold fp32_div_approx;rewrite (proj2 (floating_raw_validb_spec _ _) NumeratorValid),
    (proj2 (floating_raw_validb_spec _ _) DivisorValid);reflexivity.
 - rewrite Graph;apply fp32_div_approx_choice_equiv;assumption.
Qed.
Theorem software_diva_choice_capture_scalar_contract : forall choices iw numerator divisor env,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env 0=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env 1=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env id=None) ->
 exists actual reference,software_choice_results choices iw software_diva_instructions [2] env=
 Returned [FloatingBinding (FloatBits Binary32 actual)] /\ floating_result_equiv Binary32 reference actual /\
 software_binary_contract_bound (declared_software_binary_contract SoftwareFP32DivApproxV1) numerator divisor reference.
Proof.
 intros choices iw numerator divisor env NumeratorValid DivisorValid Numerator Divisor Fresh.
 destruct (software_diva_choice_capture_related choices iw numerator divisor env NumeratorValid DivisorValid
  Numerator Divisor Fresh) as [actual [reference [Executed [Computed Related]]]].
 exists actual,reference;split;[exact Executed|split;[exact Related|]].
 eapply (declared_software_binary_contract_sound SoftwareFP32DivApproxV1);eassumption.
Qed.
Theorem software_diva_every_permitted_trace : forall iw numerator divisor env final,
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env 0=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env 1=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env id=None) ->
 software_permitted_sequence iw software_diva_instructions env final ->
 exists actual reference,lookup_bindings final [2]=Returned [FloatingBinding (FloatBits Binary32 actual)] /\
 fp32_div_approx numerator divisor=Some reference /\ floating_result_equiv Binary32 reference actual.
Proof.
 intros iw numerator divisor env final NumeratorValid DivisorValid Numerator Divisor Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_diva_instructions env final Trace
  software_diva_instructions_realizable software_diva_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 destruct (software_diva_choice_capture_related choices iw numerator divisor env NumeratorValid DivisorValid
  Numerator Divisor Fresh) as [actual [reference [Executed [Computed Related]]]].
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists actual,reference;auto.
Qed.
Theorem software_diva_every_renamed_trace : forall iw rename renamed numerator divisor env final,
 vector_renaming_injective 32 rename ->
 rename_software_instructions rename software_diva_instructions=Some renamed ->
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env (rename 1)=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists actual reference,lookup_bindings final [rename 2]=Returned [FloatingBinding (FloatBits Binary32 actual)] /\
 fp32_div_approx numerator divisor=Some reference /\ floating_result_equiv Binary32 reference actual.
Proof.
 intros iw rename renamed numerator divisor env final Injective Rename NumeratorValid DivisorValid Numerator Divisor
  Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_diva_instructions 32 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_diva_instructions_realizable software_diva_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_diva_every_permitted_trace iw numerator divisor (fun id=>env(rename id)) before NumeratorValid
  DivisorValid Numerator Divisor Fresh Canonical) as [actual [reference [Output [Computed Related]]]].
 exists actual,reference;split;[|split;assumption].
 change (lookup_bindings final (map rename [2])=Returned [FloatingBinding (FloatBits Binary32 actual)]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [2] 32 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.

(** Caller-frame preservation of an arbitrary alpha-renamed private wrapper. *)
Definition software_diva_renamed_wrapper iw rename helper result env branch_final (memory:byte_memory) :=
 bind_execution (lookup_scalar env helper) (fun condition=>
 bind_instruction_results env [result]
 (eval_runtime_if iw [FloatingType Binary32] condition
  (fun current=>bind_execution (lookup_bindings branch_final [rename 2]) (fun values=>Returned(values,current)))
  (fun current=>bind_execution (lookup_bindings env [rename 0]) (fun values=>Returned(values,current))) memory)).
Theorem software_diva_renamed_wrapper_capture : forall iw rename renamed helper result numerator divisor env
 branch_final memory,
 vector_renaming_injective 32 rename ->
 rename_software_instructions rename software_diva_instructions=Some renamed ->
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env (rename 1)=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 exists output reference,software_diva_renamed_wrapper iw rename helper result env branch_final memory=
 Returned(software_bind env result (FloatingBinding (FloatBits Binary32 output)),memory) /\
 fp32_div_approx numerator divisor=Some reference /\ floating_result_equiv Binary32 reference output.
Proof.
 intros iw rename renamed helper result numerator divisor env branch_final memory Injective Rename NumeratorValid
  DivisorValid Numerator Divisor Fresh True ResultFresh Trace.
 destruct (software_diva_every_renamed_trace iw rename renamed numerator divisor env branch_final Injective Rename
  NumeratorValid DivisorValid Numerator Divisor Fresh Trace) as [output [reference [Output [Computed Related]]]].
 exists output,reference;split;[|split;assumption].
 unfold software_diva_renamed_wrapper,lookup_scalar;rewrite True;cbn [bind_execution];rewrite software_true_if.
 rewrite Output;cbn [bind_execution].
 pose proof (proj2 (floating_result_equiv_valid _ _ _ Related)) as OutputValid;apply floating_raw_validb_spec in OutputValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite OutputValid;cbn [andb bind_instruction_results bind_runtime_values bind_execution].
 unfold bind_fresh;rewrite ResultFresh;reflexivity.
Qed.
Theorem software_diva_renamed_wrapper_frame : forall iw rename renamed helper result numerator divisor env
 branch_final memory final after,
 vector_renaming_injective 32 rename ->
 rename_software_instructions rename software_diva_instructions=Some renamed ->
 floating_raw_valid Binary32 numerator -> floating_raw_valid Binary32 divisor ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 numerator)) ->
 env (rename 1)=Some (FloatingBinding (FloatBits Binary32 divisor)) ->
 (forall id,(2<=id<32)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 software_diva_renamed_wrapper iw rename helper result env branch_final memory=Returned(final,after) ->
 after=memory /\ forall id,id<>result -> final id=env id.
Proof.
 intros iw rename renamed helper result numerator divisor env branch_final memory final after Injective Rename
  NumeratorValid DivisorValid Numerator Divisor Fresh True ResultFresh Trace Executed.
 destruct (software_diva_renamed_wrapper_capture iw rename renamed helper result numerator divisor env branch_final
  memory Injective Rename NumeratorValid DivisorValid Numerator Divisor Fresh True ResultFresh Trace)
  as [output [reference [Expected _]]].
 rewrite Expected in Executed;injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind;rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.
