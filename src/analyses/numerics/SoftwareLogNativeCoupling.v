(** * Source-bound logarithm expansions under existing native choices.
    Every permitted trace of the actual decoded graphs, including arbitrary
    alpha-renaming, returns exactly the declared [fp32-log-approx/v1] or
    [fp32-log1p-approx/v1] result. No log or approximate device instruction
    is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingResult FloatingOps
 FloatingSoftware FloatingScalarChoices FloatingChoicePatch FloatingApproxSoftware FloatingLogSoftware RuntimeBinding
 RuntimeTypes RuntimeStructured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Spec.target Require Import Floating.
From Kcert.Spec.problem Require Import SoftwareArithmeticContract.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingLogAccuracy FloatingSoftwareContract.
From Kcert.Analyses.software Require Import FloatingNativeChoices SoftwareRegionSteps SoftwareChoiceExecution
 SoftwareChoiceRealization SoftwareChoiceRenaming FP32LogExpansion.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.base Require Import BoundedEnvironment.
Import ListNotations.
Theorem software_loga_choice_capture_exact : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_loga_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ fp32_log_approx raw=Some result.
Proof.
 intros choices iw raw env Valid Input Fresh.
 destruct (software_loga_choice_capture_execution choices iw raw env Valid Input Fresh) as [result [Executed Graph]].
 exists result;split;[exact Executed|].
 unfold fp32_log_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid),Graph.
 rewrite (fp32_log_approx_choice_exact choices raw Valid);reflexivity.
Qed.
Theorem software_loga_choice_capture_scalar_contract : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_loga_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32LogApproxV1) raw result.
Proof.
 intros choices iw raw env Valid Finite Input Fresh.
 destruct (software_loga_choice_capture_exact choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 exists result;split;[exact Executed|].
 eapply (declared_software_scalar_contract_sound SoftwareFP32LogApproxV1);[exact Valid|exact Finite|exact Computed].
Qed.
Theorem software_loga_existing_native_refinement : forall capabilities binary fma
 (SupportedBinary:forall code,floating_operation_supported capabilities (FloatBinary Binary32 NearestEven code)=true)
 (SupportedFMA:floating_operation_supported capabilities (FloatFMA Binary32 NearestEven)=true)
 (Native:forall site,floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site))
 iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 exists result,software_choice_results
 (fp32_choices_from_native capabilities binary fma SupportedBinary SupportedFMA Native)
 iw software_loga_instructions [1] env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log_approx raw=Some result.
Proof. intros;apply software_loga_choice_capture_exact;assumption. Qed.
Theorem software_loga_every_permitted_trace : forall iw raw env final,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env id=None) ->
 software_permitted_sequence iw software_loga_instructions env final ->
 exists result,lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log_approx raw=Some result.
Proof.
 intros iw raw env final Valid Input Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_loga_instructions env final Trace
  software_loga_instructions_realizable software_loga_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 destruct (software_loga_choice_capture_exact choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists result;auto.
Qed.
Theorem software_loga_every_renamed_trace : forall iw rename renamed raw env final,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_loga_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists result,lookup_bindings final [rename 1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log_approx raw=Some result.
Proof.
 intros iw rename renamed raw env final Injective Rename Valid Input Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_loga_instructions 56 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_loga_instructions_realizable software_loga_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_loga_every_permitted_trace iw raw (fun id=>env(rename id)) before Valid Input Fresh Canonical)
 as [result [Output Computed]].
 exists result;split;[|exact Computed].
 change (lookup_bindings final (map rename [1])=Returned [FloatingBinding (FloatBits Binary32 result)]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [1] 56 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.

(** Caller-frame preservation of an arbitrary alpha-renamed private wrapper. *)
Definition software_loga_renamed_wrapper iw rename helper result env branch_final (memory:byte_memory) :=
 bind_execution (lookup_scalar env helper) (fun condition=>
 bind_instruction_results env [result]
 (eval_runtime_if iw [FloatingType Binary32] condition
  (fun current=>bind_execution (lookup_bindings branch_final [rename 1]) (fun values=>Returned(values,current)))
  (fun current=>bind_execution (lookup_bindings env [rename 0]) (fun values=>Returned(values,current))) memory)).
Theorem software_loga_renamed_wrapper_capture : forall iw rename renamed helper result raw env branch_final memory,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_loga_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 exists output,software_loga_renamed_wrapper iw rename helper result env branch_final memory=
 Returned(software_bind env result (FloatingBinding (FloatBits Binary32 output)),memory) /\
 fp32_log_approx raw=Some output.
Proof.
 intros iw rename renamed helper result raw env branch_final memory Injective Rename Valid Input Fresh True ResultFresh Trace.
 destruct (software_loga_every_renamed_trace iw rename renamed raw env branch_final Injective Rename Valid Input Fresh Trace)
  as [output [Output Computed]].
 exists output;split;[|exact Computed].
 unfold software_loga_renamed_wrapper,lookup_scalar;rewrite True;cbn [bind_execution];rewrite software_true_if.
 rewrite Output;cbn [bind_execution].
 pose proof (fp32_log_approx_valid _ _ Computed) as OutputValid;apply floating_raw_validb_spec in OutputValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite OutputValid;cbn [andb bind_instruction_results bind_runtime_values bind_execution].
 unfold bind_fresh;rewrite ResultFresh;reflexivity.
Qed.
Theorem software_loga_renamed_wrapper_frame : forall iw rename renamed helper result raw env branch_final memory final after,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_loga_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 software_loga_renamed_wrapper iw rename helper result env branch_final memory=Returned(final,after) ->
 after=memory /\ forall id,id<>result -> final id=env id.
Proof.
 intros iw rename renamed helper result raw env branch_final memory final after Injective Rename Valid Input Fresh True ResultFresh Trace Executed.
 destruct (software_loga_renamed_wrapper_capture iw rename renamed helper result raw env branch_final memory
  Injective Rename Valid Input Fresh True ResultFresh Trace) as [output [Expected _]].
 rewrite Expected in Executed;injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind;rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.

Theorem software_log1pa_choice_capture_exact : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_log1pa_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\ fp32_log1p_approx raw=Some result.
Proof.
 intros choices iw raw env Valid Input Fresh.
 destruct (software_log1pa_choice_capture_execution choices iw raw env Valid Input Fresh) as [result [Executed Graph]].
 exists result;split;[exact Executed|].
 unfold fp32_log1p_approx;rewrite (proj2 (floating_raw_validb_spec _ _) Valid),Graph.
 rewrite (fp32_log1p_approx_choice_exact choices raw Valid);reflexivity.
Qed.
Theorem software_log1pa_choice_capture_scalar_contract : forall choices iw raw env,
 floating_raw_valid Binary32 raw ->
 reference_finite Binary32 (reference_from_bits Binary32 raw)=true ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 exists result,software_choice_results choices iw software_log1pa_instructions [1] env=
 Returned [FloatingBinding (FloatBits Binary32 result)] /\
 software_scalar_contract_bound (declared_software_scalar_contract SoftwareFP32Log1pApproxV1) raw result.
Proof.
 intros choices iw raw env Valid Finite Input Fresh.
 destruct (software_log1pa_choice_capture_exact choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 exists result;split;[exact Executed|].
 eapply (declared_software_scalar_contract_sound SoftwareFP32Log1pApproxV1);[exact Valid|exact Finite|exact Computed].
Qed.
Theorem software_log1pa_existing_native_refinement : forall capabilities binary fma
 (SupportedBinary:forall code,floating_operation_supported capabilities (FloatBinary Binary32 NearestEven code)=true)
 (SupportedFMA:floating_operation_supported capabilities (FloatFMA Binary32 NearestEven)=true)
 (Native:forall site,floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site))
 iw raw env,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 exists result,software_choice_results
 (fp32_choices_from_native capabilities binary fma SupportedBinary SupportedFMA Native)
 iw software_log1pa_instructions [1] env=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log1p_approx raw=Some result.
Proof. intros;apply software_log1pa_choice_capture_exact;assumption. Qed.
Theorem software_log1pa_every_permitted_trace : forall iw raw env final,
 floating_raw_valid Binary32 raw ->
 env 0=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env id=None) ->
 software_permitted_sequence iw software_log1pa_instructions env final ->
 exists result,lookup_bindings final [1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log1p_approx raw=Some result.
Proof.
 intros iw raw env final Valid Input Fresh Trace.
 destruct (software_permitted_sequence_realize iw software_log1pa_instructions env final Trace
  software_log1pa_instructions_realizable software_log1pa_instruction_sites_unique fp32_reference_choices)
  as [choices [Actual _]].
 destruct (software_log1pa_choice_capture_exact choices iw raw env Valid Input Fresh) as [result [Executed Computed]].
 unfold software_choice_results in Executed;rewrite Actual in Executed;cbn [bind_execution] in Executed.
 exists result;auto.
Qed.
Theorem software_log1pa_every_renamed_trace : forall iw rename renamed raw env final,
 vector_renaming_injective 59 rename ->
 rename_software_instructions rename software_log1pa_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env (rename id)=None) ->
 software_permitted_sequence iw renamed env final ->
 exists result,lookup_bindings final [rename 1]=Returned [FloatingBinding (FloatBits Binary32 result)] /\
 fp32_log1p_approx raw=Some result.
Proof.
 intros iw rename renamed raw env final Injective Rename Valid Input Fresh Trace.
 destruct (software_permitted_sequence_inverse_rename software_log1pa_instructions 59 rename iw renamed
  (fun id=>env(rename id)) env final Injective ltac:(intros id Range;reflexivity)
  software_log1pa_instructions_realizable software_log1pa_instruction_ids_bounded Rename Trace)
 as [before [Canonical Agreement]].
 destruct (software_log1pa_every_permitted_trace iw raw (fun id=>env(rename id)) before Valid Input Fresh Canonical)
 as [result [Output Computed]].
 exists result;split;[|exact Computed].
 change (lookup_bindings final (map rename [1])=Returned [FloatingBinding (FloatBits Binary32 result)]).
 rewrite vector_lookup_bindings_renamed.
 rewrite <-(bounded_lookup_bindings [1] 59 before (fun id=>final(rename id)) Agreement ltac:(repeat constructor;lia)).
 assumption.
Qed.

(** Caller-frame preservation of an arbitrary alpha-renamed private wrapper. *)
Definition software_log1pa_renamed_wrapper iw rename helper result env branch_final (memory:byte_memory) :=
 bind_execution (lookup_scalar env helper) (fun condition=>
 bind_instruction_results env [result]
 (eval_runtime_if iw [FloatingType Binary32] condition
  (fun current=>bind_execution (lookup_bindings branch_final [rename 1]) (fun values=>Returned(values,current)))
  (fun current=>bind_execution (lookup_bindings env [rename 0]) (fun values=>Returned(values,current))) memory)).
Theorem software_log1pa_renamed_wrapper_capture : forall iw rename renamed helper result raw env branch_final memory,
 vector_renaming_injective 59 rename ->
 rename_software_instructions rename software_log1pa_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 exists output,software_log1pa_renamed_wrapper iw rename helper result env branch_final memory=
 Returned(software_bind env result (FloatingBinding (FloatBits Binary32 output)),memory) /\
 fp32_log1p_approx raw=Some output.
Proof.
 intros iw rename renamed helper result raw env branch_final memory Injective Rename Valid Input Fresh True ResultFresh Trace.
 destruct (software_log1pa_every_renamed_trace iw rename renamed raw env branch_final Injective Rename Valid Input Fresh Trace)
  as [output [Output Computed]].
 exists output;split;[|exact Computed].
 unfold software_log1pa_renamed_wrapper,lookup_scalar;rewrite True;cbn [bind_execution];rewrite software_true_if.
 rewrite Output;cbn [bind_execution].
 pose proof (fp32_log1p_approx_valid _ _ Computed) as OutputValid;apply floating_raw_validb_spec in OutputValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite OutputValid;cbn [andb bind_instruction_results bind_runtime_values bind_execution].
 unfold bind_fresh;rewrite ResultFresh;reflexivity.
Qed.
Theorem software_log1pa_renamed_wrapper_frame : forall iw rename renamed helper result raw env branch_final memory final after,
 vector_renaming_injective 59 rename ->
 rename_software_instructions rename software_log1pa_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<59)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 software_log1pa_renamed_wrapper iw rename helper result env branch_final memory=Returned(final,after) ->
 after=memory /\ forall id,id<>result -> final id=env id.
Proof.
 intros iw rename renamed helper result raw env branch_final memory final after Injective Rename Valid Input Fresh True ResultFresh Trace Executed.
 destruct (software_log1pa_renamed_wrapper_capture iw rename renamed helper result raw env branch_final memory
  Injective Rename Valid Input Fresh True ResultFresh Trace) as [output [Expected _]].
 rewrite Expected in Executed;injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind;rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.
