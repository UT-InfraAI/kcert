(** * Caller-frame preservation for an arbitrary alpha-renamed exp wrapper.
    [branch_final] belongs to the executed private branch. Its locals never
    replace the captured caller environment; only [result] escapes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingExpGuarded RuntimeBinding RuntimeTypes
 RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.software Require Import SoftwareRegionSteps SoftwareChoiceExecution SoftwareChoiceRenaming FP32ExpExpansion.
From Kcert.Analyses.numerics Require Import SoftwareExpNativeCoupling.
Import ListNotations.
Definition software_exp_renamed_wrapper iw rename helper result env branch_final (memory:byte_memory) :=
 bind_execution (lookup_scalar env helper) (fun condition=>
 bind_instruction_results env [result]
 (eval_runtime_if iw [FloatingType Binary32] condition
  (fun current=>bind_execution (lookup_bindings branch_final [rename 1]) (fun values=>Returned(values,current)))
  (fun current=>bind_execution (lookup_bindings env [rename 0]) (fun values=>Returned(values,current))) memory)).
Theorem software_exp_renamed_wrapper_capture : forall iw rename renamed helper result raw env branch_final memory,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_exp_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 exists output,software_exp_renamed_wrapper iw rename helper result env branch_final memory=
 Returned(software_bind env result (FloatingBinding (FloatBits Binary32 output)),memory) /\
 fp32_exp_guarded raw=Some output.
Proof.
 intros iw rename renamed helper result raw env branch_final memory Injective Rename Valid Input Fresh True ResultFresh Trace.
 destruct (software_exp_every_renamed_trace_guarded iw rename renamed raw env branch_final Injective Rename Valid Input Fresh Trace)
  as [output [Output Computed]].
 exists output;split;[|exact Computed].
 unfold software_exp_renamed_wrapper,lookup_scalar;rewrite True;cbn [bind_execution];rewrite software_true_if.
 rewrite Output;cbn [bind_execution].
 pose proof (fp32_exp_guarded_valid _ _ Computed) as OutputValid;apply floating_raw_validb_spec in OutputValid.
 cbn [check_runtime_region_result check_typed_region_result runtime_arguments_check runtime_binding_check
  floating_value_format floating_value_validb floating_format_eqb bind_execution andb].
 rewrite OutputValid;cbn [andb bind_instruction_results bind_runtime_values bind_execution].
 unfold bind_fresh;rewrite ResultFresh;reflexivity.
Qed.
Theorem software_exp_renamed_wrapper_frame : forall iw rename renamed helper result raw env branch_final memory final after,
 vector_renaming_injective 56 rename ->
 rename_software_instructions rename software_exp_instructions=Some renamed ->
 floating_raw_valid Binary32 raw ->
 env (rename 0)=Some (FloatingBinding (FloatBits Binary32 raw)) ->
 (forall id,(1<=id<56)%nat -> env(rename id)=None) ->
 env helper=Some (ScalarBinding (Bits (Integer W1) 1%Z)) -> env result=None ->
 software_permitted_sequence iw renamed env branch_final ->
 software_exp_renamed_wrapper iw rename helper result env branch_final memory=Returned(final,after) ->
 after=memory /\ forall id,id<>result -> final id=env id.
Proof.
 intros iw rename renamed helper result raw env branch_final memory final after Injective Rename Valid Input Fresh True ResultFresh Trace Executed.
 destruct (software_exp_renamed_wrapper_capture iw rename renamed helper result raw env branch_final memory
  Injective Rename Valid Input Fresh True ResultFresh Trace) as [output [Expected _]].
 rewrite Expected in Executed;injection Executed as <- <-;split;[reflexivity|].
 intros id Different;unfold software_bind;rewrite (proj2 (Nat.eqb_neq _ _) Different);reflexivity.
Qed.
