(** * Existing native instruction contracts instantiate software-graph choices.
    The only premises are the target's ordinary binary/FMA refinement. There is
    no software-exp native instruction and no additional numeric tolerance. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingResult FloatingOps
 RuntimeBinding RuntimeTypes ExecutionOutcome FloatingScalarChoices.
From Kcert.Spec.target Require Import Floating.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
Import ListNotations.
Definition fp32_native_choice_relation
 (binary:nat->floating_compute_binary_operation->Z->Z->Z)
 (fma:nat->Z->Z->Z->Z) site (_:index_width) operation args actual : Prop :=
 match operation,args with
 | FloatBinary Binary32 NearestEven code,
   [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]=>
   actual=FloatingBinding (FloatBits Binary32 (binary site code first second))
 | FloatFMA Binary32 NearestEven,
   [FloatingBinding (FloatBits Binary32 argument);FloatingBinding (FloatBits Binary32 previous);
    FloatingBinding (FloatBits Binary32 coefficient)]=>
   actual=FloatingBinding (FloatBits Binary32 (fma site argument previous coefficient))
 | _,_=>False end.
Theorem fp32_native_binary_choice_coupled : forall capabilities binary fma site operation first second reference,
 (forall code,floating_operation_supported capabilities (FloatBinary Binary32 NearestEven code)=true) ->
 floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site) ->
 floating_raw_valid Binary32 first -> floating_raw_valid Binary32 second ->
 floating_compute_binary Binary32 NearestEven operation first second=Some reference ->
 floating_result_equiv Binary32 reference (binary site operation first second).
Proof.
 intros capabilities binary fma site operation first second reference Supported Native First Second Computed.
 pose proof (eval_floating_binary_bits Index64 Binary32 NearestEven operation first second reference First Second Computed) as Eval.
 assert (Defined:floating_operation_defined Index64 (FloatBinary Binary32 NearestEven operation)
  [FloatingBinding (FloatBits Binary32 first);FloatingBinding (FloatBits Binary32 second)]).
 { exists (FloatingBinding (FloatBits Binary32 reference));split;[exact Eval|exact I]. }
 pose proof (Native Index64 _ _ _ (Supported operation) Defined eq_refl) as [result [Executed Coupled]].
 rewrite Eval in Executed;injection Executed as <-.
 exact (proj2 Coupled).
Qed.
Theorem fp32_native_fma_choice_coupled : forall capabilities binary fma site argument previous coefficient reference,
 floating_operation_supported capabilities (FloatFMA Binary32 NearestEven)=true ->
 floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site) ->
 floating_raw_valid Binary32 argument -> floating_raw_valid Binary32 previous -> floating_raw_valid Binary32 coefficient ->
 floating_compute_fma Binary32 NearestEven argument previous coefficient=Some reference ->
 floating_result_equiv Binary32 reference (fma site argument previous coefficient).
Proof.
 intros capabilities binary fma site argument previous coefficient reference Supported Native Argument Previous Coefficient Computed.
 pose proof (eval_floating_fma_bits Index64 Binary32 NearestEven argument previous coefficient reference
  Argument Previous Coefficient Computed) as Eval.
 assert (Defined:floating_operation_defined Index64 (FloatFMA Binary32 NearestEven)
  [FloatingBinding (FloatBits Binary32 argument);FloatingBinding (FloatBits Binary32 previous);
   FloatingBinding (FloatBits Binary32 coefficient)]).
 { exists (FloatingBinding (FloatBits Binary32 reference));split;[exact Eval|exact I]. }
 pose proof (Native Index64 _ _ _ Supported Defined eq_refl) as [result [Executed Coupled]].
 rewrite Eval in Executed;injection Executed as <-.
 exact (proj2 Coupled).
Qed.
Definition fp32_choices_from_native capabilities binary fma
 (SupportedBinary:forall code,floating_operation_supported capabilities (FloatBinary Binary32 NearestEven code)=true)
 (SupportedFMA:floating_operation_supported capabilities (FloatFMA Binary32 NearestEven)=true)
 (Native:forall site,floating_instruction_refinement capabilities (fp32_native_choice_relation binary fma site))
 : fp32_arithmetic_choices :=
 {| fp32_choice_binary:=binary;fp32_choice_fma:=fma;
    fp32_choice_binary_coupled:=fun site operation first second reference=>
      fp32_native_binary_choice_coupled capabilities binary fma site operation first second reference SupportedBinary (Native site);
    fp32_choice_fma_coupled:=fun site argument previous coefficient reference=>
      fp32_native_fma_choice_coupled capabilities binary fma site argument previous coefficient reference SupportedFMA (Native site)|}.
