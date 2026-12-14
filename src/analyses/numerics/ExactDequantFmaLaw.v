(** Mathematical instantiation of the checked native INT4 dequantization FMA.
    The compiler plan is closed; this theorem reuses the reviewed half-product
    arithmetic law for every checked actual source point. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import correspondence.SourcePointFacts int4.ExactDequantFma
 halfdot.HalfDotFmaExecution numerics.HalfProductFmaLaw.

Theorem checked_native_int4_dequant_fma_exact : forall iw shape path body description cfg limits physical
 env memory selected local final,
 int4_fma_site_checkedb iw shape path body description=true ->
 check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path body env memory selected local final ->
 (exists following,selected=RegionDo (int4_fma_add_definition description) following) /\
 (forall fuel run,eval_instruction_in_context iw cfg (PhysicalContext limits physical) fuel run
    (int4_fma_add_definition description) local final=
   eval_instruction_in_context iw cfg (PhysicalContext limits physical) fuel run
    (half_dot_fma_last (int4_fma_tail description)) local final).
Proof.
 intros;eapply checked_int4_fma_site_exact;try eassumption.
 apply proved_half_dot_fma_operation_law.
Qed.

Theorem native_int4_dequant_fma_function_exact : forall function decoded shape path description cfg limits physical
 env memory selected local final,
 Kcert.Spec.ir.NormalizedDeclarations.decode_normalized_function Index64 function=Some decoded ->
 Kcert.Analyses.int4.NormalizedRawInt4Validation.decoded_raw_int4_shape decoded=Some shape ->
 lookup_int4_fma_plan path(int4_fma_function_plan function)=Some description ->
 check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point Index64 cfg (PhysicalContext limits physical) path
   (Kcert.Spec.ir.NormalizedStructured.decoded_body
     (Kcert.Spec.ir.NormalizedDeclarations.decoded_function_region decoded)) env memory selected local final ->
 (exists following,selected=RegionDo (int4_fma_add_definition description) following) /\
 (forall fuel run,eval_instruction_in_context Index64 cfg (PhysicalContext limits physical) fuel run
    (int4_fma_add_definition description) local final=
   eval_instruction_in_context Index64 cfg (PhysicalContext limits physical) fuel run
    (half_dot_fma_last (int4_fma_tail description)) local final).
Proof.
 intros;eapply checked_native_int4_dequant_fma_exact;try eassumption.
 eapply int4_fma_function_lookup_checked;eassumption.
Qed.
