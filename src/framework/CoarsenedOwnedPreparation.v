(** Check a normalized participant-coarsening proposal against its exact runtime
    phase construction. Preparation checks syntax, resources, and interface.
    Collective admission is a separate required producer. *)
From Kcert.Analyses.base Require Import Deciders.
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import Interleaving StaticAttributions NormalizedInvocation.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.NormalizedSourceRewrite coarsen.CoarsenedLaunch coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseDecode coarsen.CoarsenedNormalizedRewrite coalesce.CoalescedAttributionLayout.
From Kcert.Framework Require Import SourceInputContract OwnedSourcePreparation.
Import ListNotations.
Definition coarsened_single_function source:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with[function]=>Some function|_=>None end|_=>None end.
Definition coarsened_parameter_eq_dec(first second:nat*runtime_type):{first=second}+{first<>second}.
Proof. kdec. Defined.
Section Preparation.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Variable factor:Z.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let body:=decoded_body(decoded_function_region kernel).
Let limits:=settings_limits(baseline_settings target shape).
Let entries:=map fst(decoded_function_parameters kernel)++map attribution_identity(decoded_function_attributions kernel).
Record checked_coarsened_owned_preparation:={
 cop_launch:checked_coarsened_launch limits factor shape;
 cop_function:normalized_function;
 cop_single_function:coarsened_single_function source=Some cop_function;
 cop_phase:checked_source_coarsened_phase limits factor shape(normalized_rewrite_fresh_base cop_function)entries body;
 cop_source:normalized_module;
 cop_normalized_rewrite:coarsened_normalized_source factor shape source=Some cop_source;
 cop_prepared:owned_source_preparation target cop_source selector(coarsened_launch factor shape);
 cop_signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _ cop_prepared)=decoded_function_parameters kernel;
 cop_attributions:decoded_function_attributions(owned_preparation_kernel _ _ _ _ cop_prepared)=decoded_function_attributions kernel;
 cop_body:decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ cop_prepared))=
 coarsened_phase_program factor shape(normalized_rewrite_fresh_base cop_function)
 (checked_source_phase _ _ _ _ _ _ cop_phase)
}.
Definition certify_coarsened_owned_preparation:option checked_coarsened_owned_preparation.
Proof.
 destruct(certify_coarsened_launch limits factor shape)as[Launch|];[|exact None].
 destruct(coarsened_single_function source)as[function|]eqn:Function;[|exact None].
 destruct(certify_source_coarsened_phase limits factor shape(normalized_rewrite_fresh_base function)entries body)as[Phase|];[|exact None].
 destruct(coarsened_normalized_source factor shape source)as[candidate|]eqn:Normalized;[|exact None].
 destruct(certify_owned_source_preparation target candidate selector(coarsened_launch factor shape))as[Prepared|];[|exact None].
 destruct(list_eq_dec coarsened_parameter_eq_dec
 (decoded_function_parameters(owned_preparation_kernel _ _ _ _ Prepared))(decoded_function_parameters kernel))as[Signature|Different];[|exact None].
 destruct(list_eq_dec coalesced_attribution_eq_dec
 (decoded_function_attributions(owned_preparation_kernel _ _ _ _ Prepared))(decoded_function_attributions kernel))as[Attributions|Different];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ Prepared)))
 (coarsened_phase_program factor shape(normalized_rewrite_fresh_base function)(checked_source_phase _ _ _ _ _ _ Phase)))as[Body|Different];[|exact None].
 exact(Some{|cop_launch:=Launch;cop_function:=function;cop_single_function:=Function;cop_phase:=Phase;
 cop_source:=candidate;cop_normalized_rewrite:=Normalized;cop_prepared:=Prepared;cop_signature:=Signature;
 cop_attributions:=Attributions;cop_body:=Body|}).
Defined.
Theorem coarsened_preparation_original_body:forall(checked:checked_coarsened_owned_preparation),
 body=coarsened_phase_source_region(checked_source_phase _ _ _ _ _ _(cop_phase checked)).
Proof. intros;exact(checked_source_phase_exact _ _ _ _ _ _(cop_phase checked)). Qed.
Theorem coarsened_preparation_runtime_candidate:forall(checked:checked_coarsened_owned_preparation),
 decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _(cop_prepared checked)))=
 coarsened_phase_program factor shape(normalized_rewrite_fresh_base(cop_function checked))
 (checked_source_phase _ _ _ _ _ _(cop_phase checked)).
Proof. intros;exact(cop_body checked). Qed.
End Preparation.
