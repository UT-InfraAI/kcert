(** Bind the member decoder to the exact prepared MLIR source. This preparation
    step checks finite syntax. Pass admission uses the shared launch proofs. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Spec.machine Require Import NormalizedInvocation.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Analyses Require Import fusion.FusedSourceDecode.
From Kcert.Framework Require Import OwnedSourcePreparation.
From Kcert.Framework Require Import CoarsenedOwnedPreparation.
Section Decode.
Variable target:baseline_target.
Variable source:normalized_module.
Variable selector:kernel_selector.
Variable shape:launch_shape.
Variable before:owned_source_preparation target source selector shape.
Let kernel:=owned_preparation_kernel _ _ _ _ before.
Let body:=decoded_body(decoded_function_region kernel).
Record checked_owned_fusion_source := {
 ofs_function:normalized_function;
 ofs_single_function:coarsened_single_function source=Some ofs_function;
 ofs_phase:checked_fusion_source_phase(normalized_rewrite_fresh_base ofs_function)body
}.
Definition certify_owned_fusion_source:option checked_owned_fusion_source.
Proof.
 destruct(coarsened_single_function source)as[function|]eqn:Function;[|exact None].
 destruct(certify_fusion_source_phase(normalized_rewrite_fresh_base function)body)as[Phase|];[|exact None].
 exact(Some{|ofs_function:=function;ofs_single_function:=Function;ofs_phase:=Phase|}).
Defined.
Theorem owned_fusion_decode_exact:forall checked:checked_owned_fusion_source,
 body=fusion_phase_source_region(checked_fusion_phase _ _(ofs_phase checked)).
Proof. intros;exact(checked_fusion_phase_exact _ _(ofs_phase checked)). Qed.
End Decode.
