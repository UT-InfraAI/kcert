(** Rewrites with one checked kernel interface share initialized participant bindings. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import NormalizedInvocation SourceInitialization.
From Kcert.Analyses Require Import execution.AttributedControlInitialization.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceInputContract.
From Kcert.Analyses Require Import correspondence.SourceOwnedScratch.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedPureTransport.
Section Initialization.
Context target original original_selector schema(previous:checked_source_stage target original original_selector schema)
 first selector shape(before:admitted_owned_source_stage target original original_selector schema previous first selector shape)
 second(after:owned_source_preparation target second selector shape).
Let old:=owned_stage_preparation _ _ _ _ _ _ _ _ before.
Hypothesis Interface:decoded_kernel_interface(owned_preparation_kernel _ _ _ _ old)=decoded_kernel_interface(owned_preparation_kernel _ _ _ _ after).
Theorem owned_interface_initial_controls:forall input first_invocation second_invocation,
 owned_stage_prepare _ _ _ _ _ _ _ _ before input=Returned first_invocation->owned_source_prepare _ _ _ _ after input=Returned second_invocation->
 initialized_control_pair(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ old)))
 (decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after)))
 (prepared_initial first_invocation)(prepared_initial second_invocation).
Proof.
 intros input first_invocation second_invocation First Second.
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ First)as[FirstKernel _].
 destruct(owned_source_selected_candidate _ _ _ _ _ _ _ Second)as[SecondKernel _].
 destruct(prepare_source_invocation_origin _ _ _ _ _ First)as[_[_[_[_[FirstInit _]]]]].
 destruct(prepare_source_invocation_origin _ _ _ _ _ Second)as[_[_[_[_[SecondInit _]]]]].
 rewrite FirstKernel in FirstInit;rewrite SecondKernel in SecondInit.
 fold old in FirstInit.
 rewrite <-(owned_pure_inputs _ _ _ _ _ _ _ _ before second after Interface),
 <-(owned_pure_parameters _ _ _ _ _ _ _ _ before second after Interface),
 <-(owned_pure_attributions _ _ _ _ _ _ _ _ before second after Interface)in SecondInit.
 eapply attributed_initial_control_pair;[exact FirstInit|exact SecondInit].
Qed.
End Initialization.
