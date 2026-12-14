(** Finite certification checks the actual rewritten body and complete interface. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import execution.StructuredEquality scheduling.ScheduledControl scheduling.ScheduledPath.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle OwnedPureTransport.
From Kcert.Core Require Import OwnedScheduledTransport.
Definition certify_owned_scheduled_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(next:normalized_module)(load_only:bool)(path:list nat):
 option(@exact_execution_step target session source checked).
Proof.
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_owned_source_preparation target next(session_selector _ session)shape)as[after|];[|exact None].
 destruct(decoded_kernel_interface_eq_dec
 (owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned))
 (owned_preparation_kernel _ _ _ _ after))as[Interface|Different];[|exact None].
 destruct(scheduled_rewrite_path load_only path(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned)))))as[changed|]eqn:Rewrite;[|exact None].
 destruct(structured_region_eq_dec changed(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after))))as[Equal|DifferentBody];[|exact None].
 assert(Body:scheduled_regions(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned))))(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after)))).
 { rewrite <-Equal;eapply scheduled_rewrite_path_sound;exact Rewrite. }
 refine(Some(@Build_exact_execution_step target session source
 (OwnedExecutionStage original original_selector previous shape owned)next
 (OwnedExecutionStage original original_selector previous shape
 (transport_owned_scheduled_stage _ _ _ _ _ _ _ _ owned next after Interface Body))_ _)).
 - exact(owned_pure_parameters _ _ _ _ _ _ _ _ owned next after Interface).
 - exact(transport_owned_scheduled_outcome _ _ _ _ _ _ _ _ owned next after Interface Body).
Defined.
