(** Finite certification checks the actual rewritten body and complete interface. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Analyses Require Import execution.StructuredEquality rewrite.PureRewriteSyntax rewrite.RewriteFactFlow.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle OwnedPureTransport.
From Kcert.Core Require Import OwnedContextualTransport.
Definition certify_owned_contextual_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(next:normalized_module)(rule:pure_rewrite_map)(systems:forall iw,rewrite_fact_system rule iw)
 (check:structured_region->bool)
 (check_sound:forall body iw,check body=true->rewrite_flow_check(systems iw)(rewrite_empty _ _ (systems iw))body=true):
 option(@exact_execution_step target session source checked).
Proof.
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_owned_source_preparation target next(session_selector _ session)shape)as[after|];[|exact None].
 destruct(decoded_kernel_interface_eq_dec
 (owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned))
 (owned_preparation_kernel _ _ _ _ after))as[Interface|Different];[|exact None].
 destruct(structured_region_eq_dec(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _ after)))
 (pure_region rule(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned))))))as[Body|DifferentBody];[|exact None].
 destruct(check(decoded_body(decoded_function_region(owned_preparation_kernel _ _ _ _
 (owned_stage_preparation _ _ _ _ _ _ _ _ owned)))))eqn:Checked;[|exact None].
 refine(Some(@Build_exact_execution_step target session source
 (OwnedExecutionStage original original_selector previous shape owned)next
 (OwnedExecutionStage original original_selector previous shape
 (transport_owned_contextual_stage _ _ _ _ _ _ _ _ owned next after rule systems Interface Body (fun iw=>check_sound _ iw Checked)))_ _)).
 - exact(owned_pure_parameters _ _ _ _ _ _ _ _ owned next after Interface).
 - exact(transport_owned_contextual_outcome _ _ _ _ _ _ _ _ owned next after rule systems Interface Body (fun iw=>check_sound _ iw Checked)).
Defined.
