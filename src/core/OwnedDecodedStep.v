(** Finite exact rewrite certification for decoded-identical owned execution. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle OwnedDecodedTransport.
Definition certify_owned_decoded_step target(session:source_session target)source
 (checked:checked_execution_stage target source(session_selector _ session)(session_schema _ session))(next:normalized_module):
 option(@exact_execution_step target session source checked).
Proof.
 destruct checked as[previous|original original_selector previous shape owned];[exact None|].
 destruct(certify_owned_source_preparation target next(session_selector _ session)shape)as[after|];[|exact None].
 destruct(decoded_kernel_runtime_eq_dec
 (owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned))
 (owned_preparation_kernel _ _ _ _ after))as[Equal|Different];[|exact None].
 refine(Some(@Build_exact_execution_step target session source
 (OwnedExecutionStage original original_selector previous shape owned)next
 (OwnedExecutionStage original original_selector previous shape
 (transport_owned_decoded_stage _ _ _ _ _ _ _ _ owned next after Equal))_ _)).
 - exact(owned_decoded_parameters _ _ _ _ _ _ _ _ owned next after Equal).
 - exact(transport_owned_decoded_outcome _ _ _ _ _ _ _ _ owned next after Equal).
Defined.
Theorem owned_decoded_step_refuses_legacy:forall target session source previous next,
 certify_owned_decoded_step target session source(ExistingExecutionStage previous)next=None.
Proof. reflexivity. Qed.
