(** * Exact steps between admitted owned stages.
    An owned rewrite that keeps the kernel signature and refines the current
    owned stage is an exact execution step, whatever its launch shape. *)
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Framework Require Import SourceLaunch SourceApi OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation
  NumericalExecutionHandle.

Definition owned_rewrite_exact_step target(session:source_session target)original original_selector previous source shape
  (owned:admitted_owned_source_stage target original original_selector(session_schema _ session)previous source(session_selector _ session)shape)
  next next_shape
  (stage:admitted_owned_source_stage target original original_selector(session_schema _ session)previous next(session_selector _ session)next_shape)
  (Signature:decoded_function_parameters(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ stage))=
    decoded_function_parameters(owned_preparation_kernel _ _ _ _(owned_stage_preparation _ _ _ _ _ _ _ _ owned)))
  (Refines:forall input memory,owned_stage_callers _ _ _ _ _ _ _ _ owned input->
    owned_stage_outcome _ _ _ _ _ _ _ _ stage input memory->owned_stage_outcome _ _ _ _ _ _ _ _ owned input memory)
  :@exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned).
Proof.
  refine(@Build_exact_execution_step target session source(OwnedExecutionStage original original_selector previous shape owned)
    next(OwnedExecutionStage original original_selector previous next_shape stage)_ _).
  - symmetry;exact Signature.
  - exact Refines.
Defined.
