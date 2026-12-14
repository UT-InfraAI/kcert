(** * Numerical refinement of the reassociated candidate.
    The candidate is accepted only when its decoded body has the candidate
    shape over the immutable original and the kernel certificate checks every
    static fact of the simulation. Then every candidate outcome is within the
    selected per-output limit of an original outcome. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import NormalizedDeclarations NormalizedStructured.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy SourceNumericalContext
  OwnedStageRepresentation NumericalExecutionPass GuardedFP16ExecutionAssembly.
From Kcert.Forms.reassociate_fma_carries Require Import CandidateSyntax Initialization KernelCertificate FmaRefinement KernelRelation.

(** Captures of each lane: tile copy, block group and nibble shift. *)
Definition reassociate_fma_captures:nat:=3.
Definition certify_reassociated_fma_refinement target (session:source_session target) bound policy
  (initialized:compiled_fma_initialization target session bound policy) (lanes:nat) next
  (after:checked_serial_source target next (session_selector _ session) (session_schema _ session))
  (Parameters:checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session))=checked_parameters _ _ _ _ (SerialSourceStage after))
  : option (numerical_execution_refines (source_context_premise (initialized_fma_context initialized))
    (source_context_order (initialized_fma_context initialized))
    (source_context_slots (initialized_fma_context initialized)) (original_selected_limit_budget (initialized_fma_context initialized))
    _ _ _ _ _ (ExistingExecutionStage (SerialSourceStage (session_admission _ session))) (ExistingExecutionStage (SerialSourceStage after))).
Proof.
  destruct (describe_fma_candidate (fma_initialized_shape initialized) reassociate_fma_captures
    (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ after))))) as [candidate|] eqn:Described;
    [|exact None].
  destruct (certify_fma_kernel (source_contract_index target)
    (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (fma_initialized_premises initialized)
    (contract_separations (session_schema _ session)) (fma_initialized_shape initialized) candidate) as [certificate|];[|exact None].
  exact (Some (reassociated_fma_refines target session bound policy initialized next after Parameters
    (certified_kernel_relation target session bound policy initialized next after candidate reassociate_fma_captures Described certificate))).
Defined.
