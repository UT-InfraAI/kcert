(** * Complete source-stage refinement through one checked scalar reference.
    Both launches execute in the existing machine under the original contract.
    Candidate confluence lifts the actual correspondence to every completed schedule. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext Interleaving Barrier Trace Progress
  NormalizedInvocation Invocation SourceInitialization MemoryEquivalence.
From Kcert.Spec.problem Require Import InputContract BaselineSource SourceRefinement.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass CollectiveSourceRefinement.
From Kcert.Forms.loop_parallelize Require Import Rewrite.
From Kcert.Forms.loop_vectorize Require Import Description Preparation Reference RuntimeFacts ReferenceRuntime Admission Execution OriginalExecution.
Import ListNotations.

Theorem prepared_vector_common_reference : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  collective_common_reference_correspondence _ _ _ _ _ checked
    (LaunchedSourceStage (prepared_vector_admitted _ _ _ _ _ _ prepared)).
Proof.
  intros target source selector schema checked parameters prepared input original candidate Hi Eoriginal Ecandidate.
  destruct Hi as [values [entries [Einput [Hinput Hglobals]]]];subst input.
  set (grid:=dim_x (launch_grid (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))).
  set (block:=dim_x (launch_block (source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)))).
  assert (Eshape:source_plan_shape (vector_prepared_plan _ _ _ _ _ _ prepared)=parallel_shape grid block)
    by (exact (proj1 (vector_one_dimensional_shape_exact _ (vector_shape_checked _ _ _ _ _ _ prepared)))).
  destruct (prepared_vector_reference_runtime _ _ _ _ _ _ prepared grid block values entries Eshape Hinput Hglobals)
    as [arguments [context [first [count [body_fuel [reference_memory [Earguments [Hreference [Efirst [Bcount [Hcount
      [Hstride [Hlast [Ereference Eloop]]]]]]]]]]]]]].
  destruct (prepared_vector_original_complete_run _ _ _ _ _ _ prepared grid block values entries arguments original
    (PhysicalContext (baseline_launch (selected_contract target)) context) reference_memory
    Eshape Hinput Hglobals Earguments Eoriginal Hreference Ereference)
    as [first_schedule [first_events [first_final [Efirst_run [Hfirst Ememory]]]]].
  destruct (prepared_vector_complete_run _ _ _ _ _ _ prepared grid block values entries arguments candidate
    (PhysicalContext (baseline_launch (selected_contract target)) context) first count body_fuel reference_memory
    Eshape Hinput Hglobals Earguments Ecandidate Hreference Efirst Bcount Hcount Hstride Hlast Eloop)
    as [second_schedule [second_events [second_final [Esecond_run [Hsecond Hequivalent]]]]].
  exists first_schedule,first_final,first_events,second_schedule,second_final,second_events,
    (caller_result (serial_input values entries) reference_memory).
  split;[exact Efirst_run|];split;[exact Hfirst|];split;[exact Esecond_run|];split;[exact Hsecond|];split.
  - change (byte_memory_equiv (caller_result (serial_input values entries) reference_memory)
      (caller_result (serial_input values entries) (collective_memory first_final))).
    rewrite Ememory;apply byte_memory_equiv_refl.
  - change (byte_memory_equiv (caller_result (serial_input values entries) reference_memory)
      (caller_result (serial_input values entries) (collective_memory second_final))).
    apply caller_result_equiv;exact Hequivalent.
Qed.

Theorem prepared_vector_refines : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  source_stage_refines _ _ _ _ _ checked (LaunchedSourceStage (prepared_vector_admitted _ _ _ _ _ _ prepared)).
Proof.
  intros target source selector schema checked parameters prepared.
  apply complete_collective_stages_refine.
  - exact (vector_parameters_equal _ _ _ _ _ _ prepared).
  - apply prepared_vector_common_reference.
Qed.
