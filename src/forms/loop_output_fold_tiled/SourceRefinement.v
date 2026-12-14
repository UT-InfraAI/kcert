(** * Rectangular source refinement under every admitted complete schedule.
    A canonical actual execution matches the serial source memory. Shared
    collective confluence extends this result to all complete executions. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import MemoryEquivalence FiniteMemory LaunchContext Interleaving Barrier Trace Invocation SerialInvocation NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass CollectiveSourceRefinement.
From Kcert.Forms.loop_output_fold_tiled Require Import Preparation Initialization Admission.
Import ListNotations.
Theorem prepared_tiled_output_fold_refines : forall target source selector schema checked parameters
    (prepared:tiled_output_fold_preparation target source selector schema checked parameters),
  source_stage_refines _ _ _ _ _ (SerialSourceStage checked)
    (LaunchedSourceStage (prepared_tiled_output_fold_admitted _ _ _ _ _ _ prepared)).
Proof.
  intros target source selector schema checked parameters prepared.
  apply complete_collective_stage_refines.
  - exact (tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared).
  - intros values entries arguments fuel reference invocation Hi Hglobals Earguments Eeval Ep.
    assert (Hcontext:check_execution_context (source_contract_index target)
      (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)=Returned tt).
    { destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
        as [_ [_ [_ [_ [_ [_ [_ [_ [Hlaunch Hrest]]]]]]]]].
      apply serial_execution_context_checked;exact Hlaunch. }
    destruct (prepared_tiled_output_fold_canonical_refinement _ _ _ _ _ _ prepared values entries invocation arguments _ fuel reference
      Hi Hglobals Ep Earguments Hcontext Eeval) as [schedule [events [final [Erun [Hfinished Ememory]]]]].
    exists schedule,final,events;split;[exact Erun|];split;[exact Hfinished|].
    change (byte_memory_equiv (caller_result (serial_input values entries) reference)
      (caller_result (serial_input values entries) (collective_memory final))).
    rewrite Ememory;apply byte_memory_equiv_refl.
Qed.
