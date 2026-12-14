(** * Pipeline-level logged anchor + pointwise tail refinement (M3, rank 3).
    Connects a [logged_anchor] over a [source_pipeline_component] [cA] with
    a fused consumer [cB]/[cF] verified by [same_index_prune_fusable]:
    1. Source: [cF] writes [tail_word i (la_chain argsA entries i)] at every
       active output [U[i]] (outside the dropped intermediate [T]).
    2. Machine: publishing [cA]'s unchanged anchor log through [tail_word]
       finishes on every maximal run and publishes [tail_word i w] with
       [la_related i (la_chain i) w]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref MemoryEquivalence FiniteMemory OrderedTileGemm.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueWord GemmLoggedTail.
From Kcert.Analyses.warpfold Require Import WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Analyses.epilogue Require Import LoggedAnchorTail.
From Kcert.Framework Require Import SourceInputContract SourcePipeline SourcePipelineFusion SourcePipelineNestFusion SourcePipelinePruneFusion.
Import ListNotations.

Record logged_anchor (target : baseline_target) (cA : source_pipeline_component target)
    (State Action : Type) := {
  la_outputs : list runtime_binding -> list allocation_entry -> nat;
  la_chain   : list runtime_binding -> list allocation_entry -> nat -> Z;
  la_related : list runtime_binding -> list allocation_entry -> nat -> Z -> Z -> Prop;
  la_spec    : forall argsA entries,
    pipeline_component_callers target cA argsA entries ->
    logged_anchor_spec State Action;
  la_spec_outputs : forall argsA entries H,
    las_outputs _ _ (la_spec argsA entries H) = la_outputs argsA entries;
  la_spec_source : forall argsA entries H,
    las_source _ _ (la_spec argsA entries H) = la_chain argsA entries;
  la_spec_related : forall argsA entries H,
    las_related _ _ (la_spec argsA entries H) = la_related argsA entries;
  la_source  : forall argsA entries finalA,
    pipeline_component_callers target cA argsA entries ->
    pipeline_component_outcome target false cA argsA entries finalA ->
    exists output_view allocation,
      listed_memory entries (view_allocation output_view) = Some allocation /\
      byte_memory_equiv finalA
        (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
          (warp_fold_reference_cells
            (fun i => encode_integer (config_byte_order (source_contract_memory target)) Store32
                        (la_chain argsA entries i))
            (seq 0 (la_outputs argsA entries))
            (allocation_cells allocation)));
}.

Theorem logged_anchor_pipeline_tail_refinement :
  forall target (cA cB cF : source_pipeline_component target) State Action
         (anchor : logged_anchor target cA State Action)
         seps pos values entries argsA argsB argsF memoryF
         (tail_word : nat -> Z -> Z)
         (CallerA : pipeline_component_callers target cA argsA entries),
    same_index_prune_fusable target cA cB cF seps false false = Some pos ->
    Forall (argument_separation values) seps ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    let spec := la_spec _ _ _ _ anchor argsA entries CallerA in
    (exists memory view,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      argument_view argsA pos = Some view /\
      byte_memory_equiv_outside (view_allocation view) memory memoryF) /\
    (exists actions state, las_run _ _ spec actions state /\ las_finished _ _ spec state) /\
    (forall actions state,
      las_run _ _ spec actions state ->
      (forall a next, ~ las_step _ _ spec a state next) ->
      las_finished _ _ spec state /\
      let published := ge_publish_log tail_word (las_log _ _ spec state) in
      NoDup (map fst published) /\
      (forall i w, In (i, w) published -> (i < la_outputs _ _ _ _ anchor argsA entries)%nat) /\
      forall i, (i < la_outputs _ _ _ _ anchor argsA entries)%nat ->
        exists w, gt_log_word (las_log _ _ spec state) i = Some w /\
          la_related _ _ _ _ anchor argsA entries i (la_chain _ _ _ _ anchor argsA entries i) w /\
          gt_log_word published i = Some (tail_word i w)).
Proof.
  intros target cA cB cF State Action anchor seps pos values entries argsA argsB argsF memoryF
    tail_word CallerA Fusable Hseps Args ArgsF Callers CallerF OutF spec.
  split.
  - exact (same_index_prune_fusion_refines target cA cB cF seps false false pos
      values entries argsA argsB argsF memoryF Fusable Hseps Args ArgsF Callers CallerF OutF).
  - destruct (logged_anchor_publish_refinement State Action spec tail_word) as [Hex Hmax].
    split; [exact Hex|intros actions state Hrun Hstop].
    destruct (Hmax actions state Hrun Hstop) as [Hfin [Hnd [Hbnd Hout]]].
    unfold spec in *.
    rewrite (la_spec_outputs _ _ _ _ anchor argsA entries CallerA) in Hbnd, Hout.
    rewrite (la_spec_source _ _ _ _ anchor argsA entries CallerA) in Hout.
    rewrite (la_spec_related _ _ _ _ anchor argsA entries CallerA) in Hout.
    repeat split; assumption.
Qed.
