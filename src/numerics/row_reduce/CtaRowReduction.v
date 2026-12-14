(** The audited statements of [reduction.cta_row_reduce] (#1687).

    The proofs live next to the binder in [core/CtaRowReduce*.v]. *)
From Stdlib Require Import Arith.PeanoNat Lists.List ZArith.ZArith Reals.Reals.
From Kcert.Spec.ir Require Import PipelineProgram.
From Kcert.Spec.numerics Require Import FloatingApproxRounding FloatingExpInput PolicyOperations.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import CtaRowReduceSyntax CtaRowReducePlan CtaRowReduceIndex CtaRowReduceValues CtaRowReduceBounds
  CtaRowReduceSource CtaRowReduceMachine CtaRowReduceAdmission SubgraphRegistry.
Import ListNotations.
Local Open Scope nat_scope.

(** How far the emitted fold order may move one fold of a row. A maximum or a
    minimum keeps its value whenever no term is a NaN. With finite terms the
    result is finite from a finite seed, and from the infinity that never wins
    ([-inf] for a maximum, [+inf] for a minimum) once there is a column. The
    other infinity is the result in both orders. *)
Definition cta_row_fold_close columns warps vector op (seed:Z) (terms:Z->list Z) : Prop :=
  let source:=rr_ordered_fold columns op seed terms in let kernel:=rr_tree_fold columns warps vector op seed terms in
  let finite:=forall column,column<columns->rr_term_finite op (terms (Z.of_nat column)) in
  match op with
  | RrPick predicate value_first value_on_true=>
    (forall column,column<columns->rr_term_ordered (terms (Z.of_nat column)))->
    rr_same_value kernel source /\
    (forall larger,rr_pick_keeps_larger predicate value_first value_on_true=Some larger->
      (seed=rr_infinity (negb larger)->source=seed /\ kernel=seed) /\
      (finite->policy_finite seed \/ (seed=rr_infinity larger /\ 0<columns)->policy_finite source /\ policy_finite kernel))
  | _=>let value:=rr_value op terms in let depth:=rr_tree_depth columns warps vector in
    finite->rr_no_overflow value (Nat.max depth columns) (seq 0 columns)->
    policy_finite source /\ policy_finite kernel /\
    (Rabs (fp32_word_real kernel-fp32_word_real source)<=rr_error value depth (seq 0 columns)+rr_error value columns (seq 0 columns))%R end.

Theorem cta_row_fold_bound : forall columns warps vector op seed terms,0<vector->0<warps->columns mod vector=0->rr_seedb op seed=true->
  match op with RrPick predicate value_first value_on_true=>rr_pick_keeps_larger predicate value_first value_on_true<>None | _=>True end->
  cta_row_fold_close columns warps vector op seed terms.
Proof.
  intros columns warps vector op seed terms V W Whole Seed Pick;unfold cta_row_fold_close;cbv zeta.
  destruct op as [flag| |predicate value_first value_on_true].
  - intros Finite;apply Z.eqb_eq in Seed;subst seed;intros Cap;exact (rr_reassociation_error columns warps vector (RrAdd flag) terms eq_refl V W Whole Finite Cap).
  - intros Finite;apply Z.eqb_eq in Seed;subst seed;intros Cap;exact (rr_reassociation_error columns warps vector RrFma terms eq_refl V W Whole Finite Cap).
  - intros Ordered;destruct (rr_pick_keeps_larger predicate value_first value_on_true) as [larger|] eqn:Larger;[|contradiction].
    destruct (rr_pick_result _ _ _ _ Larger terms columns warps vector seed V W Whole Seed Ordered) as [Same Facts].
    split;[exact Same|intros other Kept;injection Kept as <-;exact Facts].
Qed.

(** An accepted slice: each stage was decoded from its admitted source, the
    kernel leaves the staged source's words in every buffer it does not drop,
    with the emitted fold order in both, and each fold stays within the bound
    of the source order. A buffer that is live outside the slice is written. *)
Theorem cta_row_reduce_refinement : forall target prog scaled slice retained native request plan,
  sg_bind_row_reduce target prog scaled slice retained native request=Some plan->
  let columns:=rrl_columns plan in let tree:=rr_tree_fold columns (rrq_warps request) (rrq_vector request) in
  (exists stages,Forall2 (fun stage decoded=>rr_decode_stage target (Z.of_nat columns) stage=Some decoded) slice stages /\
    forall rows memory buffer index,~In buffer (rr_discarded plan)->
      rr_kernel (Z.of_nat columns) rows tree (rrl_phases plan) memory buffer index=
      rr_staged (Z.of_nat columns) rows tree (map rrg_phase stages) memory buffer index) /\
  (forall op seed terms,rr_seedb op seed=true->
    match op with RrPick predicate value_first value_on_true=>rr_pick_keeps_larger predicate value_first value_on_true<>None | _=>True end->
    cta_row_fold_close columns (rrq_warps request) (rrq_vector request) op seed terms) /\
  (forall buffer,In buffer (rr_discarded plan)->program_subgraph_liveness_check target prog [buffer] retained=true) /\
  (forall buffer,In buffer (rr_outputs (map fst (rrl_phases plan)))->program_subgraph_liveness_check target prog [buffer] retained=false->
    In buffer (rr_written plan)).
Proof.
  intros target prog scaled slice retained native request plan Bound columns tree.
  destruct (sg_bind_row_reduce_sound _ _ _ _ _ _ _ _ Bound) as [Dead [Live _]].
  destruct (rr_bind_sound _ _ _ _ _ _ _ Bound) as [Request [stages Facts]].
  split;[exists stages;split;[exact (rrf_decoded _ _ _ _ _ _ _ Facts)|]|split;[|split]].
  - intros rows memory buffer index Kept;exact (rr_bound_kernel_memory _ _ _ _ _ _ _ _ rows memory buffer index Bound Facts Kept).
  - intros op seed terms Seed Pick;pose proof (rrf_schedule _ _ _ _ _ _ _ Facts) as Schedule;rewrite Request in Schedule.
    destruct (rr_schedule_facts _ _ _ Schedule) as [W [V Whole]];apply cta_row_fold_bound;assumption.
  - intros buffer Member;exact (proj1 (Dead buffer Member)).
  - exact Live.
Qed.

Definition cta_row_reduce_bind_facts := rr_bind_sound.
Definition cta_row_reduce_liveness := sg_bind_row_reduce_sound.
Definition cta_row_reduce_stage_execution := rr_stage_execution.
Definition cta_row_reduce_caller_rows := rr_caller_check_rows.
Definition cta_row_reduce_load_inbounds := rr_load_inbounds.
Definition cta_row_reduce_quad_words := rr_quad_words.
Definition cta_row_reduce_thread_columns := rr_thread_columns_partition.
Definition cta_row_reduce_unrolled_columns := rr_unrolled_columns.
Definition cta_row_reduce_exchanged_root := rr_exchanged_root.
Definition cta_row_reduce_block_folds := rr_block_tree_folds.
Definition cta_row_reduce_tree_error := rr_tree_fold_error.
Definition cta_row_reduce_source_error := rr_ordered_fold_error.
