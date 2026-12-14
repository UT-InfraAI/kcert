(** * Unified SubgraphRegistry verification surface (Layer 6 — Kcert.Core).

    Consolidates all 17+ Hopper multi-stage native binders behind three uniform
    Coq entrypoints ([sg_bind_stable_row], [sg_bind_norm], [sg_bind_contraction_leaf])
    without duplicating any underlying proofs, together with the static AST-level
    scratch-liveness bridge ([program_subgraph_liveness_check],
    [program_subgraph_liveness_sep_check]) into [PipelineProgram] and
    [framework/ProgramSubgraph.v].

    Note on layer discipline: [numerics/registry/OnlineSoftmaxKernel.v] lives in
    Layer 7 ([Kcert.Numerics]), so this Layer-6 module intentionally does not
    import it; [extract/public/subgraphs.ml] (Layer 8) calls its
    [online_softmax_kernel] for [attention.online_softmax] row mode. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding FloatingSoftware PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Framework Require Import SourcePipeline SourcePipelineChain ProgramSession ProgramSubgraph.
From Kcert.Core Require Import
  ProgramCheck
  WgmmaStableRowSource WgmmaStableRowEmission StableRowCompositeEmission
  WgmmaOrderedRowPlan WgmmaSerialRowPipeline WgmmaPooledRowMax
  WgmmaOrderedGroupNorm16 WgmmaOrderedGroupNorm512
  OrderedInstanceNormBinding ColumnBatchNormBinding
  WgmmaStridedReductionFusion WgmmaWidePointwiseFusion WgmmaTmaRnePointwise
  WgmmaDirectRneGemm CompactVolumeBinding CtaRowReduceSyntax CtaRowReducePlan.
Import ListNotations.

(** ** 1. Static AST-level scratch-liveness bridge into [PipelineProgram]. *)

Definition program_subgraph_liveness_check target (prog : pipeline_program)
    (dropped_bufs : list nat) (retained_comps : list (source_pipeline_component target)) : bool :=
  pipeline_program_wfb prog &&
  forallb (buffer_is_internalb prog) dropped_bufs &&
  forallb (component_loads_buffers_disjoint_fromb target prog dropped_bufs) retained_comps.

Theorem program_subgraph_liveness_check_sound : forall target prog dropped_bufs retained_comps,
  program_subgraph_liveness_check target prog dropped_bufs retained_comps = true ->
  pipeline_program_wfb prog = true /\
  (forall b, In b dropped_bufs ->
    exists rb, resolve_buffer (pp_buffers prog) b = Some rb /\ rb_is_internal rb = true) /\
  (forall c, In c retained_comps ->
    component_views_memrefb target c = true /\
    exists reads,
      component_load_pipeline_args target c = Some reads /\
      forall b r, In b dropped_bufs -> In r reads -> buffers_disjointb prog b r = true).
Proof.
  intros target prog dropped_bufs retained_comps H.
  unfold program_subgraph_liveness_check in H.
  repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[Hwf Hint] Hret].
  split; [exact Hwf|split].
  - intros b Hb; rewrite forallb_forall in Hint; specialize (Hint b Hb).
    unfold buffer_is_internalb in Hint.
    destruct (resolve_buffer (pp_buffers prog) b) as [rb|] eqn:Hrb; [|discriminate].
    exists rb; split; [reflexivity|exact Hint].
  - intros c Hc; rewrite forallb_forall in Hret; specialize (Hret c Hc).
    unfold component_loads_buffers_disjoint_fromb in Hret.
    apply Bool.andb_true_iff in Hret as [Hmem Hreads].
    destruct (component_load_pipeline_args target c) as [reads|] eqn:Er; [|discriminate].
    split; [exact Hmem|].
    exists reads; split; [reflexivity|].
    intros b r Hb Hr; eapply (proj1 (buffer_lists_disjointb_spec _ _ _) Hreads); eassumption.
Qed.

(** Separation-checked operational scratch liveness plugging directly into
    [ProgramSubgraph.program_subgraph_replace_refines]. *)
Definition program_subgraph_liveness_sep_check target
    (dropped_args internal_args : list nat) (seps : list (nat * nat))
    (retained_comps : list (source_pipeline_component target)) : bool :=
  forallb (fun d => existsb (Nat.eqb d) internal_args) dropped_args &&
  forallb (component_loads_separated_fromb target seps dropped_args) retained_comps.

Theorem program_subgraph_liveness_sep_check_sound :
  forall target dropped_args internal_args seps retained_comps values vs entries,
  program_subgraph_liveness_sep_check target dropped_args internal_args seps retained_comps = true ->
  Forall (argument_separation values) seps ->
  source_pipeline_arguments target retained_comps values = Some vs ->
  source_pipeline_callers target retained_comps vs entries ->
  (forall id,
    In id (pipeline_arg_allocations values dropped_args) ->
    In id (pipeline_arg_allocations values internal_args)) /\
  pipeline_loads_avoid target retained_comps vs
    (fun id => In id (pipeline_arg_allocations values dropped_args)).
Proof.
  intros target dropped_args internal_args seps retained_comps values vs entries
    Hchk Hseps Hargs Callers.
  unfold program_subgraph_liveness_sep_check in Hchk.
  apply Bool.andb_true_iff in Hchk as [Hint Hret].
  split.
  - intros id Hin.
    destruct (pipeline_arg_allocations_spec _ _ _ Hin) as [k [view [Hkd [Hv Ha]]]].
    rewrite forallb_forall in Hint; specialize (Hint k Hkd).
    apply existsb_exists in Hint as [k' [Hk' Heq]].
    apply Nat.eqb_eq in Heq; subst k' id.
    eapply pipeline_arg_allocations_in; eassumption.
  - eapply pipeline_loads_avoid_from_sep; eassumption.
Qed.

(** ** 2. Family 1: [cta.stable_row] uniform binder wrapper. *)

Inductive sg_stable_row_request :=
  | SgReqStableRowTail (capacity width matrix leaves tile : nat)
                       (exp : floating_software_algorithm) (vector_width : nat)
  | SgReqStableRowPipeline (grid leaves tile : nat)
                           (exp : floating_software_algorithm) (vector_width : nat)
  | SgReqOrderedRowTree (grid leaves : nat) (order : list nat) (physical_warps : nat)
  | SgReqSerialRowResidual (grid leaves : nat) (order : list nat) (threads : nat)
  | SgReqPooledRowMax (grid : nat).

Inductive sg_stable_row_plan :=
  | SgPlanStableRowTail (plan : srb_row_plan) (vector_width : nat)
  | SgPlanStableRowPipeline (plan : srb_plan) (vector_width : nat)
  | SgPlanOrderedRowTree (plan : orp_plan)
  | SgPlanSerialRowResidual (plan : osrp_plan)
  | SgPlanPooledRowMax (plan : prm_plan).

Definition sg_stable_row_emit_row (plan : srb_row_plan) (vector_width : nat) : option string :=
  match vector_width with
  | 1%nat => option_map snd (srbc_labelled_row plan 1%nat)
  | 4%nat => option_map snd (srbc_labelled_row plan 4%nat)
  | _ => None
  end.

Definition sg_bind_stable_row target
    (slice : list (source_pipeline_component target))
    (powers : list value_premise) (normals : list normal_premise)
    (req : sg_stable_row_request) : option sg_stable_row_plan :=
  match req, slice with
  | SgReqStableRowTail cap width matrix leaves tile exp vw, [ml; mf; el; ef] =>
      if (Nat.eqb vw 1 || Nat.eqb vw 4) then
        option_map (fun p => SgPlanStableRowTail p vw)
          (srb_bind_row target ml mf el ef None cap width matrix None leaves tile exp)
      else None
  | SgReqStableRowTail cap width matrix leaves tile exp vw, [ml; mf; el; ef; norm] =>
      if (Nat.eqb vw 1 || Nat.eqb vw 4) then
        option_map (fun p => SgPlanStableRowTail p vw)
          (srb_bind_row target ml mf el ef (Some norm) cap width matrix None leaves tile exp)
      else None
  | SgReqStableRowPipeline grid leaves tile exp vw, [gemm; ml; mf; el; ef] =>
      if (Nat.eqb vw 1 || Nat.eqb vw 4) then
        option_map (fun p => SgPlanStableRowPipeline p vw)
          (srb_bind target gemm ml mf el ef None powers normals grid leaves tile exp)
      else None
  | SgReqStableRowPipeline grid leaves tile exp vw, [gemm; ml; mf; el; ef; norm] =>
      if (Nat.eqb vw 1 || Nat.eqb vw 4) then
        option_map (fun p => SgPlanStableRowPipeline p vw)
          (srb_bind target gemm ml mf el ef (Some norm) powers normals grid leaves tile exp)
      else None
  | SgReqOrderedRowTree grid leaves order phys, [gemm; leaf; lanes; final] =>
      option_map SgPlanOrderedRowTree
        (orp_bind target gemm leaf lanes final powers normals grid leaves order phys)
  | SgReqSerialRowResidual grid leaves order threads, [gemm; leaf; final; resid] =>
      option_map SgPlanSerialRowResidual
        (osrp_bind target gemm leaf final resid powers normals grid leaves order threads)
  | SgReqPooledRowMax grid, [gemm; pool; maximum] =>
      option_map SgPlanPooledRowMax
        (prm_bind target gemm pool maximum powers normals grid)
  | _, _ => None
  end.

Definition sg_stable_row_discarded (plan : sg_stable_row_plan) : list nat :=
  match plan with
  | SgPlanStableRowTail p _ => srb_discarded p
  | SgPlanStableRowPipeline p _ => srb_discarded (srb_row p)
  | SgPlanOrderedRowTree p => [gr_output (orp_base p); orp_warp_scratch p]
  | SgPlanSerialRowResidual p => [gr_output (osrp_base p); osrp_activation_scratch p]
  | SgPlanPooledRowMax p => [prm_intermediate p]
  end.

Theorem sg_bind_stable_row_tail_sound :
  forall target ml mf el ef norm cap width matrix leaves tile exp vw powers normals plan,
  sg_bind_stable_row target [ml; mf; el; ef; norm] powers normals
    (SgReqStableRowTail cap width matrix leaves tile exp vw) = Some (SgPlanStableRowTail plan vw) ->
  (vw = 1%nat \/ vw = 4%nat) /\
  srb_bind_row target ml mf el ef (Some norm) cap width matrix None leaves tile exp = Some plan.
Proof.
  intros target ml mf el ef norm cap width matrix leaves tile exp vw powers normals plan H.
  cbn [sg_bind_stable_row] in H.
  destruct (Nat.eqb vw 1 || Nat.eqb vw 4) eqn:Hvw; [|discriminate].
  destruct (srb_bind_row target ml mf el ef (Some norm) cap width matrix None leaves tile exp) as [p|] eqn:Eb;
    [|discriminate].
  cbn in H; injection H as <-.
  apply Bool.orb_true_iff in Hvw as [H1|H4]; apply Nat.eqb_eq in H1 || apply Nat.eqb_eq in H4;
    split; auto.
Qed.

(** ** 3. Family 2: [cta.norm] uniform binder wrapper. *)

Inductive sg_norm_request :=
  | SgReqGroupNorm16 (statistics : bool)
  | SgReqGroupNorm512
  | SgReqInstanceNorm (with_gemm : bool) (grid : nat)
  | SgReqColumnBatchNorm (with_gemm : bool) (rows columns grid : nat).

Inductive sg_norm_plan :=
  | SgPlanGroupNorm16 (plan : gn16_plan)
  | SgPlanGroupNorm16Stats (plan : gn16_stats_plan)
  | SgPlanGroupNorm512 (plan : gn512_plan)
  | SgPlanInstanceNorm (plan : rin_binding)
  | SgPlanInstanceNormDirect (gemm : drg_plan) (norm : rin_binding)
  | SgPlanColumnBatchNorm (plan : cbn_arguments)
  | SgPlanColumnBatchNormDirect (gemm : drg_plan) (norm : cbn_arguments).

Definition sg_bind_norm target
    (slice : list (source_pipeline_component target))
    (powers : list value_premise) (normals : list normal_premise)
    (req : sg_norm_request) : option sg_norm_plan :=
  match req, slice with
  | SgReqGroupNorm16 false, [mean; variance; output] =>
      option_map SgPlanGroupNorm16 (gn16_bind target mean variance output)
  | SgReqGroupNorm16 false, [_; mean; variance; output] =>
      option_map SgPlanGroupNorm16 (gn16_bind target mean variance output)
  | SgReqGroupNorm16 true, [mean; variance] =>
      option_map SgPlanGroupNorm16Stats (gn16_stats_bind target mean variance)
  | SgReqGroupNorm512, [gemm; mean_p; mean; var_p; variance; output] =>
      option_map SgPlanGroupNorm512 (gn512_bind target gemm mean_p mean var_p variance output)
  | SgReqInstanceNorm false _, suffix =>
      option_map SgPlanInstanceNorm (rin_bind target suffix)
  | SgReqInstanceNorm true grid, producer :: suffix =>
      option_map (fun '(g, n) => SgPlanInstanceNormDirect g n)
        (rin_direct_bind target producer suffix powers normals grid)
  | SgReqColumnBatchNorm false rows cols _, suffix =>
      option_map SgPlanColumnBatchNorm (cbn_bind_shape target rows cols suffix)
  | SgReqColumnBatchNorm true _ _ grid, producer :: suffix =>
      option_map (fun '(g, n) => SgPlanColumnBatchNormDirect g n)
        (cbn_direct_bind target producer suffix powers normals grid)
  | _, _ => None
  end.

(** *** Retired [cta.norm] variants (#1701, user review 039).

    The legacy GroupNorm variants [groupnorm_rna], [groupnorm_vector] and
    [groupnorm_packed32] were retired with their binders and printers
    (core/WgmmaRnaGroupNormEmission.v, emit/WgmmaRnaGroupNormPrinter.v,
    core/HopperVectorGroupNormBinding.v, emit/HopperVectorGroupNormPrinter.v,
    core/WgmmaPackedGroupNorm32.v): no committed cell and no session test
    selected them (docs/validation/printer_parity/1701-groupnorm-retired.json).
    Their subgraph variant names and the query operations that bound them are
    refused with a reason. extract/public/subgraphs.ml and
    extract/public/public_source.ml consult [sg_retired_norm] before any other
    dispatch, as #1795's [retired_ring] does for the retired cp.async ring. *)
Definition sg_retired_norm_names : list string :=
  ["groupnorm_rna"; "groupnorm_vector"; "groupnorm_packed32";
   "hopper-rna-groupnorm-bind"; "hopper-vector-groupnorm-bind";
   "packed-groupnorm32-bind"; "packed-groupnorm32-fp32-bind"]%string.

Definition sg_retired_norm (name : string) : option string :=
  if existsb (String.eqb name) sg_retired_norm_names then
    Some ("retired-variant: " ++ name ++ " was an unused legacy GroupNorm variant of cta.norm; it was retired " ++
          "with its printer (#1701) and is refused. No committed cell or session test selected it.")%string
  else None.

(** Every retired name is refused, with a reason that names it. *)
Theorem sg_retired_norm_refuses : forall name,
  In name sg_retired_norm_names ->
  sg_retired_norm name =
    Some ("retired-variant: " ++ name ++ " was an unused legacy GroupNorm variant of cta.norm; it was retired " ++
          "with its printer (#1701) and is refused. No committed cell or session test selected it.")%string.
Proof.
  intros name Retired; unfold sg_retired_norm.
  assert (Listed : existsb (String.eqb name) sg_retired_norm_names = true).
  { apply existsb_exists; exists name; split; [exact Retired|apply String.eqb_refl]. }
  rewrite Listed; reflexivity.
Qed.

(** Only the retired names are refused: every other variant or operation
    passes through to its own dispatch. *)
Theorem sg_retired_norm_spares : forall name,
  ~ In name sg_retired_norm_names -> sg_retired_norm name = None.
Proof.
  intros name Live; unfold sg_retired_norm.
  destruct (existsb (String.eqb name) sg_retired_norm_names) eqn:Listed; [|reflexivity].
  exfalso; apply Live; apply existsb_exists in Listed as [other [Other Equal]].
  apply String.eqb_eq in Equal; subst other; exact Other.
Qed.

Theorem sg_retired_norm_iff : forall name,
  sg_retired_norm name <> None <-> In name sg_retired_norm_names.
Proof.
  intros name; split.
  - intros Refused; destruct (in_dec String.string_dec name sg_retired_norm_names) as [Listed|Live]; [exact Listed|].
    exfalso; apply Refused; exact (sg_retired_norm_spares name Live).
  - intros Listed; rewrite (sg_retired_norm_refuses name Listed); discriminate.
Qed.

(** The live [cta.norm] variants are not refused. *)
Theorem sg_retired_norm_spares_live_variants :
  Forall (fun name => sg_retired_norm name = None)
    ["groupnorm16"; "groupnorm512"; "instance_norm"; "column_batchnorm";
     "nhwc_bn_stats"; "krsc_pack"; "stem_im2col"]%string.
Proof. repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil. Qed.

(** ** 4. Family 3: [contraction.strided_leaf] uniform binder wrapper. *)

Inductive sg_contraction_leaf_request :=
  | SgReqFusedLeaf (grid leaves : nat) (order : list nat)
  | SgReqWidePointwise
  | SgReqWideTmaRne (grid : nat) (half_rows : bool)
  | SgReqDirectRne (grid : nat) (half_rows : bool)
  | SgReqCompactVolume.

Inductive sg_contraction_leaf_plan :=
  | SgPlanFusedLeaf (plan : gr_plan)
  | SgPlanWidePointwise (plan : gfw_plan) (tma_rne : bool)
  | SgPlanDirectRne (plan : drg_plan)
  | SgPlanCompactVolume (plan : cvb_volume_binding).

Definition sg_bind_contraction_leaf target
    (slice : list (source_pipeline_component target))
    (powers : list value_premise) (normals : list normal_premise)
    (req : sg_contraction_leaf_request) : option sg_contraction_leaf_plan :=
  match req, slice with
  | SgReqFusedLeaf grid leaves order, [producer; consumer] =>
      option_map SgPlanFusedLeaf (gr_bind target producer consumer powers normals grid leaves order)
  | SgReqWidePointwise, [gemm; tail] =>
      option_map (fun p => SgPlanWidePointwise p false) (gfw_bind target gemm tail)
  | SgReqWideTmaRne grid false, [gemm; tail] =>
      option_map (fun p => SgPlanWidePointwise p true) (gfr_bind target gemm tail powers normals grid)
  | SgReqWideTmaRne grid true, [gemm; tail] =>
      option_map (fun p => SgPlanWidePointwise p true) (gfr_bind_half target gemm tail powers normals grid)
  | SgReqDirectRne grid false, [gemm] =>
      option_map SgPlanDirectRne (drg_bind target gemm powers normals grid)
  | SgReqDirectRne grid true, [gemm] =>
      option_map SgPlanDirectRne (drg_bind_half target gemm powers normals grid)
  | SgReqCompactVolume, phases_and_tail =>
      match rev phases_and_tail with
      | finish :: rev_phases =>
          option_map SgPlanCompactVolume (cvb_bind_volume target (rev rev_phases) finish)
      | [] => None
      end
  | _, _ => None
  end.

Theorem sg_bind_contraction_leaf_direct_rne_sound :
  forall target gemm powers normals grid plan,
  sg_bind_contraction_leaf target [gemm] powers normals (SgReqDirectRne grid false) = Some (SgPlanDirectRne plan) ->
  drg_bind target gemm powers normals grid = Some plan.
Proof.
  intros target gemm powers normals grid plan H; cbn in H.
  destruct (drg_bind target gemm powers normals grid) as [p|] eqn:E; [cbn in H; congruence|discriminate].
Qed.

(** ** 5. Family 4: [reduction.cta_row_reduce] (#1687).

    A slice output is dropped only when [program_subgraph_liveness_check]
    accepts it against the retained serial stages and no retained native launch
    reads it. Every other output of the slice stays in the kernel's writes. *)

Definition sg_call_reads (call : pipeline_stage_call) : list nat :=
  flat_map (fun position => match nth_error (psc_args call) position with
    | Some (StageBufferArg buffer) => [buffer] | _ => [] end) (psc_reads call).

Definition sg_row_reduce_dead target (prog : pipeline_program)
    (retained : list (source_pipeline_component target)) (native : list pipeline_stage_call) (buffer : nat) : bool :=
  program_subgraph_liveness_check target prog [buffer] retained &&
  forallb (fun call => forallb (buffers_disjointb prog buffer) (sg_call_reads call)) native.

Definition sg_bind_row_reduce target (prog : pipeline_program) (scaled : list (nat * (nat * Z)))
    (slice retained : list (source_pipeline_component target)) (native : list pipeline_stage_call)
    (req : rr_request) : option rr_plan :=
  rr_bind target prog (sg_row_reduce_dead target prog retained native) scaled slice req.
