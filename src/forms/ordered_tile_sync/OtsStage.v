(** * The ordered-tile-sync candidate as an owned execution stage
    (KCert #1649 Phase 1). Modelled on [row_scan_stage.StagedStage].

    For any checked source stage [previous] whose parameters are
    [ots_signature plan], and any owned preparation [prepared] of a candidate
    whose selected kernel has body [ots_structured_body plan], parameters
    [ots_signature plan] and workgroup declarations [ots_declarations (ots_btr plan) t]
    (what [OtsCandidate.ots_decode_module] reports for [ots_candidate_module plan]):
    - [ots_phase_producer]: every prepared invocation of an accepted caller
      has a phase certificate ([OtsCandidate.ots_certificate]);
    - [ots_owned]: the admitted owned source stage;
    - [ots_candidate_core_form]: every finished candidate execution leaves the
      caller memory in the output form core's
      [source_api_ordered_tile_gemm_refinement] states for the source;
    - [ots_refines]: given [source_form] (that the source stage's outcome has
      that same form, which is what core's lemma proves for the session's
      initial stage), the owned stage refines [previous].
    The candidate body is consumed only through the headline theorem
    [ots_finished_refines_ordered_tile_gemm], [ots_certificate] and
    [ots_caller_kept]/[ots_scratch_not_caller]; nothing here depends on the
    body's instruction order. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits StructuredIR NormalizedStructured
  NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep
  Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation MemoryEquivalence
  AddressBinding PhaseAdmission Trace Progress OrderedTileGemm.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory ViewAccess.
From Kcert.Analyses.integer Require Import I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
From Kcert.Analyses.tf32mma Require Import Tf32SourceValues.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission SourceSubgroupAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Forms.ordered_tile_sync Require Import OtsNormalized OtsLayout OtsStructured OtsSeed OtsPhaseSteps OtsPrologue OtsCandidate OtsCallerFacts OtsBridge.
Import ListNotations.
Open Scope Z_scope.

Section Stage.
Variable target : baseline_target.
Variables (source : normalized_module) (selector : kernel_selector) (schema : input_contract_schema).
Variable previous : checked_source_stage target source selector schema.
Variables (plan : ots_plan) (limit : nat).
Local Notation s := (ots_shape plan).
Local Notation t := (ots_tile plan).
Local Notation M := (gt_rows_cap s).
Local Notation N := (gt_columns s).
Local Notation P := (gt_pitch s).
Local Notation shape := (ots_launch (gt_grid s t) (gt_threads t)).
Local Notation cfg := (source_contract_memory target).
Variable candidate : normalized_module.
Variable prepared : owned_source_preparation target candidate selector shape.
Local Notation owned_kernel := (owned_preparation_kernel _ _ _ _ prepared).

(** The maintainer's gate set (row-major, no mask, FMA or multiply-add,
    [M, N, P < 2^30], [NL <= 1024]) plus the tile and extent checks. *)
Hypothesis Hvalid : gt_validb s t = true.
Hypothesis Hprint : gt_print_tileb limit t = true.
Hypothesis Hops : ots_layout_ok plan.
Hypothesis Hmask : gt_mask s = GtMaskNone.
Hypothesis Harith : gt_arith s = GtFma \/ gt_arith s = GtMulAdd.
Hypothesis Hnl_bd : (ots_nl t <= 1024)%nat.
Hypothesis HM_bd : Z.of_nat M < 2^30.
Hypothesis HN_bd : Z.of_nat N < 2^30.
Hypothesis HP_bd : Z.of_nat P < 2^30.
Hypothesis Hgrid_bd : Z.of_nat (gt_grid s t) < 2^31.
Hypothesis Hea_ge : Z.of_nat (ots_a_words plan) <= ots_a_extent plan.
Hypothesis Heb_ge : Z.of_nat (ots_b_size plan P) <= ots_b_extent plan.
Hypothesis Hec_ge : Z.of_nat (M * N) <= ots_c_extent plan.
Hypothesis Hea_bd : 4 * ots_a_extent plan < 2^63.
Hypothesis Heb_bd : 4 * ots_b_extent plan < 2^63.
Hypothesis Hec_bd : 4 * ots_c_extent plan < 2^63.
Hypothesis Hed_ge : Z.of_nat (ots_d_words plan) <= ots_d_extent plan.
Hypothesis Hed_bd : 4 * ots_d_extent plan < 2^63.
Hypothesis index : source_contract_index target = Index64.
Hypothesis alignment : config_alignment cfg Store32 = 4.
Hypothesis schema_ok : ots_schema_ok plan schema = true.
Hypothesis previous_parameters : source_stage_parameters _ _ _ _ previous = ots_signature plan.
Hypothesis candidate_body : decoded_body (decoded_function_region owned_kernel) = ots_structured_body plan.
Hypothesis candidate_parameters : decoded_function_parameters owned_kernel = ots_signature plan.
Hypothesis candidate_attributions : decoded_function_attributions owned_kernel = ots_declarations (ots_btr plan) t.

Lemma ots_b_size_le : forall kact, (kact <= P)%nat -> Z.of_nat (ots_b_size plan kact) <= ots_b_extent plan.
Proof.
  intros kact Count; apply Z.le_trans with (Z.of_nat (ots_b_size plan P)); [|exact Heb_ge].
  apply Nat2Z.inj_le; unfold ots_b_size, ots_gemm_b_words; destruct (ots_conv plan);
    [apply le_n | destruct (gt_batch_rows (gt_operands (ots_shape plan))); [destruct (gt_b_transposed (gt_operands (ots_shape plan))); [apply le_n | apply Nat.mul_le_mono_r; exact Count] | apply le_n]].
Qed.

Lemma ots_stage_contract : forall values entries,
  decoded_input_contract target (source_stage_kernel _ _ _ _ previous) schema (serial_input values entries) ->
  input_contract_valid Index64 cfg (ots_parameters plan) schema values entries.
Proof.
  intros values entries Contract; unfold decoded_input_contract in Contract.
  change (decoded_function_parameters (source_stage_kernel _ _ _ _ previous)) with (source_stage_parameters _ _ _ _ previous) in Contract.
  rewrite previous_parameters, index, ots_signature_parameters in Contract; exact Contract.
Qed.

(** Every prepared invocation of an accepted caller is certified. *)
Theorem ots_phase_producer : forall input invocation,
  source_stage_callers _ _ _ _ previous input ->
  owned_source_prepare _ _ _ _ prepared input = Returned invocation -> phase_source_certificate (prepared_initial invocation).
Proof.
  intros input invocation Caller Prepared.
  destruct Caller as [values [entries [-> [Contract Global]]]].
  pose proof (ots_stage_contract values entries Contract) as Valid.
  destruct (ots_caller_facts Index64 cfg plan schema values entries Valid schema_ok)
    as [va [vb [vc [vd [alloc_a [alloc_b [alloc_c [alloc_d [rows [kact [spare [Values [Rows [Count [Counted [AF [AR [AI [BF [BR [BI [CF [CW
      [AC [BC [Disjoint [DF [DR [DI DC]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global' Init]].
  unfold initialize_owned_candidate, initialize_owned_invocation in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Init.
  rewrite candidate_body, candidate_parameters in Init.
  cbn [owned_source_input input_values input_caller serial_input] in Init.
  refine (ots_certificate plan limit (baseline_settings target shape) index alignment Hvalid Hprint Hops Harith Hnl_bd
    HM_bd HN_bd HP_bd Hgrid_bd eq_refl entries _ _ candidate_attributions
    (realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ prepared) entries Finite Global')
    (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) eq_refl
    (baseline_barriers (selected_contract target)) values (prepared_initial invocation) Init va vb vc vd alloc_a alloc_b alloc_c alloc_d rows kact spare
    Values Counted Rows Count Hea_ge _ _ Hea_bd Heb_bd Hec_bd AF AR AI BF BR BI CF CW AC BC Disjoint
    Hed_ge Hed_bd DF DR DI DC).
  - exact (ots_b_size_le kact Count).
  - assert (Z.of_nat (rows * N) <= Z.of_nat (M * N)) by (apply Nat2Z.inj_le; nia); lia.
Qed.

Definition ots_owned : admitted_owned_source_stage target source selector schema previous candidate selector shape.
Proof.
  refine {| owned_stage_preparation := prepared; owned_stage_parameter_preservation := _;
            owned_stage_phase_producer := ots_phase_producer |}.
  rewrite candidate_parameters; symmetry; exact previous_parameters.
Defined.

(** The output form core's [source_api_ordered_tile_gemm_refinement] states,
    over the caller's listed memory, output view and allocation. *)
Definition ots_core_form (entries : list allocation_entry) (va vb vc vd : memref_descriptor) (alloc_c : byte_allocation)
  (rows kact : nat) : byte_memory :=
  subgroup_output_memory (listed_memory entries) (view_allocation vc) alloc_c
    (warp_fold_reference_cells (fun index => encode_integer (config_byte_order cfg) Store32
       (ots_ep_apply plan (tc_view_words cfg (source_subgroup_context target) (listed_memory entries) vd) (index / N)
         (gt_output s (tc_view_words cfg (source_subgroup_context target) (listed_memory entries) va)
            (ots_b_operand plan (tc_view_words cfg (source_subgroup_context target) (listed_memory entries) vb)) kact (index / N) (index mod N))))
       (seq 0 (rows * N)) (allocation_cells alloc_c)).

(** Every finished candidate execution of an accepted caller has core's form. *)
Theorem ots_candidate_core_form : forall values entries invocation schedule final events,
  source_stage_callers _ _ _ _ previous (serial_input values entries) ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries) = Returned invocation ->
  run_trace schedule (prepared_initial invocation) = Returned (final, events) -> collective_finished final ->
  phase_ordered_trace events /\
  exists va vb vc vd alloc_c rows kact spare,
    values = ots_values plan va vb vc vd rows kact spare /\ ots_count_ok plan kact /\
    listed_memory entries (view_allocation vc) = Some alloc_c /\
    byte_memory_equiv (caller_result (serial_input values entries) (collective_memory final))
      (ots_core_form entries va vb vc vd alloc_c rows kact).
Proof.
  intros values entries invocation schedule final events Caller Prepared Run Finished.
  pose proof Caller as Caller'; destruct Caller' as [values' [entries' [Same [Contract Global]]]].
  injection Same as <- <-.
  pose proof (ots_stage_contract values entries Contract) as Valid.
  destruct (ots_caller_facts Index64 cfg plan schema values entries Valid schema_ok)
    as [va [vb [vc [vd [alloc_a [alloc_b [alloc_c [alloc_d [rows [kact [spare [Values [Rows [Count [Counted [AF [AR [AI [BF [BR [BI [CF [CW
      [AC [BC [Disjoint [DF [DR [DI DC]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global' Init]].
  unfold initialize_owned_candidate, initialize_owned_invocation in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Init.
  rewrite candidate_body, candidate_parameters in Init.
  cbn [owned_source_input input_values input_caller serial_input] in Init.
  pose proof (ots_b_size_le kact Count) as Heb.
  assert (Hec : Z.of_nat (rows * N) <= ots_c_extent plan)
    by (assert (Z.of_nat (rows * N) <= Z.of_nat (M * N)) by (apply Nat2Z.inj_le; nia); lia).
  set (realization := realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ prepared) entries Finite Global').
  set (wplan := owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
  set (initial := prepared_initial invocation) in *.
  destruct (ots_finished_refines_ordered_tile_gemm plan limit (baseline_settings target shape) index alignment Hvalid Hprint Hops
    Hmask Harith Hnl_bd HM_bd HN_bd HP_bd Hgrid_bd eq_refl entries _ _ candidate_attributions realization wplan eq_refl
    (baseline_barriers (selected_contract target)) values initial Init va vb vc vd alloc_a alloc_b alloc_c alloc_d rows kact spare
    Values Counted Rows Count Hea_ge Heb Hec Hea_bd Heb_bd Hec_bd AF AR AI BF BR BI CF CW AC BC Disjoint
    Hed_ge Hed_bd DF DR DI DC schedule final events Run Finished)
    as [Ordered [Words [Untouched Outside]]].
  split; [exact Ordered|].
  exists va, vb, vc, vd, alloc_c, rows, kact, spare; split; [exact Values|]; split; [exact Counted|]; split; [exact (proj1 CF)|].
  unfold ots_core_form.
  apply (ots_core_output_form cfg (source_subgroup_context target) (serial_input values entries)
    (collective_memory initial) (collective_memory final) plan va vb vc vd alloc_a alloc_b alloc_c alloc_d
    (ots_a_extent plan) (ots_b_extent plan) (ots_d_extent plan) rows kact Hops Counted Rows Count Hea_ge Heb alignment Hea_bd Heb_bd AF AR AI BF BR BI
    Hed_ge Hed_bd DF DR DI (proj1 CF)).
  - exact (ots_caller_kept plan (baseline_settings target shape) entries _ _
      (baseline_barriers (selected_contract target)) values initial Init).
  - exact (reference_trace_headers_equal _ _ _ _ _ (run_trace_reference_memory _ _ _ _ Run)).
  - exact Words.
  - intros id offset Other Listed; apply Untouched; [exact Other|].
    intros instance Inside Scratch.
    destruct (listed_memory entries id) as [allocation|] eqn:Found; [|contradiction].
    exact (ots_scratch_not_caller plan (baseline_settings target shape) entries _ _
      (baseline_barriers (selected_contract target)) values initial Init instance id allocation Inside Found (eq_sym Scratch)).
  - exact Outside.
Qed.

(** The source obligation: the source stage's outcome has core's form. This
    is the statement [source_api_ordered_tile_gemm_refinement] (core) proves
    for the session's initial stage; discharging it for a concrete
    [previous] is the emit/core side's job. *)
Definition ots_source_form : Prop := forall values entries memory va vb vc vd alloc_c rows kact spare,
  source_stage_callers _ _ _ _ previous (serial_input values entries) ->
  values = ots_values plan va vb vc vd rows kact spare -> ots_count_ok plan kact ->
  listed_memory entries (view_allocation vc) = Some alloc_c ->
  source_stage_outcome _ _ _ _ previous (serial_input values entries) memory ->
  byte_memory_equiv memory (ots_core_form entries va vb vc vd alloc_c rows kact).
Hypothesis source_form : ots_source_form.

Theorem ots_refines : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage previous) (OwnedExecutionStage source selector previous shape ots_owned).
Proof.
  intros input memory Caller Outcome.
  cbn [execution_stage_outcome execution_stage_callers] in Caller, Outcome |- *.
  destruct Outcome as [invocation [schedule [final [events [Prepared [Run [Finished Result]]]]]]].
  destruct (source_stage_outcome_exists _ _ _ _ previous _ Caller) as [source_memory Source].
  pose proof Caller as Caller'; destruct Caller' as [values [entries [-> _]]].
  destruct (ots_candidate_core_form values entries invocation schedule final events Caller Prepared Run Finished)
    as [_ [va [vb [vc [vd [alloc_c [rows [kact [spare [Values [Counted [Found Form]]]]]]]]]]]].
  pose proof (source_form values entries source_memory va vb vc vd alloc_c rows kact spare Caller Values Counted Found Source) as Source_form.
  eapply source_stage_outcome_stable; [|exact Source].
  eapply byte_memory_equiv_trans; [exact Source_form|].
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Form|].
  eapply byte_memory_equiv_trans; [|exact Result].
  intros id; rewrite (owned_stage_result_retirement_frame _ _ _ _ _ _ _ _ ots_owned _ _ final id Prepared).
  destruct (caller_result _ (collective_memory final) id); [apply allocation_equiv_refl|exact I].
Qed.
End Stage.
