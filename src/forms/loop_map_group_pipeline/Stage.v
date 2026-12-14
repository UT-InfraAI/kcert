(** * The owned stage of [loop.map_group_pipeline] (#1639 part B, step 3b; docs "Proof interface").
    [group_pipeline_owned := StageCore.eval_owned producer], with the producer built from the kernel's phase plan
    [Plan.gp_plan] ([StageProducer.producer_of_plan]); [group_pipeline_refines := StageCore.eval_refines], with
    [kernel_matches_eval] from [StageReduce.gp_kernel_matches_eval] and the per-group obligations from
    [StageObligations.gp_obligations].
    Remaining Section hypotheses (per caller, attached arguments, prepared invocation and source group chain,
    [gp_chain_case]):
    - [plan_hyps]: Plan.v's hypotheses for the kernel instantiation ([StagePlan.gp_plan_hyps]: gp_kowns/gp_kreadonly
      footprints, some start predicate (the kernel uses PlanStart.gp_kstart'), gp_kready with serial_mid/serial_end from the chain, gp_ksite/gp_kloops); plan agent;
    - [pool_cover], [observed_global], [start]: launch-pool and caller-memory plumbing;
    - [frameA], [frameB]: the source loops' footprints (fresh session, after the PassCheck store-affine conjunct). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence AddressBinding Interleaving Barrier Trace Progress PhaseAdmission AttributedInvocation StaticScratch
  NormalizedInvocation SerialInvocation ByteEncoding.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass LaunchRefinement.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Forms.row_scan_stage Require Import StagedInitial.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total PassCheck Candidate RunSpec PlanKernel PlanReady Plan PlanThread0
  StageChain StageProducer StageCore StageReduce StageRow StageObligations StagePlan.
Import ListNotations.

Section Stage.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variables (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan).
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector (gp_launch grid threads).
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Local Notation params:=(decoded_function_parameters kernel).
Local Notation iw:=(source_contract_index target).
Local Notation cfg:=(source_contract_memory target).
Local Notation context:=(PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).
Local Notation F:=(gpp_F plan).
Local Notation D:=(gpp_D plan).
Hypothesis source_check:group_pipeline_check Index64 params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis pass_check:gp_pass_checkb schema params plan Rm threads grid=true.
Hypothesis candidate_body:decoded_body (decoded_function_region owned_kernel)=gp_expected plan threads Index64.
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=params.
Hypothesis candidate_attributions:decoded_function_attributions owned_kernel=gp_declarations plan.
Hypothesis index:source_contract_index target=Index64.
Hypothesis alignment:config_alignment (source_contract_memory target) Store32=4.

(** ** The kernel's footprint data and fuel, per prepared initial state. *)
Variable kfuel:barrier_state -> nat.
Variables (kgalloc:barrier_state -> nat -> nat) (kgoff:barrier_state -> nat -> Z).
Variables (kwgalloc:barrier_state -> Z -> nat -> nat) (kwgoff:barrier_state -> nat -> Z).
Variables (kzalloc:barrier_state -> nat) (kzoff:barrier_state -> Z) (kreadonly:barrier_state -> nat -> Prop).

Definition gp_kplan (initial:barrier_state) : phase_plan :=
  gp_plan (collective_settings initial) (collective_threads initial) (collective_memory initial) (kfuel initial) (gp_ksite plan) gp_kloops.
Local Notation owns initial:=(gp_kowns plan threads (kgalloc initial) (kgoff initial) (kwgalloc initial) (kwgoff initial) grid).

Definition gp_chain_case values entries arguments invocation zR final s mid : Prop :=
  source_stage_callers _ _ _ _ stage (serial_input values entries) /\
  attach_arguments params values=Returned arguments /\
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation /\
  (0 <= zR < scalar_half iw Index)%Z /\ argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) /\
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid.

Hypothesis plan_hyps:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  exists kstart, gp_plan_hyps (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (kfuel (prepared_initial invocation))
    (kreadonly (prepared_initial invocation)) (owns (prepared_initial invocation))
    kstart
    (gp_kready plan threads zR (collective_memory (prepared_initial invocation)) (kgalloc (prepared_initial invocation))
       (kgoff (prepared_initial invocation)) (kwgalloc (prepared_initial invocation)) (kwgoff (prepared_initial invocation)) grid
       (kzalloc (prepared_initial invocation)) (kzoff (prepared_initial invocation))
       (fun b => mid (Z.to_nat b)) (fun b => s (S (Z.to_nat b))))
    (gp_ksite plan) gp_kloops.
Hypothesis pool_cover:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  forall b,(b < Z.to_nat zR * Z.to_nat D)%nat -> exists index thread,
    nth_error (collective_threads (prepared_initial invocation)) index=Some thread /\ thread_block thread=Z.of_nat b.
Hypothesis observed_global:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  forall b w id,(0 <= b < grid)%Z -> In w (gp_wviews plan) -> gp_observed entries id -> id <> kwgalloc (prepared_initial invocation) b w.
Hypothesis start:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  forall id offset,gp_observed entries id ->
    phase_cell (s 0%nat) id offset=phase_cell (collective_memory (prepared_initial invocation)) id offset.
Hypothesis frameA:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat D)%nat -> gp_observed entries id ->
    phase_cell (mid o) id off=phase_cell (s o) id off \/
    exists l c,owns (prepared_initial invocation) (Z.of_nat o) l 1 id c /\ (4 * c <= off < 4 * c + 4)%Z.
Hypothesis frameB:forall values entries arguments invocation zR final s mid,
  gp_chain_case values entries arguments invocation zR final s mid ->
  forall o id off,(o < Z.to_nat zR * Z.to_nat D)%nat -> gp_observed entries id ->
    phase_cell (s (S o)) id off=phase_cell (mid o) id off \/
    exists l c,owns (prepared_initial invocation) (Z.of_nat o) l 2 id c /\ (4 * c <= off < 4 * c + 4)%Z.

(** ** Every prepared caller invocation has a source group chain. *)
Lemma source_check_iw : group_pipeline_check iw params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Proof. rewrite index;exact source_check. Qed.

Lemma total_iw : gp_totalsb iw params plan=true.
Proof. rewrite index;exact (gpf_total _ _ _ _ _ _ (gp_pass_check_sound _ _ _ _ _ _ pass_check)). Qed.

Lemma row_value_iw : forall values entries arguments,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  exists zR, (0 <= zR < scalar_half iw Index)%Z /\ argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)).
Proof.
  intros values entries arguments Caller Attached.
  destruct Caller as [values' [entries' [Same [Contract _]]]];injection Same as <- <-.
  destruct Contract as [Args [_ [_ [_ [Scalars _]]]]];cbn [input_values serial_input] in Args,Scalars.
  destruct (gp_row_value iw schema params values arguments plan Rm threads grid (gp_pass_check_sound _ _ _ _ _ _ pass_check)
    Args Scalars Attached) as [zR [RR [RH Row]]].
  exists zR;split;[lia|exact Row].
Qed.

Lemma chain_exists : forall input invocation,
  source_stage_callers _ _ _ _ stage input -> owned_source_prepare _ _ _ _ prepared input=Returned invocation ->
  exists values entries arguments zR final s mid,input=serial_input values entries /\
    gp_chain_case values entries arguments invocation zR final s mid.
Proof.
  intros input invocation Caller Prepared.
  pose proof Caller as Caller';destruct Caller' as [values [entries [-> [Contract _]]]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Init) as [O1 [O2 [O3 [O4 [arguments [O5 [Attached O6]]]]]]].
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Attached.
  rewrite candidate_parameters in Attached;cbn [input_values serial_input] in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  pose proof (serial_execution_context_checked _ Launch) as Context.
  destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ serial))
    _ _ _ _ Contract Attached Context) as [source_final [Eval _]].
  destruct (row_value_iw values entries arguments Caller Attached) as [zR [RR Row]].
  destruct (gp_chain_of_eval iw cfg context Context plan _ _ _ _ _ _ _ _ _ _ _ source_check_iw total_iw RR Row Eval)
    as [s [mid Chain]].
  exists values,entries,arguments,zR,source_final,s,mid;split;[reflexivity|].
  exact (conj Caller (conj Attached (conj Prepared (conj RR (conj Row Chain))))).
Qed.

Lemma kvalid : forall input invocation,
  source_stage_callers _ _ _ _ stage input -> owned_source_prepare _ _ _ _ prepared input=Returned invocation ->
  phase_plan_valid (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (gp_kplan (prepared_initial invocation)).
Proof.
  intros input invocation Caller Prepared.
  destruct (chain_exists input invocation Caller Prepared) as [values [entries [arguments [zR [final [s [mid [_ Case]]]]]]]].
  destruct (plan_hyps _ _ _ _ _ _ _ _ Case) as [kstart H].
  exact (gp_hyps_valid _ _ _ _ _ _ _ _ _ _ H).
Qed.

Definition gp_producer input invocation (Caller:source_stage_callers _ _ _ _ stage input)
    (Prepared:owned_source_prepare _ _ _ _ prepared input=Returned invocation) : phase_source_certificate (prepared_initial invocation) :=
  producer_of_plan _ _ _ _ prepared input invocation Prepared (gp_kplan (prepared_initial invocation))
    (kvalid input invocation Caller Prepared).

(** ** The per-group obligations of every chain. *)
Lemma obligations : forall values entries arguments invocation zR final s mid,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  (0 <= zR < scalar_half iw Index)%Z -> argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) ->
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid ->
  gp_chain_obligations (prepared_initial invocation) (gp_kplan (prepared_initial invocation))
    (Z.to_nat zR * Z.to_nat D) s (gp_observed entries).
Proof.
  intros values entries arguments invocation zR final s mid Caller Attached Prepared RR Row Chain.
  assert (Case:gp_chain_case values entries arguments invocation zR final s mid)
    by exact (conj Caller (conj Attached (conj Prepared (conj RR (conj Row Chain))))).
  destruct (plan_hyps _ _ _ _ _ _ _ _ Case) as [kstart H].
  pose proof (gp_hyps_valid _ _ _ _ _ _ _ _ _ _ H) as Valid.
  pose proof (gp_hyps_events _ _ _ _ _ _ _ _ _ _ H) as Events.
  pose proof (gp_hyps_final _ _ _ _ _ _ _ _ _ _ H) as Final.
  destruct H as [Ranges [_ [_ [_ [_ [Unique _]]]]]].
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ source_check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  exact (gp_obligations (prepared_initial invocation) (kfuel _) (gp_ksite plan) gp_kloops plan threads zR
    (kgalloc _) (kgoff _) (kwgalloc _) (kwgoff _) grid (kzalloc _) (kzoff _) (kreadonly _) s mid (gp_observed entries)
    ltac:(lia) ltac:(lia) Ranges (pool_cover _ _ _ _ _ _ _ _ Case) Events Final Unique (observed_global _ _ _ _ _ _ _ _ Case)
    (start _ _ _ _ _ _ _ _ Case) (frameA _ _ _ _ _ _ _ _ Case) (frameB _ _ _ _ _ _ _ _ Case) Valid).
Qed.

Definition group_pipeline_owned : admitted_owned_source_stage target source selector schema (SerialSourceStage serial)
  candidate selector (gp_launch grid threads) :=
  eval_owned target source selector schema serial (gp_launch grid threads) candidate prepared candidate_parameters gp_producer.

Theorem group_pipeline_refines : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage (SerialSourceStage serial))
  (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads) group_pipeline_owned).
Proof.
  apply (eval_refines target source selector schema serial (gp_launch grid threads) candidate prepared candidate_parameters).
  exact (gp_kernel_matches_eval target source selector schema serial (gp_launch grid threads) candidate prepared zpos Rm padw plan
    source_check_iw total_iw row_value_iw gp_kplan kvalid obligations).
Qed.
End Stage.
