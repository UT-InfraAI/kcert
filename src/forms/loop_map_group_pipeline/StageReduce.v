(** * [kernel_matches_eval] from per-group cell obligations (#1639 part B, step 3b, stage item (3a)).
    For every caller and every finished run of a prepared candidate invocation: the source run unrolls into the
    group chain [s]/[mid] ([StageChain.gp_chain_of_eval]); [GroupFinal.finished_serial_cell] (with the kernel's
    valid phase plan, [G = rows * D] and the caller allocations observed) turns the per-group obligations
    [gp_chain_obligations] (idle blocks: [GroupFinalIdle]) into cell equality of the finished kernel memory and the source's final memory on the
    caller allocations; headers are kept on both sides. So StageCore's [kernel_matches_eval] holds
    ([gp_kernel_matches_eval]); item (3b) discharges [gp_chain_obligations]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline Barrier.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory MemoryEquivalence KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence AddressBinding Interleaving Barrier Trace Progress PhaseAdmission AttributedInvocation StaticScratch
  NormalizedInvocation SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage.
From Kcert.Analyses Require Import admission.SourceAdmission.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupFinal GroupFinalIdle.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total PassCheck StageChain StageProducer.
Import ListNotations.

Lemma lookup_allocation_caller : forall entries rest id,
  existsb (fun entry => Nat.eqb id (entry_identity entry)) entries = true ->
  lookup_allocation (entries ++ rest) id = lookup_allocation entries id.
Proof.
  induction entries as [|entry entries IH]; intros rest id In; [discriminate|].
  cbn [existsb] in In; cbn [app lookup_allocation].
  destruct (Nat.eqb id (entry_identity entry)); [reflexivity|exact (IH rest id In)].
Qed.

Theorem thread_execution_headers : forall iw cfg context control memory final final_memory,
  thread_execution iw cfg context control memory final final_memory -> memory_headers_equal memory final_memory.
Proof.
  intros iw cfg context control memory final final_memory Run; induction Run as [control memory|control memory middle next final final_memory Step Run IH].
  - intros id; reflexivity.
  - destruct (step_thread_access_exists _ _ _ _ _ _ _ Step) as [observation Access].
    rewrite (step_memory_writes _ _ _ _ _ _ _ _ Step Access) in IH.
    exact (memory_headers_equal_trans' _ _ _ (apply_writes_headers _ _) IH).
Qed.

(** The per-group obligations of [GroupFinal.finished_serial_cell] for one kernel run and one chain. *)
Definition gp_chain_obligations (initial:barrier_state) (kplan:phase_plan) (G:nat) (s:nat -> byte_memory) (observed:nat -> Prop) :=
  (forall b id offset, (b < G)%nat -> observed id -> ~ block_writes initial kplan (N.of_nat b) id offset ->
     phase_cell (s (S b)) id offset = phase_cell (s b) id offset) /\
  (forall b id offset, (b < G)%nat -> observed id -> block_writes initial kplan (N.of_nat b) id offset ->
     phase_cell (s (S b)) id offset = phase_cell (block_final initial kplan b) id offset) /\
  (forall block id offset, observed id -> block_writes initial kplan block id offset -> (G <= N.to_nat block)%nat ->
     phase_cell (block_final initial kplan (N.to_nat block)) id offset=phase_cell (collective_memory initial) id offset).

Section Reduce.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variable shape:launch_shape.
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector shape.
Local Notation stage:=(SerialSourceStage serial).
Local Notation kernel:=(source_stage_kernel _ _ _ _ stage).
Local Notation params:=(decoded_function_parameters kernel).
Local Notation iw:=(source_contract_index target).
Local Notation cfg:=(source_contract_memory target).
Local Notation context:=(PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).
Variables (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Local Notation F:=(gpp_F plan).
Hypothesis source_check:group_pipeline_check iw params (decoded_body (decoded_function_region kernel)) zpos Rm padw=Some plan.
Hypothesis total:gp_totalsb iw params plan=true.

Hypothesis row_value:forall values entries arguments,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  exists zR, (0 <= zR < scalar_half iw Index)%Z /\ argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)).

(** The kernel's phase plan of a prepared invocation, valid for its initial state. *)
Variable kplan:barrier_state -> phase_plan.
Hypothesis kvalid:forall input invocation,
  source_stage_callers _ _ _ _ stage input -> owned_source_prepare _ _ _ _ prepared input=Returned invocation ->
  phase_plan_valid (collective_settings (prepared_initial invocation)) (collective_threads (prepared_initial invocation))
    (collective_memory (prepared_initial invocation)) (kplan (prepared_initial invocation)).

Definition gp_observed (entries:list allocation_entry) (id:nat) : Prop :=
  existsb (fun entry => Nat.eqb id (entry_identity entry)) entries=true.

Hypothesis obligations:forall values entries arguments invocation zR final s mid,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  (0 <= zR < scalar_half iw Index)%Z -> argument_environment arguments (gkf_upper F)=Some (ScalarBinding (Bits Index zR)) ->
  gp_chain iw cfg context plan (argument_environment arguments) (listed_memory entries) final zR s mid ->
  gp_chain_obligations (prepared_initial invocation) (kplan (prepared_initial invocation))
    (Z.to_nat zR * Z.to_nat (gpp_D plan)) s (gp_observed entries).

Theorem gp_kernel_matches_eval : forall values entries arguments fuel source_final invocation schedule final events,
  source_stage_callers _ _ _ _ stage (serial_input values entries) ->
  attach_arguments params values=Returned arguments ->
  eval_region_in_context fuel iw cfg context ReturnExit [] (decoded_body (decoded_function_region kernel))
    (argument_environment arguments) (listed_memory entries)=Returned ([],source_final) ->
  owned_source_prepare _ _ _ _ prepared (serial_input values entries)=Returned invocation ->
  run_trace schedule (prepared_initial invocation)=Returned (final,events) -> collective_finished final ->
  byte_memory_equiv (caller_result (serial_input values entries) source_final)
    (caller_result (serial_input values entries) (collective_memory final)).
Proof.
  intros values entries arguments fuel source_final invocation schedule final events Caller Attached Eval Prepared Run Finished.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  pose proof (serial_execution_context_checked _ Launch) as Context.
  destruct (row_value values entries arguments Caller Attached) as [zR [RR Row]].
  destruct (gp_chain_of_eval iw cfg context Context plan _ _ _ _ _ _ _ _ _ _ _ source_check total RR Row Eval) as [s [mid Chain]].
  destruct (obligations values entries arguments invocation zR source_final s mid Caller Attached Prepared RR Row Chain)
    as [Unwritten [Written Active]].
  pose proof Chain as Chain'; destruct Chain' as [_ [_ [_ [_ [_ [S0 [SN _]]]]]]].
  destruct (prepared_initial_facts _ _ _ _ prepared _ _ Prepared) as [_ [Capable _]].
  pose proof (kvalid _ _ Caller Prepared) as Valid.
  destruct (owned_source_prepared_owned_initial _ _ _ _ _ _ _ Prepared) as [Finite [Global Actual]].
  unfold initialize_owned_candidate in Actual.
  destruct (initialize_owned_invocation_memory _ _ _ _ _ _ _ _ _ Actual) as [_ Memory].
  cbn [input_caller serial_input] in Memory.
  unfold invocation_entries, extended_entries in Memory.
  set (initial:=prepared_initial invocation) in *.
  assert (Start:forall id offset, gp_observed entries id ->
    phase_cell (s 0%nat) id offset=phase_cell (collective_memory initial) id offset).
  { intros id offset Observed; rewrite S0, Memory; unfold phase_cell, listed_memory.
    rewrite (lookup_allocation_caller _ _ _ Observed); reflexivity. }
  pose proof (finished_serial_cell_idle initial (kplan initial) Valid Capable _ s (gp_observed entries) Start Unwritten Written Active
    schedule final events) as Cells.
  pose proof (finished_memory initial (kplan initial) Valid Capable schedule final events Run Finished) as Equiv.
  assert (Exec:thread_execution iw cfg context
      (initial_thread_control (decoded_body (decoded_function_region kernel)) (argument_environment arguments))
      (listed_memory entries) ThreadFinished source_final)
    by (eapply eval_region_thread_execution;[exact Eval|reflexivity]).
  pose proof (thread_execution_headers _ _ _ _ _ _ _ Exec) as SourceHeaders.
  apply cells_byte_memory_equiv.
  - intros id; unfold caller_result; cbn [input_caller serial_input].
    destruct (existsb (fun entry => Nat.eqb id (entry_identity entry)) entries) eqn:Observed; [|reflexivity].
    rewrite <-(SourceHeaders id).
    rewrite (byte_memory_equiv_headers _ _ Equiv id), <-(apply_writes_headers (plan_sequence initial (kplan initial))
      (collective_memory initial) id).
    rewrite Memory; unfold listed_memory; rewrite (lookup_allocation_caller _ _ _ Observed); reflexivity.
  - intros id offset; unfold caller_result, phase_cell; cbn [input_caller serial_input].
    destruct (existsb (fun entry => Nat.eqb id (entry_identity entry)) entries) eqn:Observed; [|reflexivity].
    pose proof (Cells id offset Run Finished Observed) as Cell; rewrite SN in Cell; unfold phase_cell in Cell; rewrite Cell;
      reflexivity.
Qed.
End Reduce.
