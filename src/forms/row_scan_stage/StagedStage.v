(** * The staged row scan as an owned execution stage.
    The checked serial source and the prepared staged candidate share their
    parameters. Every prepared invocation has a phase certificate, and every
    finished candidate execution leaves the caller memory a serial source
    execution leaves. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes FloatingBits FloatingMode FloatingCompute FloatingOps
  StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep
  ThreadCorrespondence Interleaving Barrier Invocation StaticScratch StaticAttributions AttributedInvocation NormalizedInvocation
  MemoryEquivalence AddressBinding PhaseAdmission SerialInvocation Trace Progress.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Analyses.correspondence Require Import SourceOwnedScratch.
From Kcert.Analyses Require Import admission.MappedCollectiveAdmission.
From Kcert.Analyses.phases Require Import PhaseRun WordMemory WordCells.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch SourceInputContract SourceAdmission.
From Kcert.Framework Require Import OwnedSourcePreparation OwnedSourceStage OwnedStageRepresentation NumericalExecutionPass.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedValues StagedNext StagedContract SerialScan
  SerialOutcome SerialFinal StagedInitial StagedPool StagedCandidate StagedRefine.
Import ListNotations.
Open Scope Z_scope.

Section Stage.
Variable target:baseline_target.
Variables (source:normalized_module) (selector:kernel_selector) (schema:input_contract_schema).
Variable serial:checked_serial_source target source selector schema.
Variable sshape:staged_shape.
Local Notation R:=(shape_rows_per_block sshape).
Local Notation K:=(shape_chunks sshape).
Local Notation C:=(shape_columns sshape).
Local Notation W:=(s_width sshape).
Local Notation masked:=(shape_masked sshape).
Variables (capacity limit groups:Z) (tiles:nat).
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Variable candidate:normalized_module.
Variable prepared:owned_source_preparation target candidate selector (staged_launch groups).
Local Notation kernel:=(source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation owned_kernel:=(owned_preparation_kernel _ _ _ _ prepared).
Hypothesis source_body:decoded_body (decoded_function_region kernel)=serial_body sshape.
Hypothesis source_parameters:decoded_function_parameters kernel=scan_signature masked capacity.
Hypothesis candidate_body:decoded_body (decoded_function_region owned_kernel)=s_staged_body sshape.
Hypothesis candidate_parameters:decoded_function_parameters owned_kernel=scan_signature masked capacity.
Hypothesis candidate_attributions:decoded_function_attributions owned_kernel=staged_declarations sshape.
Hypothesis schema_ok:scan_schema_ok masked schema capacity limit=true.
Hypothesis index:source_contract_index target=Index64.
Hypothesis alignment:config_alignment (source_contract_memory target) Store32=4.
Hypothesis groups_positive:0<groups.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis pairs_range:(R*K<=64)%nat.
Hypothesis tiles_range:(1<=tiles)%nat.
Hypothesis columns_tiles:C=Z.of_nat tiles*W.
Hypothesis limit_range:0<=limit<=groups*Z.of_nat R.
Hypothesis grid_bound:(groups*Z.of_nat R+1)*(C+W+64)<2^62.
Hypothesis capacity_range:limit*C<=capacity.
Hypothesis capacity_bound:4*capacity<2^63.
Hypothesis operation:shape_operation sshape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits sshape).
Hypothesis square_bound:C*C<2^62.
Hypothesis masked_forward:masked=true -> shape_reverse sshape=false.
Hypothesis masked_chunks:masked=true -> (4*(K/4)=K)%nat.

Lemma columns_positive : 0<C.
Proof. rewrite columns_tiles;unfold s_width;nia. Qed.
Lemma size_bound : limit*C+C<2^62.
Proof. pose proof columns_positive;assert (limit*C<=groups*Z.of_nat R*C) by (apply Z.mul_le_mono_nonneg_r;lia);nia. Qed.

Lemma signature_parameters : forall flag extent,map snd (scan_signature flag extent)=scan_parameters flag extent.
Proof. intros [|] extent;reflexivity. Qed.

(** The caller's arguments, as the candidate's facts need them; an unmasked caller passes no mask, and its mask names the input. *)
Lemma caller_arguments : forall values entries,
  input_contract_valid Index64 (source_contract_memory target) (scan_parameters masked capacity) schema values entries ->
  exists input output input_allocation output_allocation rows mask mask_allocation,
    values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++
      masked_values sshape mask /\
    0<=rows<=limit /\
    view_facts Index64 (source_contract_memory target) (listed_memory entries) input capacity input_allocation /\
    allocation_readable input_allocation=true /\ initialized_bytes input_allocation 0 (4*capacity) /\
    view_facts Index64 (source_contract_memory target) (listed_memory entries) output capacity output_allocation /\
    allocation_writable output_allocation=true /\ view_allocation input<>view_allocation output /\
    allocations_disjoint (listed_memory entries) /\
    (masked=true -> view_facts Index64 (source_contract_memory target) (listed_memory entries) mask (capacity/4) mask_allocation /\
      allocation_readable mask_allocation=true /\ initialized_bytes mask_allocation 0 (4*(capacity/4)) /\
      view_allocation mask<>view_allocation output /\ capacity mod 4=0).
Proof.
  intros values entries Contract.
  destruct (scan_caller_facts Index64 (source_contract_memory target) schema values entries capacity limit masked Contract schema_ok)
    as [input [output [input_allocation [output_allocation [rows [rest [Values [Rest [Input [Readable [Initialized [Output [Writable
      [Separate [Rows Disjoint]]]]]]]]]]]]]]].
  destruct (Bool.bool_dec masked true) as [Masked|Unmasked].
  - destruct (mask_caller_facts Index64 (source_contract_memory target) schema values entries capacity limit masked Contract schema_ok
      input output rows rest Values Masked) as [mask [mask_allocation [Rest_mask Facts]]].
    exists input,output,input_allocation,output_allocation,rows,mask,mask_allocation.
    split;[unfold masked_values;rewrite Masked,Values,Rest_mask;reflexivity|].
    split;[exact Rows|split;[exact Input|split;[exact Readable|split;[exact Initialized|split;[exact Output|split;[exact Writable|
      split;[exact Separate|split;[exact Disjoint|intros _;exact Facts]]]]]]]].
  - apply Bool.not_true_is_false in Unmasked.
    exists input,output,input_allocation,output_allocation,rows,input,input_allocation.
    split;[unfold masked_values;rewrite Unmasked,Values,(Rest Unmasked);reflexivity|].
    split;[exact Rows|split;[exact Input|split;[exact Readable|split;[exact Initialized|split;[exact Output|split;[exact Writable|
      split;[exact Separate|split;[exact Disjoint|intros M;rewrite Unmasked in M;discriminate]]]]]]]].
Qed.

Theorem staged_phase_producer : forall input invocation,
  source_stage_callers _ _ _ _ (SerialSourceStage serial) input ->
  owned_source_prepare _ _ _ _ prepared input=Returned invocation -> phase_source_certificate (prepared_initial invocation).
Proof.
  intros input invocation Caller Prepared.
  destruct Caller as [values [entries [-> [Contract Global]]]].
  unfold decoded_input_contract in Contract;rewrite source_parameters,index,signature_parameters in Contract.
  destruct (caller_arguments values entries Contract) as [input [output [input_allocation [output_allocation [rows [mask [mask_allocation
    [Values [Rows [Input [Readable [Initialized [Output [Writable [Separate [Disjoint Masks]]]]]]]]]]]]]]]].
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global' Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Init.
  rewrite candidate_body,candidate_parameters in Init.
  pose proof columns_positive as Columns.
  assert (Rows_capacity:rows*C<=capacity) by (assert (rows*C<=limit*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
  assert (Mask_facts:masked=true -> view_facts Index64 (source_contract_memory target) (listed_memory entries) mask (capacity/4) mask_allocation)
    by (intros M;exact (proj1 (Masks M))).
  assert (Mask_readable:masked=true -> allocation_readable mask_allocation=true) by (intros M;exact (proj1 (proj2 (Masks M)))).
  assert (Mask_initialized:masked=true -> initialized_bytes mask_allocation 0 (4*(capacity/4)))
    by (intros M;exact (proj1 (proj2 (proj2 (Masks M))))).
  assert (Mask_separate:masked=true -> view_allocation mask<>view_allocation output) by (intros M;exact (proj1 (proj2 (proj2 (proj2 (Masks M)))))).
  assert (Words:masked=true -> capacity mod 4=0) by (intros M;exact (proj2 (proj2 (proj2 (proj2 (Masks M)))))).
  eapply (candidate_certificate sshape (baseline_settings target (staged_launch groups))) with (groups:=groups) (capacity:=capacity)
    (declarations:=decoded_function_attributions owned_kernel)
    (realization:=realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ prepared) _ Finite Global')
    (input:=input) (output:=output) (mask:=mask) (input_allocation:=input_allocation) (output_allocation:=output_allocation)
    (mask_allocation:=mask_allocation) (rows:=rows)
    (tiles:=tiles) (mode:=mode) (code:=code);try eassumption;try lia.
  all:try reflexivity.
  all:try exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
Qed.

Definition staged_owned : admitted_owned_source_stage target source selector schema (SerialSourceStage serial) candidate selector
  (staged_launch groups).
Proof.
  refine {|owned_stage_preparation:=prepared;owned_stage_parameter_preservation:=_;owned_stage_phase_producer:=staged_phase_producer|}.
  unfold source_stage_parameters;rewrite candidate_parameters;symmetry;exact source_parameters.
Defined.

Lemma listed_present : forall entries entry,In entry entries -> exists allocation,listed_memory entries (entry_identity entry)=Some allocation.
Proof.
  induction entries as [|head entries IH];intros entry Inside;[contradiction|].
  unfold listed_memory;cbn;destruct (Nat.eqb (entry_identity entry) (entry_identity head)) eqn:Same;[eexists;reflexivity|].
  destruct Inside as [<-|Inside];[rewrite Nat.eqb_refl in Same;discriminate|exact (IH entry Inside)].
Qed.

Lemma serial_checked_context : check_execution_context Index64
  (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context)=Returned tt.
Proof.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ serial))
    as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
  pose proof (bound_context_execution _ _ _ (serial_context_checked _ Launch)) as Checked.
  unfold source_contract_index in index;rewrite index in Checked;exact Checked.
Qed.

Theorem staged_refines : execution_stage_refines target source candidate selector schema
  (ExistingExecutionStage (SerialSourceStage serial)) (OwnedExecutionStage source selector (SerialSourceStage serial) (staged_launch groups) staged_owned).
Proof.
  intros input memory Caller Outcome.
  cbn [execution_stage_outcome execution_stage_callers] in Caller,Outcome|-*.
  destruct Outcome as [invocation [schedule [final [events [Prepared [Run [Finished Result]]]]]]].
  destruct (source_stage_outcome_exists _ _ _ _ (SerialSourceStage serial) _ Caller) as [source_memory Source].
  pose proof Caller as Caller';destruct Caller' as [values [entries [-> [Contract Global]]]].
  pose proof Contract as Contract_source.
  unfold decoded_input_contract in Contract;rewrite source_parameters,index,signature_parameters in Contract;
    cbn [input_values input_caller serial_input] in Contract.
  pose proof columns_positive as Columns.
  destruct (serial_final sshape (source_contract_memory target) (baseline_launch (selected_contract target)) serial_checked_context
    capacity limit Columns size_bound square_bound capacity_range capacity_bound alignment mode code operation initial_ok
    masked_forward schema schema_ok values entries Contract) as [arguments [source_final [input [output [input_allocation [output_allocation
      [rows [rest [smask_allocation [Attached [Values [Rows [Found_in [Found_out [Separate [Found_mask [Execution Source_final]]]]]]]]]]]]]]]]].
  assert (Source_equiv:byte_memory_equiv (caller_result (serial_input values entries) source_final) source_memory).
  { apply (serial_stage_outcome_matches_execution target source selector schema serial values entries arguments source_final source_memory
      Contract_source Global);[|rewrite index;change (decoded_body (decoded_function_region (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ serial)))) with (decoded_body (decoded_function_region kernel));rewrite source_body;exact Execution|exact Source].
    change (attach_arguments (decoded_function_parameters kernel) values=Returned arguments);rewrite source_parameters;exact Attached. }
  destruct (caller_arguments values entries Contract) as [input' [output' [input_allocation' [output_allocation' [rows' [mask
    [mask_allocation [Values' [Rows' [Input [Readable [Initialized [Output [Writable [Separate' [Disjoint Masks]]]]]]]]]]]]]]]].
  rewrite Values in Values'.
  cbn [app] in Values';injection Values' as E_input E_output E_rows Rest_eq;subst input' output' rows'.
  destruct Input as [Found_in' Input_rest];rewrite Found_in in Found_in';injection Found_in' as <-.
  destruct Output as [Found_out' Output_rest];rewrite Found_out in Found_out';injection Found_out' as <-.
  assert (Input_facts:view_facts Index64 (source_contract_memory target) (listed_memory entries) input capacity input_allocation)
    by (split;[exact Found_in|exact Input_rest]).
  assert (Output_facts:view_facts Index64 (source_contract_memory target) (listed_memory entries) output capacity output_allocation)
    by (split;[exact Found_out|exact Output_rest]).
  (** A masked scan's mask allocation is the serial run's. *)
  assert (Same_mask:masked=true -> smask_allocation=mask_allocation).
  { intros Masked;destruct (Masks Masked) as [[Found_m _] _].
    pose proof (Found_mask Masked) as Found_s;rewrite Rest_eq in Found_s;unfold masked_values,caller_mask in Found_s;rewrite Masked in Found_s.
    rewrite Found_m in Found_s;injection Found_s as <-;reflexivity. }
  destruct (owned_source_prepared_owned_initial _ _ _ _ prepared _ _ Prepared) as [Finite [Global' Init]].
  unfold initialize_owned_candidate,initialize_owned_invocation in Init.
  change (owned_candidate_kernel _ _ _ (owned_preparation_candidate _ _ _ _ prepared)) with owned_kernel in Init.
  rewrite candidate_body,candidate_parameters in Init.
  cbn [owned_source_input input_values input_caller serial_input] in Init.
  assert (Rows_capacity:rows*C<=capacity) by (assert (rows*C<=limit*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia).
  assert (Values_shape:values=[FloatingMemrefBinding Binary32 input;FloatingMemrefBinding Binary32 output;ScalarBinding (Bits Index rows)]++
    masked_values sshape mask) by (rewrite Values,Rest_eq;reflexivity).
  assert (Mask_facts:masked=true -> view_facts Index64 (source_contract_memory target) (listed_memory entries) mask (capacity/4) mask_allocation)
    by (intros M;exact (proj1 (Masks M))).
  assert (Mask_readable:masked=true -> allocation_readable mask_allocation=true) by (intros M;exact (proj1 (proj2 (Masks M)))).
  assert (Mask_initialized:masked=true -> initialized_bytes mask_allocation 0 (4*(capacity/4)))
    by (intros M;exact (proj1 (proj2 (proj2 (Masks M))))).
  assert (Mask_separate:masked=true -> view_allocation mask<>view_allocation output) by (intros M;exact (proj1 (proj2 (proj2 (proj2 (Masks M)))))).
  assert (Words:masked=true -> capacity mod 4=0) by (intros M;exact (proj2 (proj2 (proj2 (proj2 (Masks M)))))).
  set (settings:=baseline_settings target (staged_launch groups)).
  set (realization:=realize_owned_candidate _ _ _ (owned_preparation_candidate _ _ _ _ prepared) entries Finite Global').
  set (instances:=realized_owned_instances _ _ _ realization).
  set (initial:=prepared_initial invocation) in *.
  assert (Finished_memory:byte_memory_equiv (collective_memory final)
    (apply_writes (collective_memory initial) (staged_sequence sshape settings (collective_threads initial) (collective_memory initial) tiles))).
  { eapply (candidate_finished sshape settings) with (groups:=groups) (capacity:=capacity)
      (declarations:=decoded_function_attributions owned_kernel) (realization:=realization) (instances:=instances)
      (input:=input) (output:=output) (mask:=mask) (input_allocation:=input_allocation) (output_allocation:=output_allocation)
      (mask_allocation:=mask_allocation) (rows:=rows)
      (tiles:=tiles) (mode:=mode) (code:=code) (schedule:=schedule) (events:=events);try eassumption;try lia;try reflexivity.
    all:try exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
    }
  set (sequence:=staged_sequence sshape settings (collective_threads initial) (collective_memory initial) tiles) in *.
  assert (Candidate_args:forall g,0<=g<rows*C -> word_at (apply_writes (collective_memory initial) sequence) (view_allocation output) g
    (scan_word sshape settings input_allocation mask_allocation g)).
  { intros g Range.
    eapply (candidate_output_word sshape settings) with (groups:=groups) (capacity:=capacity)
      (declarations:=decoded_function_attributions owned_kernel) (realization:=realization) (instances:=instances)
      (input:=input) (output:=output) (mask:=mask) (input_allocation:=input_allocation) (output_allocation:=output_allocation)
      (mask_allocation:=mask_allocation) (rows:=rows)
      (tiles:=tiles) (mode:=mode) (code:=code);try eassumption;try lia;try reflexivity.
    all:exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)). }
  assert (Agree:byte_memory_equiv (caller_result (serial_input values entries) source_final)
    (caller_result (serial_input values entries) (apply_writes (collective_memory initial) sequence))).
  { apply (caller_results_agree (serial_input values entries) (collective_memory initial) (listed_memory entries)
      (apply_writes (collective_memory initial) sequence) source_final (view_allocation output) (rows*C)
      (scan_word sshape settings input_allocation mask_allocation)).
    - intros id Caller_id.
      pose proof (owned_source_prepared_caller_projection _ _ _ _ prepared _ _ id Prepared) as Same.
      unfold caller_result in Same;cbn [input_caller serial_input] in Same,Caller_id;rewrite Caller_id in Same;exact Same.
    - apply apply_writes_headers.
    - rewrite Source_final;apply apply_writes_headers.
    - intros id offset Caller_id Other.
      eapply (candidate_untouched sshape settings) with (groups:=groups) (capacity:=capacity)
        (declarations:=decoded_function_attributions owned_kernel) (realization:=realization) (instances:=instances)
        (input:=input) (output:=output) (mask:=mask) (input_allocation:=input_allocation) (output_allocation:=output_allocation)
        (mask_allocation:=mask_allocation) (rows:=rows)
        (tiles:=tiles) (mode:=mode) (code:=code);try eassumption;try lia;try reflexivity.
      + exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
      + intros instance Inside Same.
        cbn [input_caller serial_input] in Caller_id;apply existsb_exists in Caller_id as [entry [Entry Id]].
        apply Nat.eqb_eq in Id;subst id.
        destruct (listed_present entries entry Entry) as [allocation Allocation].
        eapply (scratch_not_caller sshape settings) with (instances:=instances) (declarations:=decoded_function_attributions owned_kernel)
          (realization:=realization) (initial:=initial) (input:=input) (output:=output) (mask:=mask) (rows:=rows);try eassumption.
        * exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
        * reflexivity.
        * exact (eq_sym Same).
    - intros id offset Caller_id Other;rewrite Source_final;eapply serial_untouched with (capacity:=capacity) (mask_extent:=capacity/4);
        first[exact Columns|exact Separate|exact Range|(rewrite Found_out;discriminate)|exact masked_forward|exact Other|exact Outside|
          (intros M;rewrite Rest_eq;unfold masked_values,caller_mask;rewrite M;exact (Mask_separate M))|
          (intros M;pose proof (Z.div_mod capacity 4 ltac:(lia));rewrite (Words M) in *;lia)].
    - intros offset Outside.
      eapply (candidate_outside sshape settings) with (groups:=groups) (capacity:=capacity)
        (declarations:=decoded_function_attributions owned_kernel) (realization:=realization) (instances:=instances)
        (input:=input) (output:=output) (mask:=mask) (input_allocation:=input_allocation) (output_allocation:=output_allocation)
        (mask_allocation:=mask_allocation) (rows:=rows)
        (tiles:=tiles) (mode:=mode) (code:=code);try eassumption;try lia;try reflexivity.
      exact (owned_candidate_scratch _ _ _ (owned_preparation_candidate _ _ _ _ prepared)).
    - intros offset Outside;rewrite Source_final;eapply serial_output_outside with (capacity:=capacity) (mask_extent:=capacity/4);
        first[exact Columns|exact Separate|exact Range|(rewrite Found_out;discriminate)|exact masked_forward|exact Other|exact Outside|
          (intros M;rewrite Rest_eq;unfold masked_values,caller_mask;rewrite M;exact (Mask_separate M))|
          (intros M;pose proof (Z.div_mod capacity 4 ltac:(lia));rewrite (Words M) in *;lia)].
    - exact Candidate_args.
    - intros g Range;rewrite Source_final.
      assert (Words_same:forall p,scan_input sshape (fun h=>word_raw (source_contract_memory target) (word_bytes input_allocation h))
        (fun q=>word_raw (source_contract_memory target) (word_bytes mask_allocation q)) p=
        scan_input sshape (fun h=>word_raw (source_contract_memory target) (word_bytes input_allocation h))
        (fun q=>word_raw (source_contract_memory target) (word_bytes smask_allocation q)) p).
      { intros p;destruct (Bool.bool_dec masked true) as [Masked|Unmasked].
        - rewrite (Same_mask Masked);reflexivity.
        - apply Bool.not_true_is_false in Unmasked;rewrite !scan_input_unmasked by exact Unmasked;reflexivity. }
      unfold scan_word;rewrite (scan_raw_ext _ _ _ Words_same).
      eapply serial_output_word with (capacity:=capacity) (mask_extent:=capacity/4);
        first[exact Columns|exact Separate|exact Range|(rewrite Found_out;discriminate)|exact masked_forward|exact Other|exact Outside|
          (intros M;rewrite Rest_eq;unfold masked_values,caller_mask;rewrite M;exact (Mask_separate M))|
          (intros M;pose proof (Z.div_mod capacity 4 ltac:(lia));rewrite (Words M) in *;lia)]. }
  eapply source_stage_outcome_stable;[|exact Source].
  eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Source_equiv|].
  eapply byte_memory_equiv_trans;[exact Agree|].
  eapply byte_memory_equiv_trans;[apply caller_result_equiv,byte_memory_equiv_sym,Finished_memory|].
  eapply byte_memory_equiv_trans;[|exact Result].
  intros id;rewrite (owned_stage_result_retirement_frame _ _ _ _ _ _ _ _ staged_owned _ _ final id Prepared).
  destruct (caller_result _ (collective_memory final) id);[apply allocation_equiv_refl|exact I].
Qed.
End Stage.
