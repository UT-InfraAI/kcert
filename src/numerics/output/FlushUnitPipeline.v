(** * The guard-free TF32 GEMM premises on the output of an exact flushing stage (#1356)

    In a mixed pipeline, a guard-free [contraction.tf32_mma_gemm] stage ([Tf32PipelineStage.tmf_mixed_stage]) has
    the data condition [tmf_premises_hold]: its value premises (finite, below [2^power]) and no-subnormal premises on
    the memory it reads. For a premise on a view that an earlier exact stage writes, the condition is not the
    caller's: [ffp_producer_checkb] (extracted) accepts an exact component whose original source is an exact
    flushing flat stage ([FlushUnitSource.ffx_pipeline_recipe]) and whose output view, a pipeline argument [a], has
    a single extent at most the stage's [count]. Then on every memory the stage's scheduled run leaves, refreshed
    into the caller entries as [mixed_pipeline_outcome] does, every word of [a]'s view is finite, below [2^54] and
    zero or normal ([ffp_established]), so a later stage's value premise of power at least 54 and its no-subnormal
    premise on an argument bound to [a] hold there ([ffp_value_premise_holds], [ffp_normal_premise_holds]).
    Premises on other arguments (the GEMM's weight) stay the caller's. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding ExecutionOutcome FloatingBits FloatingNumericalBudget RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory Invocation
 SerialInvocation LaunchContext.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import memory.InitializedCallerTransport readonly.ReadonlyAllocationLocalTransport.
From Kcert.Analyses.samefusion Require Import SameIndexLoop.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi
 SourceSubgroupAdmission SourcePipeline SourceMixedPipeline.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
From Kcert.Core Require Import MixedSourcePipeline.
From Kcert.Numerics.output Require Import WgmmaConvPremiseRange FlushUnitSource.
Import ListNotations.
Open Scope nat_scope.

Definition ffp_extent (values:list runtime_binding) argument : option Z :=
  match argument_view values argument with
  | Some view=>match view_extents view with [extent]=>Some extent | _=>None end
  | None=>None end.
Definition ffp_count (arguments:list runtime_binding) position : option Z :=
  match nth_error arguments position with Some (ScalarBinding v)=>Some (loop_value Index64 v) | _=>None end.

(** The pipeline argument whose words the exact flushing component [producer] establishes. *)
Definition ffp_producer_checkb target (producer:source_mixed_pipeline_component target) values : option nat :=
  let bindings:=pipeline_arguments _ (mixed_pipeline_component producer) in
  match mixed_pipeline_policy producer,ffx_pipeline_recipe target (mixed_pipeline_component producer) with
  | PipelineExactPolicy,Some (_,(countp,outputp))=>
    match wcr_binding bindings outputp,bind_pipeline_arguments bindings values with
    | Some a,Some args=>match ffp_count args countp,ffp_extent values a with
      | Some count,Some extent=>if (extent<=?count)%Z then Some a else None
      | _,_=>None end
    | _,_=>None end
  | _,_=>None end.
(** The argument [position] of [consumer] is bound to that pipeline argument. *)
Definition ffp_establishedb target (producer consumer:source_mixed_pipeline_component target) values position : bool :=
  match ffp_producer_checkb target producer values,wcr_binding (pipeline_arguments _ (mixed_pipeline_component consumer)) position with
  | Some a,Some a'=>Nat.eqb a a'
  | _,_=>false end.

Lemma ffp_premise_word_agree : forall iw cfg ctx first second view index,
  one_allocation_agreement first second (view_allocation view) ->
  premise_word iw cfg ctx first view index=premise_word iw cfg ctx second view index.
Proof.
  intros iw cfg ctx first second view index Agree;unfold premise_word.
  rewrite (runtime_load_one_allocation _ _ _ first second);[reflexivity|].
  intros v Layout;cbn in Layout;injection Layout as <-;exact Agree.
Qed.

Theorem ffp_established : forall target producer values args entries middle a,
  ffp_producer_checkb target producer values=Some a ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component producer)) values=Some args ->
  pipeline_component_callers target (mixed_pipeline_component producer) args entries ->
  pipeline_component_outcome target true (mixed_pipeline_component producer) args entries middle ->
  forall view index raw,argument_view values a=Some view ->
  premise_word (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory (refreshed_entries middle entries))
    view index=Some raw ->
  value_premise_wordb 54 raw=true /\ normal_premise_wordb raw=true.
Proof.
  intros target producer values args entries middle a Checked Bound Caller Result view index raw View Word.
  unfold ffp_producer_checkb in Checked.
  destruct (mixed_pipeline_policy producer);try discriminate.
  destruct (ffx_pipeline_recipe target (mixed_pipeline_component producer)) as [[tail [countp outputp]]|] eqn:Recipe;
    [|discriminate].
  destruct (wcr_binding _ outputp) as [a'|] eqn:Binding;[|discriminate].
  rewrite Bound in Checked.
  destruct (ffp_count args countp) as [count|] eqn:Count;[|discriminate].
  destruct (ffp_extent values a') as [extent|] eqn:Extent;[|discriminate].
  destruct (Z.leb_spec extent count) as [Le|];[|discriminate].
  injection Checked as ->.
  pose proof (pipeline_component_input_check _ _ _ _ Caller) as Input.
  destruct (ffx_source_words target (pipeline_session _ (mixed_pipeline_component producer)) tail countp outputp args entries
    Recipe Input) as [final [output_view [hv [Index [Execute [Output [CountAt [Listed Words]]]]]]]].
  rewrite (wcr_bind_view _ _ _ _ _ Bound Binding),View in Output;injection Output as <-.
  unfold ffp_count in Count;rewrite CountAt in Count;injection Count as <-.
  unfold ffp_extent in Extent;rewrite View in Extent.
  destruct (view_extents view) as [|e [|]] eqn:Extents;try discriminate;injection Extent as <-.
  pose proof (premise_word_in_extent _ _ _ _ _ _ _ _ Word Extents) as InExtent.
  pose proof (pipeline_component_exact _ _ _ _ _ Caller Result) as Original.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ Caller Original) as Extension.
  pose proof (ttx_outcome_execute _ _ _ _ _ _ Caller Execute Original) as Source.
  pose proof (refreshed_memory_equiv _ _ Extension) as Refreshed.
  destruct (Listed ltac:(lia)) as [allocation Present].
  rewrite Index in Word.
  rewrite (ffp_premise_word_agree _ _ _ _ final view index) in Word.
  - exact (Words index raw ltac:(lia) Word).
  - eapply ttx_agree_trans;[apply ttx_equiv_agree;exact Refreshed|].
    eapply ttx_agree_trans;[apply ttx_equiv_agree;apply byte_memory_equiv_sym;exact Source|].
    exact (ttx_caller_result_agree _ _ _ _ _ Present).
Qed.

Lemma ffp_power_mono : forall power raw,(54<=power)%Z -> value_premise_wordb 54 raw=true -> value_premise_wordb power raw=true.
Proof.
  intros power raw Power Word;unfold value_premise_wordb in *.
  destruct (floating_finite_units Binary32 raw) as [units|];[|discriminate].
  apply Z.ltb_lt in Word;apply Z.ltb_lt.
  assert (2^(54+149)<=2^(power+149))%Z by (apply Z.pow_le_mono_r;lia).
  lia.
Qed.

(** ** The consumer's premises on the established argument *)
Theorem ffp_value_premise_holds : forall target producer consumer values args cargs entries middle premise,
  ffp_establishedb target producer consumer values (premise_argument premise)=true ->
  (54<=premise_magnitude_power premise)%Z ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component producer)) values=Some args ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component consumer)) values=Some cargs ->
  pipeline_component_callers target (mixed_pipeline_component producer) args entries ->
  pipeline_component_outcome target true (mixed_pipeline_component producer) args entries middle ->
  (exists view,argument_view cargs (premise_argument premise)=Some view) ->
  value_premise_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory (refreshed_entries middle entries))
    cargs premise.
Proof.
  intros target producer consumer values args cargs entries middle premise Established Power Bound CBound Caller Result
    [view View].
  unfold ffp_establishedb in Established.
  destruct (ffp_producer_checkb target producer values) as [a|] eqn:Checked;[|discriminate].
  destruct (wcr_binding _ (premise_argument premise)) as [a'|] eqn:Binding;[|discriminate].
  apply Nat.eqb_eq in Established;subst a'.
  exists view;split;[exact View|].
  rewrite (wcr_bind_view _ _ _ _ _ CBound Binding) in View.
  intros index raw Word.
  apply ffp_power_mono;[exact Power|].
  exact (proj1 (ffp_established _ _ _ _ _ _ _ Checked Bound Caller Result view index raw View Word)).
Qed.
Theorem ffp_normal_premise_holds : forall target producer consumer values args cargs entries middle premise,
  ffp_establishedb target producer consumer values (normal_premise_argument premise)=true ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component producer)) values=Some args ->
  bind_pipeline_arguments (pipeline_arguments _ (mixed_pipeline_component consumer)) values=Some cargs ->
  pipeline_component_callers target (mixed_pipeline_component producer) args entries ->
  pipeline_component_outcome target true (mixed_pipeline_component producer) args entries middle ->
  (exists view,argument_view cargs (normal_premise_argument premise)=Some view) ->
  normal_premise_valid (source_contract_index target) (source_contract_memory target)
    (execution_access_context (source_subgroup_context target)) (listed_memory (refreshed_entries middle entries))
    cargs premise.
Proof.
  intros target producer consumer values args cargs entries middle premise Established Bound CBound Caller Result
    [view View].
  unfold ffp_establishedb in Established.
  destruct (ffp_producer_checkb target producer values) as [a|] eqn:Checked;[|discriminate].
  destruct (wcr_binding _ (normal_premise_argument premise)) as [a'|] eqn:Binding;[|discriminate].
  apply Nat.eqb_eq in Established;subst a'.
  exists view;split;[exact View|].
  rewrite (wcr_bind_view _ _ _ _ _ CBound Binding) in View.
  intros index raw Word.
  exact (proj2 (ffp_established _ _ _ _ _ _ _ Checked Bound Caller Result view index raw View Word)).
Qed.
