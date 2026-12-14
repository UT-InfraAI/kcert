(** Bind the phase machines and the finisher in launch order. The checked
    producer and consumer refer to one pipeline argument for each phase. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory MemoryEquivalence MemoryTotality Tf32ConvContraction WgmmaConvContraction.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.numerics Require Import PolicyOperations.
From Kcert.Spec.target Require Import HardwareArithmetic Tf32Numerics WgmmaTf32Numerics.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin I32SubgroupMemory.
From Kcert.Analyses.memory Require Import InitializedCallerTransport.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.correspondence Require Import ActualReachableInputAllocations.
From Kcert.Analyses.tf32conv Require Import Tf32ConvRecipe CompactVolumeSource.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics Tf32ConvNumerics.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.warpfold Require Import WarpFoldNative.
From Kcert.Emit Require Import CompactVolumeChannelGate CompactVolumePlan WgmmaConvPrinter WgmmaConvFoldPlan Tf32ConvPlan.
From Kcert.Framework Require Import SourceInputContract SourceApi SourcePipeline SourcePipelineFusion SourceMixedPipeline SourceSubgroupAdmission.
From Kcert.Core Require Import CompactVolumeBinding WgmmaRnaGroupNormSource.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactFinishCaller CompactMixedFinish CompactMixedPhase CompactNativeRun CompactPhaseWord CompactTailAddress CompactTailPixel CompactTailProducer.
Import ListNotations.
Local Open Scope nat_scope.

Record l49_checked_phase target := {
  l49_checked_phase_component:source_pipeline_component target;
  l49_checked_phase_binding:cvb_phase;
  l49_checked_phase_recipe:wcv_source_recipe;
  l49_checked_phase_ready:l49_phase_ready target l49_checked_phase_component
    (cvb_phase_plan l49_checked_phase_binding) l49_checked_phase_recipe;
  l49_checked_phase_output_binding:
    wgn_pointer_arg (pipeline_arguments _ l49_checked_phase_component) (tgr_output_position (wcv_dense l49_checked_phase_recipe))=
      Some (cvb_phase_output l49_checked_phase_binding);
  l49_checked_phase_rows_binding:
    nth_error (pipeline_arguments _ l49_checked_phase_component) (tgr_rows_position (wcv_dense l49_checked_phase_recipe))=
      Some (cvb_phase_rows l49_checked_phase_binding)
}.
Arguments l49_checked_phase_component {target}.
Arguments l49_checked_phase_binding {target}.
Arguments l49_checked_phase_recipe {target}.
Arguments l49_checked_phase_ready {target}.
Arguments l49_checked_phase_output_binding {target}.
Arguments l49_checked_phase_rows_binding {target}.

Definition l49_checked_phase_plan target (checked:l49_checked_phase target) := cvb_phase_plan (l49_checked_phase_binding checked).
Definition l49_checked_phase_stage params native target (checked:l49_checked_phase target) :=
  l49_mixed_phase params native target (l49_checked_phase_component checked) (l49_checked_phase_plan target checked)
    (l49_checked_phase_recipe checked).

Lemma l49_checked_phase_index_width : forall target (checked:l49_checked_phase target), source_contract_index target=Index64.
Proof.
  intros target checked. destruct (l49_checked_phase_ready checked) as (function & sites & aligned & Native & _).
  destruct (wcv_native_plan_sound _ _ _ _ _ _ _ _ Native) as [_ [Origin _]].
  unfold tg_origin_matchesb in Origin.
  destruct (subgroup_origin_index (source_api_native_origin target (pipeline_session _ (l49_checked_phase_component checked))))
    eqn:Width;[discriminate|exact Width].
Qed.

Lemma l49_native_plan_positions : forall original bits flags aligned sites function plan recipe,
  wcv_native_plan_of (Some original) bits flags aligned sites function=Some (plan,recipe) ->
  wcp_output_position plan=tgr_output_position (wcv_dense recipe) /\
  wcp_rows_position plan=tgr_rows_position (wcv_dense recipe).
Proof.
  intros original bits flags aligned sites function plan recipe Native. unfold wcv_native_plan_of in Native.
  destruct (wcm_request function) as [[|]|];[|discriminate|discriminate].
  destruct (wf_launch_dimensions function) as [[block grid]|];[|discriminate].
  destruct (wcv_check_recipe function) as [found|];[|discriminate].
  repeat match type of Native with context[tc_parameter_extent ?f ?n]=>
    destruct (tc_parameter_extent f n);[|discriminate] end.
  destruct (_ && existsb _ sites);[|discriminate]. injection Native as <- <-.
  now split.
Qed.

Lemma l49_phase_of_recognition : forall target component ordinal binding,
  cvb_recognize_phase target component ordinal=Some binding ->
  exists checked:l49_checked_phase target,
    l49_checked_phase_component checked=component /\ l49_checked_phase_binding checked=binding.
Proof.
  intros target component ordinal binding Recognized.
  destruct (cvb_recognize_phase_source _ _ _ _ Recognized)
    as (virtual & sites & aligned & recipe & Selected & Bounds & Alignment & Ordinal & Output & Rows).
  pose proof (l49_phase_ready_of_module_plan target component (132,320)%Z (cvb_phase_source binding)
    virtual sites aligned (cvb_phase_plan binding) recipe Bounds Alignment Selected) as Ready.
  destruct Ready as (function & a & b & Native & SourceBounds & SourceAlign).
  destruct (l49_native_plan_positions _ _ _ _ _ _ _ _ Native) as [OutPosition RowsPosition].
  rewrite OutPosition in Output. rewrite RowsPosition in Rows.
  assert (Ready:l49_phase_ready target component (cvb_phase_plan binding) recipe).
  { exists function,a,b. now split;[|split]. }
  exists {|l49_checked_phase_component:=component;l49_checked_phase_binding:=binding;l49_checked_phase_recipe:=recipe;
    l49_checked_phase_ready:=Ready;l49_checked_phase_output_binding:=Output;l49_checked_phase_rows_binding:=Rows|}.
  now split.
Qed.

Theorem l49_phases_of_recognition : forall target components ordinals bindings,
  cvb_recognize_phases target components ordinals=Some bindings ->
  exists checked:list(l49_checked_phase target),
    map l49_checked_phase_component checked=components /\ map l49_checked_phase_binding checked=bindings.
Proof.
  intros target components. induction components as [|component rest IH];intros [|ordinal ordinals] bindings Recognized;
    cbn [cvb_recognize_phases] in Recognized;try discriminate.
  - injection Recognized as <-. exists []. now split.
  - destruct (cvb_recognize_phase target component ordinal) as [binding|] eqn:First;[|discriminate].
    destruct (cvb_recognize_phases target rest ordinals) as [following|] eqn:Tail;[|discriminate].
    injection Recognized as <-.
    destruct (l49_phase_of_recognition _ _ _ _ First) as [head [Head Bound]].
    destruct (IH _ _ Tail) as [checked [Components Bindings]].
    exists (head::checked). cbn [map]. now rewrite Head,Bound,Components,Bindings.
Qed.

Definition l49_checked_volume_stages params native target checked finish :=
  map (l49_checked_phase_stage params native target) checked++[l49_mixed_finish target finish].

Theorem l49_checked_volume_stage_binding : forall params native target components finish binding,
  fp32_hardware_documented (config_hardware (source_contract_memory target)) ->
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  cvb_bind_volume target components finish=Some binding ->
  exists checked,
    map l49_checked_phase_component checked=components /\ map l49_checked_phase_binding checked=cvb_phases binding /\
    Forall (mixed_stage_sound target) (l49_checked_volume_stages params native target checked finish) /\
    Forall (mixed_stage_progress target) (l49_checked_volume_stages params native target checked finish).
Proof.
  intros params native target components finish binding Documented Profile Native Responds Bound.
  destruct (cvb_bind_volume_sound _ _ _ _ Bound) as (_ & _ & Phases & Finish & _ & first & rest & Nonempty & _).
  destruct (l49_phases_of_recognition _ _ _ _ Phases) as [checked [Components Bindings]].
  assert (Width:source_contract_index target=Index64).
  { destruct checked as [|head tail];[rewrite Nonempty in Bindings;discriminate|]. exact (l49_checked_phase_index_width _ head). }
  destruct (cvb_recognize_finish_source _ _ _ _ Finish) as (Source & _ & _ & _ & function & sites & Single & _ & Gate).
  destruct (vcc_source_gate_sound _ _ _ _ Gate) as [_ [_ [Match _]]].
  assert (Ready:l49_finish_ready target finish).
  { split;[exact Width|]. exists function. now rewrite <-Source. }
  exists checked. split;[exact Components|]. split;[exact Bindings|].
  unfold l49_checked_volume_stages. split;apply Forall_app;split.
  - apply Forall_forall. intros stage Member. apply in_map_iff in Member as [phase [<- _]].
    unfold l49_checked_phase_stage. apply l49_mixed_phase_sound;try assumption. exact (l49_checked_phase_ready phase).
  - constructor;[now apply l49_mixed_finish_sound|constructor].
  - apply Forall_forall. intros stage Member. apply in_map_iff in Member as [phase [<- _]].
    unfold l49_checked_phase_stage. apply l49_mixed_phase_progress;try assumption. exact (l49_checked_phase_ready phase).
  - constructor;[apply l49_mixed_finish_progress|constructor].
Qed.

Lemma l49_checked_volume_components : forall params native target checked finish,
  mixed_components target (l49_checked_volume_stages params native target checked finish)=map l49_checked_phase_component checked++[finish].
Proof. intros. unfold l49_checked_volume_stages,mixed_components. now rewrite map_app,map_map. Qed.

Lemma l49_bind_pointer_view : forall bindings values arguments position slot,
  bind_pipeline_arguments bindings values=Some arguments -> wgn_pointer_arg bindings position=Some slot ->
  argument_view arguments position=argument_view values slot.
Proof.
  intros bindings values arguments position slot Bound Pointer. unfold wgn_pointer_arg in Pointer.
  destruct (nth_error bindings position) as [[actual|index]|] eqn:At;try discriminate. injection Pointer as <-.
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Bound At) as Argument.
  unfold argument_view. now rewrite Argument.
Qed.

Record l49_phase_publication_memory := {
  l49_published_view:memref_descriptor;
  l49_published_initial:byte_memory;
  l49_published_allocation:byte_allocation;
  l49_published_log:list (nat*Z)
}.
Definition l49_published_id phase := view_allocation (l49_published_view phase).
Definition l49_published_memory cfg phase := wp_log_memory cfg (l49_published_initial phase) (l49_published_view phase)
  (l49_published_allocation phase) (l49_published_log phase).

Inductive l49_phase_memory_trace cfg : list l49_phase_publication_memory -> byte_memory -> byte_memory -> Prop :=
| L49PhaseMemoryEnd : forall memory, l49_phase_memory_trace cfg [] memory memory
| L49PhaseMemoryStep : forall phase rest next final,
    byte_memory_equiv next (l49_published_memory cfg phase) ->
    l49_phase_memory_trace cfg rest next final ->
    l49_phase_memory_trace cfg (phase::rest) (l49_published_initial phase) final.

Lemma l49_phase_preserves_other : forall cfg phase after id,
  byte_memory_equiv after (l49_published_memory cfg phase) -> id<>l49_published_id phase ->
  one_allocation_agreement after (l49_published_initial phase) id.
Proof.
  intros cfg phase after id Result Apart. specialize (Result id).
  unfold one_allocation_agreement,l49_published_memory,wp_log_memory,subgroup_output_memory in *.
  rewrite replace_allocation_other in Result by exact Apart. exact Result.
Qed.

Lemma l49_phase_trace_frame : forall cfg phases initial final id,
  l49_phase_memory_trace cfg phases initial final -> ~In id (map l49_published_id phases) ->
  one_allocation_agreement final initial id.
Proof.
  intros cfg phases initial final id Trace. induction Trace as [memory|phase rest next final Result Trace IH];intro NotWritten.
  - apply byte_memory_equiv_refl.
  - cbn [map] in NotWritten.
    eapply one_allocation_agreement_trans.
    + apply IH. intro H. apply NotWritten. now right.
    + apply (l49_phase_preserves_other _ _ _ _ Result). intro H;apply NotWritten;left;now symmetry.
Qed.

Theorem l49_phase_publications_remain_visible : forall cfg phases initial final,
  l49_phase_memory_trace cfg phases initial final -> NoDup (map l49_published_id phases) ->
  forall phase,In phase phases -> one_allocation_agreement final (l49_published_memory cfg phase) (l49_published_id phase).
Proof.
  intros cfg phases initial final Trace.
  induction Trace as [memory|phase rest next final Effect Trace IH];intros Unique current Member;[contradiction|].
  cbn [map] in Unique. apply NoDup_cons_iff in Unique as [Separate Rest].
  destruct Member as [<-|Later];[|now apply IH].
  eapply one_allocation_agreement_trans;[exact (l49_phase_trace_frame _ _ _ _ _ Trace Separate)|].
  apply Effect.
Qed.

Definition l49_bound_publication params target values (phase:l49_checked_phase target) published :=
  argument_view values (cvb_phase_output (l49_checked_phase_binding phase))=Some (l49_published_view published) /\
  exists rows input weight,
    wgn_bound_index values (cvb_phase_rows (l49_checked_phase_binding phase))=Some (Z.of_nat rows) /\
    l49_phase_covered rows (l49_published_log published) /\
    let shape:=wcp_shape (l49_checked_phase_plan target phase) in
    let cfg:=source_contract_memory target in let ctx:=source_subgroup_context target in
    let memory:=l49_published_initial published in
    forall index word,In (index,word) (l49_published_log published) ->
      l49_log_word_related params shape (l49_phase_padded shape) rows
        (tc_view_words cfg ctx memory weight) (tc_view_words cfg ctx memory input) index word.

Lemma l49_bind_index_value : forall bindings values arguments position binding integer,
  bind_pipeline_arguments bindings values=Some arguments -> nth_error bindings position=Some binding ->
  nth_error arguments position=Some (ScalarBinding (Bits Index integer)) ->
  wgn_bound_index values binding=Some integer.
Proof.
  intros bindings values arguments position binding integer Bound At Value.
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Bound At) as Argument.
  unfold wgn_bound_index. cbn [bind_pipeline_arguments]. rewrite Value in Argument.
  destruct binding as [slot|constant];cbn [pipeline_argument_value] in Argument.
  - now rewrite <-Argument.
  - inversion Argument. reflexivity.
Qed.

Theorem l49_volume_chain_phase_trace : forall params native target checked finish values arguments entries result,
  source_pipeline_arguments target (map l49_checked_phase_component checked++[finish]) values=Some arguments ->
  mixed_pipeline_chain target (l49_checked_volume_stages params native target checked finish) arguments entries result ->
  exists publications finisher_arguments finisher_entries,
    Forall2 (l49_bound_publication params target values) checked publications /\
    l49_phase_memory_trace (source_contract_memory target) publications (listed_memory entries) (listed_memory finisher_entries) /\
    bind_pipeline_arguments (pipeline_arguments _ finish) values=Some finisher_arguments /\
    mixed_pipeline_chain target [l49_mixed_finish target finish] [finisher_arguments] finisher_entries result.
Proof.
  intros params native target checked. induction checked as [|phase rest IH];intros finish values arguments entries result Bound Chain.
  - cbn [map app source_pipeline_arguments] in Bound.
    destruct (bind_pipeline_arguments (pipeline_arguments _ finish) values) as [finisher|] eqn:Finish;[|discriminate].
    injection Bound as <-. exists [],finisher,entries. split;[constructor|]. split;[constructor|]. now split.
  - cbn [map app source_pipeline_arguments] in Bound.
    destruct (bind_pipeline_arguments (pipeline_arguments _ (l49_checked_phase_component phase)) values) as [producer|] eqn:Producer;
      [|discriminate].
    destruct (source_pipeline_arguments target (map l49_checked_phase_component rest++[finish]) values) as [later|]
      eqn:Later;[|discriminate]. injection Bound as <-.
    change (mixed_pipeline_chain target (l49_checked_phase_stage params native target phase::
      l49_checked_volume_stages params native target rest finish) (producer::later) entries result) in Chain.
    inversion Chain as [|stage following actual actual_later start source middle final Caller Source Related Extension Remaining];subst.
    destruct (IH finish values _ _ _ Later Remaining) as (publications & finisher & finisher_entries & Outputs & Trace & Binds & Finish).
    cbn [l49_checked_phase_stage l49_mixed_phase mixed_stage_relation] in Related.
    destruct Related as (rows & output & input & weight & env & allocation & log & Views & Present & Original & Observed & Coverage & Numbers).
    unfold tg_stage_views in Views. destruct Views as (RowAt & InputAt & WeightAt & OutAt).
    set (published:={| l49_published_view:=output;l49_published_initial:=listed_memory entries;
      l49_published_allocation:=allocation;l49_published_log:=log |}).
    exists (published::publications),finisher,finisher_entries. split.
    + constructor;[|exact Outputs]. unfold l49_bound_publication. split.
      * rewrite <-(l49_bind_pointer_view _ _ _ _ _ Producer (l49_checked_phase_output_binding phase)). exact OutAt.
      * exists rows,input,weight. split.
        -- exact (l49_bind_index_value _ _ _ _ _ _ Producer (l49_checked_phase_rows_binding phase) RowAt).
        -- now split.
    + split;[|now split]. eapply L49PhaseMemoryStep;[|exact Trace].
      eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact Extension|exact Observed].
Qed.

Lemma l49_allocation_ids_member : forall values slots ids slot view,
  cvb_allocation_ids values slots=Some ids -> In slot slots -> argument_view values slot=Some view ->
  In (view_allocation view) ids.
Proof.
  intros values slots. induction slots as [|head tail IH];intros ids slot view Checked Member View;[contradiction|].
  cbn [cvb_allocation_ids] in Checked. destruct (argument_view values head) as [first|] eqn:Found;[|discriminate].
  destruct (cvb_allocation_ids values tail) as [rest|] eqn:Others;[|discriminate]. injection Checked as <-.
  destruct Member as [->|Later].
  - rewrite View in Found. injection Found as <-. now left.
  - right. eapply IH;[reflexivity|exact Later|exact View].
Qed.

Lemma l49_allocation_ids_disjoint : forall values slots ids first second view other,
  cvb_allocation_ids values slots=Some ids -> NoDup ids -> In first slots -> In second slots -> first<>second ->
  argument_view values first=Some view -> argument_view values second=Some other -> view_allocation view<>view_allocation other.
Proof.
  intros values slots. induction slots as [|head tail IH];intros ids first second view other Checked Unique A B Distinct View Other;
    [contradiction|].
  cbn [cvb_allocation_ids] in Checked. destruct (argument_view values head) as [h|] eqn:Found;[|discriminate].
  destruct (cvb_allocation_ids values tail) as [rest|] eqn:Others;[|discriminate]. injection Checked as <-.
  apply NoDup_cons_iff in Unique as [NoHead NoTail].
  destruct A as [<-|A],B as [<-|B];[contradiction| | |].
  - rewrite View in Found. injection Found as ->. intro Same. apply NoHead. rewrite Same. eapply l49_allocation_ids_member;eassumption.
  - rewrite Other in Found. injection Found as ->. intro Same. apply NoHead. rewrite <-Same. eapply l49_allocation_ids_member;eassumption.
  - exact (IH rest first second view other eq_refl NoTail A B Distinct View Other).
Qed.

Lemma l49_related_member_right : forall (A B:Type) (related:A->B->Prop) first second value,
  Forall2 related first second -> In value second -> exists input,In input first /\ related input value.
Proof.
  intros A B related first second value Related. induction Related as [|a b rest following Head Tail IH];intro Member;
    [contradiction|]. destruct Member as [<-|Member];[exists a;split;[now left|assumption]|].
  destruct (IH Member) as [input [At Evidence]]. exists input. now split;[right|].
Qed.

Theorem l49_checked_publications_disjoint : forall params target components finish binding checked publications values entries,
  cvb_bind_volume target components finish=Some binding -> cvb_caller_check binding values entries=true ->
  map l49_checked_phase_binding checked=cvb_phases binding ->
  Forall2 (l49_bound_publication params target values) checked publications -> NoDup (map l49_published_id publications).
Proof.
  intros params target components finish binding checked publications values entries Bound Caller Checked Publications.
  destruct (cvb_caller_check_allocations _ _ _ Caller) as [ids [Allocs Disjoint]].
  destruct (cvb_bind_volume_input_list _ _ _ _ Bound) as [input Inputs].
  destruct (cvb_bind_volume_sound _ _ _ _ Bound) as (_ & _ & _ & _ & Unique & _).
  assert (Positions:NoDup (map (fun phase=>cvb_phase_output (l49_checked_phase_binding phase)) checked)).
  { rewrite <-map_map,Checked. rewrite Inputs in Unique. apply NoDup_cons_iff in Unique as [_ Unique].
    eapply NoDup_app_remove_r. eapply NoDup_app_remove_l. exact Unique. }
  assert (Member:forall phase,In phase checked -> In (cvb_phase_output (l49_checked_phase_binding phase)) (cvb_inputs binding)).
  { intros phase At. rewrite Inputs. right. apply in_or_app. right. apply in_or_app. left.
    rewrite <-Checked. apply in_map. now apply in_map. }
  clear Checked. induction Publications as [|phase effect phases rest [Pointer _] Related IH];[constructor|].
  cbn [map] in *. apply NoDup_cons_iff in Positions as [NotWritten Remaining]. constructor.
  - intro Alias. apply in_map_iff in Alias as [other [Equal Present]].
    destruct (l49_related_member_right _ _ _ _ _ _ Related Present) as [producer [Earlier [Other _]]].
    assert (Different:cvb_phase_output (l49_checked_phase_binding phase)<>cvb_phase_output (l49_checked_phase_binding producer)).
    { intro Same. apply NotWritten. rewrite Same.
      exact (in_map (fun p:l49_checked_phase target=>cvb_phase_output (l49_checked_phase_binding p)) phases producer Earlier). }
    apply (l49_allocation_ids_disjoint _ _ _ _ _ _ _ Allocs Disjoint (Member phase (or_introl eq_refl))
      (Member producer (or_intror Earlier)) Different Pointer Other).
    symmetry. exact Equal.
  - apply IH;[exact Remaining|]. intros producer Earlier. apply Member. now right.
Qed.

Lemma l49_related_index_right : forall (A B:Type) (related:A->B->Prop) first second position value,
  Forall2 related first second -> nth_error second position=Some value ->
  exists input,nth_error first position=Some input /\ related input value.
Proof.
  intros A B related first second position value Related. revert position.
  induction Related as [|head out rest others Here Later IH];intros [|position] At;try discriminate.
  - cbn in At. injection At as <-. now exists head.
  - exact (IH position At).
Qed.

Theorem l49_checked_volume_finisher_inputs : forall params native target components checked finish binding values arguments entries result,
  cvb_bind_volume target components finish=Some binding -> cvb_caller_check binding values entries=true ->
  map l49_checked_phase_component checked=components -> map l49_checked_phase_binding checked=cvb_phases binding ->
  source_pipeline_arguments target (components++[finish]) values=Some arguments ->
  mixed_pipeline_chain target (l49_checked_volume_stages params native target checked finish) arguments entries result ->
  exists publications finisher_arguments finisher_entries,
    length publications=8 /\
    mixed_pipeline_chain target [l49_mixed_finish target finish] [finisher_arguments] finisher_entries result /\
    bind_pipeline_arguments (pipeline_arguments _ finish) values=Some finisher_arguments /\
    forall ordinal publication,nth_error publications ordinal=Some publication ->
      argument_view finisher_arguments ordinal=Some (l49_published_view publication) /\
      one_allocation_agreement (listed_memory finisher_entries)
        (l49_published_memory (source_contract_memory target) publication) (l49_published_id publication) /\
      exists checked_phase, nth_error checked ordinal=Some checked_phase /\
        l49_bound_publication params target values checked_phase publication.
Proof.
  intros params native target components checked finish binding values arguments entries result Bound Caller Components Phases BoundArgs Chain.
  destruct (cvb_bind_volume_sound _ _ _ _ Bound) as (_ & _ & Recognized & Finish & _ & _).
  destruct (cvb_recognize_phases_count _ _ _ _ Recognized) as [Count _]. rewrite length_seq in Count.
  rewrite <-Components in BoundArgs.
  destruct (l49_volume_chain_phase_trace _ _ _ _ _ _ _ _ _ BoundArgs Chain)
    as (publications & finisher_arguments & finisher_entries & Related & Trace & Binds & Tail).
  pose proof (l49_checked_publications_disjoint _ _ _ _ _ _ _ _ _ Bound Caller Phases Related) as Disjoint.
  pose proof (Forall2_length Related) as Length. rewrite <-Phases,length_map in Count.
  assert (PublicationCount:length publications=8) by (rewrite <-Length;exact Count).
  exists publications,finisher_arguments,finisher_entries. split;[exact PublicationCount|]. split;[exact Tail|]. split;[exact Binds|].
  intros ordinal publication Member.
  destruct (l49_related_index_right _ _ _ _ _ _ _ Related Member) as [phase [At Published]].
  assert (Within:ordinal<8).
  { assert (Found:ordinal<length publications) by (apply nth_error_Some;congruence). lia. }
  assert (BoundPhase:nth_error (cvb_phases binding) ordinal=Some (l49_checked_phase_binding phase)) by
    (rewrite <-Phases,nth_error_map,At;reflexivity).
  pose proof (cvb_recognize_finish_reads_phase _ _ _ _ _ _ Finish Within BoundPhase) as Reader.
  split.
  - rewrite (l49_bind_pointer_view _ _ _ _ _ Binds Reader). exact (proj1 Published).
  - split.
    + eapply l49_phase_publications_remain_visible;[exact Trace|exact Disjoint|].
      eapply nth_error_In;exact Member.
    + exists phase. now split.
Qed.

Lemma l49_bound_index_argument : forall values binding integer,
  wgn_bound_index values binding=Some integer ->
  pipeline_argument_value binding values=Some (ScalarBinding (Bits Index integer)).
Proof.
  intros values [slot|constant] integer Bound;
    unfold wgn_bound_index in Bound;unfold pipeline_argument_value;cbn [bind_pipeline_arguments] in Bound.
  - destruct (nth_error values slot) as [[[kind word|]| | |]|];try discriminate.
    destruct kind;cbn in Bound;[discriminate|]. now injection Bound as ->.
  - now injection Bound as ->.
Qed.

(** The ordinary caller and the volume check imply the finisher layout and
    activity witness even before choosing the nonlinear arithmetic condition. *)
Theorem l49_checked_finisher_caller : forall target (finish:source_pipeline_component target) bound shared values arguments entries,
  source_contract_index target=Index64 ->
  cvb_recognize_finish target finish (cvb_phases bound)=Some (cvb_finish_plan bound) ->
  cvb_caller_check bound values shared=true ->
  bind_pipeline_arguments (pipeline_arguments _ finish) values=Some arguments ->
  pipeline_component_callers target finish arguments entries ->
  exists caller:l49_finish_caller arguments (listed_memory entries),
    wgn_bound_index values (cvb_finish_batches (cvb_finish_plan bound))=Some (Z.of_nat (l49_finish_active caller)).
Proof.
  intros target finish bound shared values arguments entries Width Finish Checked Bound Caller.
  destruct (cvb_recognize_finish_source _ _ _ _ Finish)
    as (Source & _ & _ & Activity & function & sites & Single & _ & Gate).
  rewrite Source in Single. pose proof (l49_finish_kernel_decode _ _ _ Width Single) as Decode.
  destruct (cvb_caller_check_active _ _ _ Checked) as [rows [batches [_ [Batch [_ [Live _]]]]]].
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Bound Activity) as Slot.
  rewrite (l49_bound_index_argument _ _ _ Batch) in Slot.
  destruct (pipeline_component_run _ _ _ _ Caller) as (env & fuel & final & _ & _ & Contract & _).
  rewrite Width in Contract. set (kernel:=pipeline_component_kernel target finish) in *.
  change (vcc_source_gateb 64%Z (native_noalias_mask (map snd (decoded_function_parameters kernel))
    (session_schema _ (pipeline_session _ finish))) sites function=true) in Gate.
  assert (Integer:Z.of_nat (Z.to_nat batches)=batches) by (apply Z2Nat.id;lia).
  destruct (l49_finish_caller_from_contract _ _ _ _ _ _ _ (Z.to_nat batches) Decode Gate Contract)
    as [caller Active].
  - now rewrite Integer.
  - apply Nat2Z.inj_le. rewrite Integer. simpl. lia.
  - exists caller. now rewrite Active,Integer.
Qed.

Lemma l49_caller_finisher_activity : forall values memory arguments position arg
    (caller:l49_finish_caller arguments memory) bindings,
  bind_pipeline_arguments bindings values=Some arguments -> nth_error bindings position=Some arg ->
  position=10 -> wgn_bound_index values arg=Some (Z.of_nat (l49_finish_active caller)).
Proof.
  intros values memory arguments position arg caller bindings Bound At ->.
  eapply l49_bind_index_value;[exact Bound|exact At|].
  pose proof (f_equal (fun actual=>nth_error actual 10) (l49_finish_arguments caller)) as Slot.
  cbn beta in Slot. rewrite nth_error_app2 in Slot by (rewrite length_map,l49_finish_views_count;lia).
  rewrite length_map,l49_finish_views_count in Slot. exact Slot.
Qed.

Lemma l49_finisher_effect : forall target finish arguments entries result,
  mixed_pipeline_chain target [l49_mixed_finish target finish] [arguments] entries result ->
  exists caller:l49_finish_caller arguments (listed_memory entries),
  byte_memory_equiv result (l49_finish_memory (source_contract_memory target) (source_subgroup_context target)
    arguments (listed_memory entries) caller).
Proof.
  intros target finish arguments entries result Chain.
  inversion Chain as [|stage stages actual following start source middle final Caller Source Related Extension End];subst.
  inversion End as [updated last Same|];subst.
  cbn [l49_mixed_finish mixed_stage_relation] in Related. destruct Related as [_ [caller Memory]].
  exists caller. eapply byte_memory_equiv_trans;[apply byte_memory_equiv_sym;exact Same|].
  eapply byte_memory_equiv_trans;[apply refreshed_memory_equiv;exact Extension|exact Memory].
Qed.

Lemma l49_retained_phase_word : forall cfg context initial published index,
  one_allocation_agreement initial (l49_published_memory cfg published) (l49_published_id published) ->
  tc_load_word cfg context initial (l49_published_view published) index=
  tc_load_word cfg context (l49_published_memory cfg published) (l49_published_view published) index.
Proof.
  intros cfg context initial published index Bytes. unfold tc_load_word.
  rewrite (runtime_load_one_allocation _ _ _ initial (l49_published_memory cfg published));[reflexivity|].
  intros actual Layout. cbn in Layout. now injection Layout as <-.
Qed.

Lemma l49_finisher_phase_view : forall arguments memory (caller:l49_finish_caller arguments memory) ordinal view,
  ordinal<8 -> argument_view arguments ordinal=Some view -> nth_error (l49_finish_views caller) ordinal=Some view.
Proof.
  intros arguments memory caller ordinal view Within At.
  unfold argument_view in At.
  rewrite (l49_finish_arguments caller),nth_error_app1 in At by (rewrite length_map,l49_finish_views_count;exact Within).
  rewrite nth_error_map in At. destruct (nth_error (l49_finish_views caller) ordinal);[|discriminate].
  cbn in At. now injection At as <-.
Qed.

Lemma l49_finisher_selected_logit : forall cfg context memory published phases bias batch pixel channel d h w,
  pixel<131072 -> d<32 -> h<64 -> w<64 -> l49_output_digits pixel=(d,h,w) ->
  nth_error phases (l49_parity_bits d h w)=Some (l49_published_view published) ->
  one_allocation_agreement memory (l49_published_memory cfg published) (l49_published_id published) ->
  l49_finisher_logits cfg context memory phases bias batch pixel channel=
    policy_add (tc_load_word cfg context (l49_published_memory cfg published) (l49_published_view published)
      (Z.of_nat (l49_phase_index batch (l49_logical_local d h w) channel)))
      (tc_load_word cfg context memory bias (Z.of_nat channel)).
Proof.
  intros cfg context memory published phases bias batch pixel channel d h w Pixel D H W Digits Selected Bytes.
  pose proof (l49_pixel_native_mapping batch pixel Pixel) as Mapping. rewrite Digits in Mapping. cbn beta iota in Mapping.
  pose proof (l49_pixel_phase_index batch pixel channel d h w Pixel D H W Digits) as Offset.
  set (index:=Z.of_nat (l49_phase_index batch (l49_logical_local d h w) channel)) in *.
  unfold l49_finisher_logits,l49_pixel_logit,policy_add. rewrite Offset,(proj1 Mapping).
  assert (Word:nth_error (map (fun view=>tc_load_word cfg context memory view index) phases) (l49_parity_bits d h w)=
    Some (tc_load_word cfg context (l49_published_memory cfg published) (l49_published_view published) index)).
  { rewrite nth_error_map,Selected. cbn [option_map]. f_equal. exact (l49_retained_phase_word _ _ _ _ _ Bytes). }
  now rewrite (@nth_error_nth Z _ _ _ 0%Z Word).
Qed.

(** The observable finisher effect and the live phase words on the same
    caller. This also gives the premises for the selected-producer numerical
    bridge without equating memories of different launches. *)
Definition l49_finished_on_caller params target (checked:list(l49_checked_phase target)) binding values result :=
  exists publications arguments entries (caller:l49_finish_caller arguments (listed_memory entries)),
    length publications=8 /\
    byte_memory_equiv result (l49_finish_memory (source_contract_memory target) (source_subgroup_context target)
      arguments (listed_memory entries) caller) /\
    forall ordinal publication,nth_error publications ordinal=Some publication ->
      nth_error (l49_finish_views caller) ordinal=Some (l49_published_view publication) /\
      one_allocation_agreement (listed_memory entries) (l49_published_memory (source_contract_memory target) publication)
        (l49_published_id publication) /\
      (forall batch pixel channel d h w,
        pixel<131072 -> d<32 -> h<64 -> w<64 -> l49_output_digits pixel=(d,h,w) -> ordinal=l49_parity_bits d h w ->
        let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
        l49_finisher_logits cfg context (listed_memory entries) (l49_finish_views caller) (l49_finish_bias_view caller) batch pixel channel=
        policy_add (tc_load_word cfg context (l49_published_memory cfg publication) (l49_published_view publication)
          (Z.of_nat (l49_phase_index batch (l49_logical_local d h w) channel)))
          (tc_load_word cfg context (listed_memory entries) (l49_finish_bias_view caller) (Z.of_nat channel))) /\
      (forall batch pixel channel,batch<l49_finish_active caller -> pixel<l49_phase_size -> channel<64 ->
        exists word,In (l49_phase_index batch pixel channel,word) (l49_published_log publication)) /\
      exists phase,nth_error checked ordinal=Some phase /\
        cvb_phase_rows (l49_checked_phase_binding phase)=cvb_rows binding /\
        l49_bound_publication params target values phase publication.

Theorem l49_checked_volume_caller_effect : forall params native target components checked finish binding values arguments entries result,
  cvb_bind_volume target components finish=Some binding -> cvb_caller_check binding values entries=true ->
  map l49_checked_phase_component checked=components -> map l49_checked_phase_binding checked=cvb_phases binding ->
  source_pipeline_arguments target (components++[finish]) values=Some arguments ->
  mixed_pipeline_chain target (l49_checked_volume_stages params native target checked finish) arguments entries result ->
  l49_finished_on_caller params target checked binding values result.
Proof.
  intros params native target components checked finish binding values arguments entries result Bound Caller Components Phases Args Chain.
  destruct (l49_checked_volume_finisher_inputs _ _ _ _ _ _ _ _ _ _ _ Bound Caller Components Phases Args Chain)
    as (publications & finisher_arguments & finisher_entries & Count & Tail & Binds & Retained).
  destruct (l49_finisher_effect _ _ _ _ _ Tail) as [caller Memory].
  destruct (cvb_bind_volume_sound _ _ _ _ Bound) as (_ & _ & _ & Finish & _ & first & rest & Nonempty & FirstRows & Common).
  destruct (cvb_recognize_finish_source _ _ _ _ Finish) as (_ & _ & _ & Activity & _).
  destruct (cvb_caller_check_active _ _ _ Caller) as [rows [batches [Rows [Batches Live]]]].
  assert (Active:Z.of_nat (l49_finish_active caller)=batches).
  { pose proof (l49_caller_finisher_activity _ _ _ _ _ caller _ Binds Activity eq_refl) as Actual.
    rewrite Batches in Actual. congruence. }
  exists publications,finisher_arguments,finisher_entries,caller. split;[exact Count|]. split;[exact Memory|].
  intros ordinal publication Published.
  destruct (Retained _ _ Published) as [View [Bytes [phase [At Producer]]]].
  assert (Within:ordinal<8) by (rewrite <-Count;apply nth_error_Some;congruence).
  assert (Selected:In (l49_checked_phase_binding phase) (cvb_phases binding)).
  { rewrite <-Phases. eapply nth_error_In. now rewrite nth_error_map,At. }
  destruct (Common _ Selected) as [_ SameRows].
  pose proof (l49_finisher_phase_view _ _ caller _ _ Within View) as PhaseView.
  split;[exact PhaseView|]. split;[exact Bytes|]. split.
  - intros batch pixel channel d h w Pixel D H W Digits Ordinal.
    rewrite Ordinal in PhaseView. eapply l49_finisher_selected_logit;eassumption.
  - split.
    + intros batch pixel channel Batch Pixel Channel.
      destruct Producer as [_ [actual [input [weight [ReadRows [Cover _]]]]]].
      rewrite SameRows,Rows in ReadRows. injection ReadRows as ExactRows.
      apply Cover;[|exact Pixel|exact Channel].
      apply Nat2Z.inj_lt. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,<-ExactRows. lia.
    + exists phase. now split;[|split].
Qed.

Theorem l49_compact_volume_checked : forall params native target components finish binding,
  fp32_hardware_documented (config_hardware (source_contract_memory target)) ->
  tc_profile_admissible params -> wgmma_tf32_numerical_conformance params native -> wgmma_tf32_native_responds native ->
  cvb_bind_volume target components finish=Some binding ->
  exists checked,
  (forall values arguments entries,
    source_pipeline_arguments target (components++[finish]) values=Some arguments ->
    cvb_caller_check binding values entries=true -> source_pipeline_callers target (components++[finish]) arguments entries ->
    mixed_pipeline_conditions target (l49_checked_volume_stages params native target checked finish) arguments entries ->
    exists result,mixed_pipeline_outcome target (l49_checked_volume_stages params native target checked finish) arguments entries result) /\
  forall values arguments entries result,
    source_pipeline_arguments target (components++[finish]) values=Some arguments ->
    cvb_caller_check binding values entries=true -> source_pipeline_callers target (components++[finish]) arguments entries ->
    mixed_pipeline_conditions target (l49_checked_volume_stages params native target checked finish) arguments entries ->
    mixed_pipeline_outcome target (l49_checked_volume_stages params native target checked finish) arguments entries result ->
    mixed_pipeline_chain target (l49_checked_volume_stages params native target checked finish) arguments entries result /\
    l49_finished_on_caller params target checked binding values result.
Proof.
  intros params native target components finish binding Documented Profile Native Responds Bound.
  destruct (l49_checked_volume_stage_binding _ _ _ _ _ _ Documented Profile Native Responds Bound)
    as [checked [Components [Phases [Sound Progress]]]].
  exists checked. split.
  - intros values arguments entries Args Caller Valid Conditions. eapply mixed_pipeline_complete;try eassumption.
    now rewrite l49_checked_volume_components,Components.
  - intros values arguments entries result Args Caller Valid Conditions Outcome.
    assert (Chain:mixed_pipeline_chain target (l49_checked_volume_stages params native target checked finish) arguments entries result).
    { eapply mixed_pipeline_chained;try eassumption. now rewrite l49_checked_volume_components,Components. }
    split;[exact Chain|]. eapply l49_checked_volume_caller_effect;eassumption.
Qed.
