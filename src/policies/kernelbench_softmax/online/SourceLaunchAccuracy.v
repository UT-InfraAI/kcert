(** Lift the numerical bound to the public pipeline outcome, including exact
    compiler passes, argument attachment and caller memory between launches. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Reals.Reals Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory MemoryEquivalence MemoryTotality FiniteMemory KernelArguments
 Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass
 SourceApi LaunchRefinement SourcePipeline.
From Kcert.Spec.numerics Require Import FloatingExpInput PolicyOperations.
From Kcert.Policies.kernelbench_softmax.online Require Import NumericalPolicy SourceMemory SourceNormalize SourceCombine
 SourcePartial SourceExecution.
Import ListNotations.
Open Scope Z_scope.

Definition softmax_stages rows : list (structured_region * list runtime_binding) :=
 [(partial_body,partial_values rows); (combine_body MaxColumns,combine_values MaxColumns rows);
  (combine_body MaxRow,combine_values MaxRow rows); (combine_body SumColumns,combine_values SumColumns rows);
  (combine_body InvertRow,combine_values InvertRow rows); (normalize_body,normalize_values (rows*393216))].

Definition matches_stage target (component:source_pipeline_component target) (stage:structured_region * list runtime_binding) :=
 let checked := session_admission _ (pipeline_session _ component) in
 let f := serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked) in
 decoded_body (decoded_function_region f) = fst stage /\
 map fst (decoded_function_parameters f) = seq 0 (length (snd stage)).

Lemma attach_indexed_env : forall values first parameters arguments,
 map fst parameters = seq first (length values) -> attach_arguments parameters values = Returned arguments ->
 argument_environment arguments = indexed_env first values.
Proof.
 induction values as [|v vs IH]; intros first [|[id ty] rest] arguments Ids Attach;
   cbn [map length seq attach_arguments] in Ids,Attach; try discriminate.
 - injection Attach as <-; reflexivity.
 - injection Ids as -> Ids.
   destruct (attach_arguments rest vs) eqn:Tail; try discriminate.
   injection Attach as <-. specialize (IH (S first) rest _ Ids Tail).
   unfold argument_environment in *; cbn [lookup_argument indexed_env argument_identity argument_binding].
   rewrite IH; reflexivity.
Qed.

Lemma evaluated_memory_is_caller_memory : forall values entries raw,
 memory_initialized_extension (listed_memory entries) raw ->
 byte_memory_equiv raw (caller_result (serial_input values entries) raw).
Proof.
 intros values entries raw Ext id; unfold caller_result; cbn [serial_input input_caller].
 destruct (existsb _ _) eqn:Present; [destruct (raw id);[apply allocation_equiv_refl|exact I]|].
 specialize (Ext id). destruct (listed_memory entries id) as [a|] eqn:Lookup.
 - destruct (lookup_allocation_entry _ _ _ Lookup) as [entry [In [Identity _]]].
   assert (E: existsb (fun entry => Nat.eqb id (entry_identity entry)) entries = true).
   { apply existsb_exists; exists entry; split; [exact In|apply Nat.eqb_eq; symmetry; exact Identity]. }
   congruence.
 - destruct (raw id); [contradiction|exact I].
Qed.

Definition pipeline_context target := PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context.

Lemma admitted_stage_returns : forall target component body values entries outcome,
 source_contract_index target = Index64 -> matches_stage target component (body,values) ->
 pipeline_component_callers target component values entries ->
 pipeline_component_outcome target false component values entries outcome ->
 stage_returns (source_contract_memory target) (pipeline_context target) body (stage_env values)
   (listed_memory entries) (listed_memory (refreshed_entries outcome entries)).
Proof.
 intros target component body values entries outcome Width [Syntax Ids] Caller Outcome.
 cbn [fst snd] in Syntax,Ids.
 pose proof (pipeline_original_initialized_extension _ _ _ _ _ Caller Outcome) as Ext.
 destruct Caller as [actual [caller [Equal [Contract Globals]]]]; injection Equal as Values Entries; subst actual caller.
 pose (checked:=session_admission target (pipeline_session _ component)).
 assert (Length:length (decoded_function_parameters (serial_plan_kernel _ _ _ _ (serial_source_plan _ _ _ _ checked))) =
   length values) by (destruct Contract as [Types _]; apply Forall2_length in Types; rewrite length_map in Types; exact Types).
 destruct (attach_arguments_complete _ _ Length) as [arguments Attached].
 destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ checked))
   as [_ [_ [_ [_ [_ [_ [_ [_ [Launch _]]]]]]]]].
 destruct (source_execution_total _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ checked))
   _ _ _ _ Contract Attached (serial_execution_context_checked _ Launch)) as [raw [Run RawExt]].
 pose proof (serial_stage_outcome_matches_evaluation _ _ _ _ checked _ _ _ _ _ _
   Contract Globals Attached Run Outcome) as Projected.
 lazymatch type of Run with eval_region_in_context ?fuel _ _ _ _ _ _ _ _ = _ => exists fuel,raw end; split.
 - unfold pipeline_context,stage_env. rewrite <-Syntax, <-(attach_indexed_env _ _ _ _ Ids Attached), <-Width. exact Run.
 - eapply byte_memory_equiv_trans; [apply evaluated_memory_is_caller_memory;exact RawExt|].
   eapply byte_memory_equiv_trans; [exact Projected|apply byte_memory_equiv_sym,refreshed_memory_equiv;exact Ext].
Qed.

Fixpoint returned_stages cfg ctx stages initial final :=
 match stages with
 | [] => byte_memory_equiv initial final
 | (body,values)::rest => exists next, stage_returns cfg ctx body (stage_env values) initial next /\
   returned_stages cfg ctx rest next final
 end.

Lemma admitted_stages_return : forall target components stages entries final,
  source_contract_index target=Index64 -> Forall2 (matches_stage target) components stages ->
  source_pipeline_callers target components (map snd stages) entries ->
  source_pipeline_outcome target false components (map snd stages) entries final ->
  returned_stages (source_contract_memory target) (pipeline_context target) stages (listed_memory entries) final.
Proof.
  intros target components stages entries final Width Match. revert entries final.
  induction Match as [|component [body values] components stages Shape Shapes IH]; intros entries final Caller Outcome.
  - inversion Outcome; subst; assumption.
  - cbn [map snd source_pipeline_callers] in Caller; destruct Caller as [Current Rest].
    inversion Outcome; subst. exists (listed_memory (refreshed_entries middle entries)); split.
    + eapply admitted_stage_returns; eassumption.
    + apply IH; [|assumption]. eapply pipeline_callers_refresh; [exact Rest|].
      eapply pipeline_original_initialized_extension; eassumption.
Qed.

Theorem softmax_pipeline_source_run : forall target components rows entries final,
  source_contract_index target=Index64 -> Forall2 (matches_stage target) components (softmax_stages rows) ->
  source_pipeline_callers target components (map snd (softmax_stages rows)) entries ->
  source_pipeline_outcome target true components (map snd (softmax_stages rows)) entries final ->
  softmax_source_run (source_contract_memory target) (pipeline_context target) rows (listed_memory entries) final.
Proof.
  intros * Width Shape Callers Candidate.
  pose proof (source_pipeline_preserves_complete_memory _ _ _ _ _ Callers Candidate) as Original.
  destruct (admitted_stages_return _ _ _ _ _ Width Shape Callers Original)
    as [m1 [A [m2 [B [m3 [C [m4 [D [m5 [E [m6 [[fuel [raw [Run Eq]]] End]]]]]]]]]]]].
  exists m1,m2,m3,m4,m5; repeat split; try assumption.
  exists fuel,raw; split; [exact Run|eapply byte_memory_equiv_trans;eassumption].
Qed.

Theorem softmax_pipeline_accuracy : forall target components rows entries final r i,
  source_contract_index target=Index64 -> Forall2 (matches_stage target) components (softmax_stages rows) ->
  source_pipeline_callers target components (map snd (softmax_stages rows)) entries ->
  source_pipeline_outcome target true components (map snd (softmax_stages rows)) entries final ->
  0<=rows<=4096 -> 0<=r<rows -> Z.of_nat i<393216 ->
  let cfg := source_contract_memory target in
  let x := row_input cfg (listed_memory entries) r in
  softmax_row_finite (softmax_width 16 16 24 64) x ->
  exists a bytes, final 7%nat=Some a /\
  read_bytes (allocation_cells a) (4*(r*393216+Z.of_nat i)) 4=Returned bytes /\
  let actual := normalize_bits Index64 (Integer W32) (decode_integer (config_byte_order cfg) bytes) in
  let exact := softmax_exact (softmax_width 16 16 24 64) x i in
  policy_finite actual /\ (Rabs (fp32_word_real actual-exact) <= 395/10000000*exact+22/1000000000)%R.
Proof.
  intros * Width Shape Callers Outcome Rows R I cfg x Finite.
  pose proof (softmax_pipeline_source_run _ _ _ _ _ Width Shape Callers Outcome) as Run.
  destruct (softmax_source_initialized _ _ _ _ _ Rows Run (r*393216+Z.of_nat i) ltac:(lia)) as [a [bs [Found Read]]].
  exists a,bs; split; [exact Found|split; [exact Read|]].
  pose proof (softmax_source_accuracy _ _ _ _ _ r i Rows Run R Finite I) as Accuracy.
  cbv zeta in Accuracy; unfold flat_word in Accuracy; rewrite Found,Read in Accuracy. exact Accuracy.
Qed.
