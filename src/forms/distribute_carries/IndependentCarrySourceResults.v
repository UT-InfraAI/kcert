(** The actual admitted source supplies the full carry vector, static tail
    vector, final reduction bindings, and exact scoped facts at both entries.
    In particular, defined floating facts come from admission of the actual
    full instruction, rather than from a permissive runtime type check. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.contextual Require Import ContextualAdmission ContextualSuccessfulFacts ContextualValuePrefix.
From Kcert.Analyses.prefix Require Import StructuredPrefixSuccessfulFacts.
From Kcert.Forms.distribute_carries Require Import ActualCarryTailProjection.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Domains.halfdot Require Import NestedOriginalParentAdmission.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceExecution IndependentCarrySourceFocus IndependentCarrySourceColumns IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryTailObserver IndependentCarryReductionEntry IndependentCarrySourceMemory.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixAdmissionFacts.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section SourceResults.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let tail_facts:=independent_candidate_tail_facts _ _ _ _ _ _ _ candidate.
Let facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Let types:=repeat(FloatingType Binary32)lanes.

Theorem actual_independent_source_results:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists local prefix_fuel parent loop_fuel after_full full_values tail_values reduction_fuel after_tail,
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local/\
 eval_instruction_prefix(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(prefix_fuel,(parent,source_entry_before column_entry))/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))facts parent/\
 run_runtime_for loop_fuel(source_contract_index target)types
   (ordinary_terminal_loop_body loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)parent
     (carry_column_induction column)(carry_column_arguments column)types(carry_column_loop_body column))
   0(carry_site_full_tiles _ _ _ _ _ site)1(repeat source_half_dot_zero lanes)(source_entry_before column_entry)=
   Returned(full_values,source_entry_before column_entry)/\
 runtime_arguments_check(source_contract_index target)types full_values=true/\
 bind_runtime_values parent(carry_column_results column)full_values=Returned after_full/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))tail_facts after_full/\
 eval_instruction_prefix loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_tail column)after_full(source_entry_before column_entry)=Returned(reduction_fuel,(after_tail,source_entry_before column_entry))/\
 (0<reduction_fuel)%nat/\
 lookup_bindings after_tail tail_ids=Returned tail_values/\
 runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)tail_count)tail_values=true/\
 eval_region_in_context loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit
   (repeat(FloatingType Binary32)tail_count)(fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column))
   after_full(source_entry_before column_entry)=Returned(tail_values,source_entry_before column_entry)/\
 admission_environment_models(source_contract_index target)(source_contract_memory target)(execution_access_context(carry_serial_context target))
   (listed_memory(input_caller input))(independent_reduction_source_facts _ _ _ _ _ _ _ _ names)after_tail/\
 lookup_bindings after_tail(independent_candidate_final_ids target session bound rows columns site)=
   Returned(tail_values++skipn tail_count full_values)/\
 eval_region_in_context reduction_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit[]
   (carry_column_reduction column)after_tail(source_entry_before column_entry)=Returned([],source_entry_after column_entry)/\
 eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(carry_serial_context target)loop_fuel
   (eval_region_in_context loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target))
   (carry_column_instruction column)parent(source_entry_before column_entry)=Returned(after_full,source_entry_before column_entry).
Proof.
 intros input focus row column_entry Row Column.
 pose proof(actual_independent_source_before_initialized target session bound rows columns site source candidate names input focus row column_entry Row Column)as Initialized.
 destruct(actual_independent_source_column_run target session bound rows columns site input focus row column_entry
   (independent_names_seed _ _ _ _ _ _ _ _ names)Row Column)
   as(local&prefix_fuel&parent&loop_fuel&after_full&full_values&reduction_fuel&after_tail&Bound&Prefix&Models&Full&FullTypes&Bind&Tail&Positive&Reduction&Loop).
 assert(Context:check_execution_context(source_contract_index target)(carry_serial_context target)=Returned tt).
 { eapply actual_region_context_checked;exact(independent_source_complete _ _ _ _ _ _ _ focus). }
 assert(Scope:launch_context_scope serial_launch_shape(carry_serial_context target)).
 { unfold launch_context_scope,carry_serial_context;do 2 eexists;split;reflexivity. }
 destruct(contextual_instruction_facts_after_success _ _ _ _(independent_names_full_instruction _ _ _ _ _ _ _ _ names)
   _ _ _ _ _ _ _ _ Scope Context Models Initialized Loop)as[AfterFull FullInitialized].
 rewrite(independent_names_full_facts _ _ _ _ _ _ _ _ names)in AfterFull.
 destruct(checked_actual_independent_tail_observer _ _ _ _ _ _ _(independent_names_tail _ _ _ _ _ _ _ _ names)
   _ _ _ _ _ _ _ _ Context AfterFull Initialized Positive Tail)as[tail_values[Lookup[TailTypes TailYield]]].
 destruct(contextual_value_prefix_facts_after_success _ _ _ _
   (independent_tail_prefix _ _ _ _ _ _ _(independent_names_tail _ _ _ _ _ _ _ _ names))
   _ _ _ _ _ _ _ _ _ Scope Context AfterFull Initialized Tail)as[AfterTail TailInitialized].
 exists local,prefix_fuel,parent,loop_fuel,after_full,full_values,tail_values,reduction_fuel,after_tail.
 repeat split;try assumption.
 eapply actual_tail_keeps_the_unmodified_full_results;[exact Bind|exact Tail|exact Lookup].
Qed.

(** One actual column observation can be shared by all 32 workers. *)
Record independent_source_column_observation(input:normalized_invocation_input)
 (focus:independent_source_focus target session bound rows columns site input)row column_entry:={
 independent_observation_local:runtime_environment;
 independent_observation_prefix_fuel:nat;
 independent_observation_parent:runtime_environment;
 independent_observation_loop_fuel:nat;
 independent_observation_after_full:runtime_environment;
 independent_observation_full:list runtime_binding;
 independent_observation_tail:list runtime_binding;
 independent_observation_reduction_fuel:nat;
 independent_observation_after_tail:runtime_environment;
 independent_observation_bound:bind_runtime_values(focused_source_setup_environment row)
   [independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned independent_observation_local;
 independent_observation_prefix:eval_instruction_prefix(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(carry_column_prefix column)independent_observation_local(source_entry_before column_entry)=
   Returned(independent_observation_prefix_fuel,(independent_observation_parent,source_entry_before column_entry));
 independent_observation_parent_models:admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(carry_serial_context target))(listed_memory(input_caller input))facts independent_observation_parent;
 independent_observation_full_run:run_runtime_for independent_observation_loop_fuel(source_contract_index target)types
   (ordinary_terminal_loop_body independent_observation_loop_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
     independent_observation_parent(carry_column_induction column)(carry_column_arguments column)types(carry_column_loop_body column))
   0(carry_site_full_tiles _ _ _ _ _ site)1(repeat source_half_dot_zero lanes)(source_entry_before column_entry)=
   Returned(independent_observation_full,source_entry_before column_entry);
 independent_observation_full_types:runtime_arguments_check(source_contract_index target)types independent_observation_full=true;
 independent_observation_bind:bind_runtime_values independent_observation_parent(carry_column_results column)independent_observation_full=
   Returned independent_observation_after_full;
 independent_observation_full_models:admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(carry_serial_context target))(listed_memory(input_caller input))tail_facts independent_observation_after_full;
 independent_observation_tail_prefix:eval_instruction_prefix independent_observation_loop_fuel(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)(carry_column_tail column)independent_observation_after_full(source_entry_before column_entry)=
   Returned(independent_observation_reduction_fuel,(independent_observation_after_tail,source_entry_before column_entry));
 independent_observation_positive:(0<independent_observation_reduction_fuel)%nat;
 independent_observation_tail_lookup:lookup_bindings independent_observation_after_tail tail_ids=Returned independent_observation_tail;
 independent_observation_tail_types:runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)tail_count)independent_observation_tail=true;
 independent_observation_tail_run:eval_region_in_context independent_observation_loop_fuel(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)YieldExit(repeat(FloatingType Binary32)tail_count)
   (fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column))independent_observation_after_full(source_entry_before column_entry)=
   Returned(independent_observation_tail,source_entry_before column_entry);
 independent_observation_tail_models:admission_environment_models(source_contract_index target)(source_contract_memory target)
   (execution_access_context(carry_serial_context target))(listed_memory(input_caller input))
   (independent_reduction_source_facts _ _ _ _ _ _ _ _ names)independent_observation_after_tail;
 independent_observation_final_lookup:lookup_bindings independent_observation_after_tail(independent_candidate_final_ids target session bound rows columns site)=
   Returned(independent_observation_tail++skipn tail_count independent_observation_full);
 independent_observation_reduction:eval_region_in_context independent_observation_reduction_fuel(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target)YieldExit[](carry_column_reduction column)independent_observation_after_tail(source_entry_before column_entry)=
   Returned([],source_entry_after column_entry);
 independent_observation_loop:eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   independent_observation_loop_fuel(eval_region_in_context independent_observation_loop_fuel(source_contract_index target)(source_contract_memory target)
   (carry_serial_context target))(carry_column_instruction column)independent_observation_parent(source_entry_before column_entry)=
   Returned(independent_observation_after_full,source_entry_before column_entry)
}.

Theorem actual_independent_source_observation:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 exists observation:independent_source_column_observation input focus row column_entry,True.
Proof.
 intros input focus row column_entry Row Column.
 destruct(actual_independent_source_results input focus row column_entry Row Column)
   as(local&prefix_fuel&parent&loop_fuel&after_full&full_values&tail_values&reduction_fuel&after_tail&Bound&Prefix&Models&Full&FullTypes&Bind&AfterFull&
     TailPrefix&Positive&TailLookup&TailTypes&Tail&AfterTail&FinalLookup&Reduction&Loop).
 exists{|independent_observation_local:=local;independent_observation_prefix_fuel:=prefix_fuel;independent_observation_parent:=parent;
 independent_observation_loop_fuel:=loop_fuel;independent_observation_after_full:=after_full;independent_observation_full:=full_values;
 independent_observation_tail:=tail_values;independent_observation_reduction_fuel:=reduction_fuel;independent_observation_after_tail:=after_tail;
 independent_observation_bound:=Bound;independent_observation_prefix:=Prefix;independent_observation_parent_models:=Models;
 independent_observation_full_run:=Full;independent_observation_full_types:=FullTypes;independent_observation_bind:=Bind;
 independent_observation_full_models:=AfterFull;independent_observation_tail_prefix:=TailPrefix;independent_observation_positive:=Positive;
 independent_observation_tail_lookup:=TailLookup;independent_observation_tail_types:=TailTypes;independent_observation_tail_run:=Tail;
 independent_observation_tail_models:=AfterTail;independent_observation_final_lookup:=FinalLookup;independent_observation_reduction:=Reduction;
 independent_observation_loop:=Loop|};exact I.
Qed.
End SourceResults.

End OutputProfile.
