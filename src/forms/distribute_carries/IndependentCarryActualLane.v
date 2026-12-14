(** The finite full/tail families and actual source/worker entries establish
    the returned FP32 partial and bookkeeping bit of a completed flat worker. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR SequenceAdmission ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments NormalizedInvocation Invocation LaunchContext StaticAttributions Interleaving Barrier Trace Progress.
From Kcert.Spec.target Require Import Baseline Launch.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix.
From Kcert.Analyses.execution Require Import IterationControl StructuredBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Forms.distribute_carries Require Import IndependentCarryProjection.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.contextual Require Import ContextualAdmission.
From Kcert.Analyses.collective Require Import CollectiveInitializationFrame.
From Kcert.Analyses.halfdot Require Import HalfDotSourceContextTrace.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Framework Require Import SourceApi SourceFamily SourceInputContract SourceLaunch OwnedSourcePreparation OwnedSourceStage.
From Kcert.Domains.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryRuntimeNames IndependentCarryComponents IndependentCarryEntryFamilies IndependentCarryParentNames IndependentCarryFullEntry IndependentCarryTailEntry IndependentCarryLaneResult IndependentCarryFullPrefix IndependentCarryOutputParameter IndependentCarryOwnedInputs.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Section ActualLane.
Variable target:baseline_target.
Variable session:source_session target.
Variable bound:nat.
Variable rows columns:Z.
Variable site:checked_independent_carry_source target session bound rows columns.
Variable source:normalized_module.
Variable candidate:checked_independent_carry_candidate target session bound rows columns site source.
Variable names:checked_independent_runtime_names target session bound rows columns site source candidate.
Let front:=independent_candidate_front _ _ _ _ _ _ _ candidate.
Let phase:=independent_front_phase _ _ _ _ _ _ _ front.
Let syntax:=independent_front_syntax _ _ _ _ _ _ _ front.
Let roles:=independent_front_roles _ _ _ _ _ _ _ front.
Let facts:=parallel_chain_next_facts _ _ _ _ _ _ _ _ _(carry_site_parent_chain _ _ _ _ _ site).
Let worker_facts:=independent_front_facts _ _ _ _ _ _ _ front.
Let decoded:=carry_site_column _ _ _ _ _ site.
Let column:=carry_decoded_program _ decoded.
Let tail_ids:=proposed_carry_tail_results(decoded_carry_column_proposal _ _ _ decoded).
Let tail_count:=List.length tail_ids.
Let tail_body:=fold_right RegionDo(RegionEnd YieldExit tail_ids)(carry_column_tail column).
Let views:=independent_candidate_input_views target session.
Let root:=independent_candidate_root target session bound rows columns site.
Let full:=carry_site_full_tiles _ _ _ _ _ site.
Let declarations:=decoded_function_attributions(owned_preparation_kernel _ _ _ _(readonly_phase_preparation _ _ _ _ phase)).
Let shape:=readonly_output_shape(independent_front_coordinates _ _ _ _ _ _ _ front).
Let lanes:=carry_site_lanes _ _ _ _ _ site.
Let types:=repeat(FloatingType Binary32)lanes.
Let held:=ScalarBinding(Bits(Integer W1)1).

Theorem actual_independent_lane_return:forall input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry local source_remaining parent
 source_fuel after_full full_values tail_values invocation state limits physical instances origin setup lane worker_fuel raw flag,
 serial_source_contract _ _ _ _(session_admission _ session)input->
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix(focused_source_column_fuel row)(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (carry_column_prefix column)local(source_entry_before column_entry)=Returned(source_remaining,(parent,source_entry_before column_entry))->
 run_runtime_for source_fuel(source_contract_index target)types
   (ordinary_terminal_loop_body source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)parent
     (carry_column_induction column)(carry_column_arguments column)types(carry_column_loop_body column))
   0 full 1(repeat source_half_dot_zero lanes)(source_entry_before column_entry)=Returned(full_values,source_entry_before column_entry)->
 runtime_arguments_check(source_contract_index target)types full_values=true->
 runtime_arguments_check(source_contract_index target)(repeat(FloatingType Binary32)tail_count)tail_values=true->
 bind_runtime_values parent(carry_column_results column)full_values=Returned after_full->
 eval_instruction_in_context(source_contract_index target)(source_contract_memory target)(carry_serial_context target)source_fuel
   (eval_region_in_context source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target))
   (carry_column_instruction column)parent(source_entry_before column_entry)=Returned(after_full,source_entry_before column_entry)->
 eval_region_in_context source_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)YieldExit
   (repeat(FloatingType Binary32)tail_count)tail_body after_full(source_entry_before column_entry)=Returned(tail_values,source_entry_before column_entry)->
 owned_source_prepare target source(session_selector _ session)shape(readonly_phase_preparation _ _ _ _ phase)input=Returned invocation->
 reachable_collective(prepared_initial invocation)state->
 source_entry_index(focused_source_row_entry row)=gpu_identity_value physical GpuBlockId AxisY->
 source_entry_index column_entry=gpu_identity_value physical GpuBlockId AxisX->
 launch_context_scope shape(PhysicalContext limits physical)->check_execution_context(source_contract_index target)(PhysicalContext limits physical)=Returned tt->
 bind_attributions(argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus))declarations instances(physical_access_context physical)=Returned origin->
 admission_environment_models(source_contract_index target)(source_contract_memory target)(physical_access_context physical)
   (collective_memory(prepared_initial invocation))(readonly_phase_initial_facts _ _ _ _ phase)origin->
 (lane<lanes)%nat->setup(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 eval_pure_prefix(source_contract_index target)(PhysicalContext limits physical)(protocol_setup syntax)origin=Returned setup->
 run_runtime_for worker_fuel(source_contract_index target)[FloatingType Binary32;ScalarType(Integer W1)]
   (ordinary_terminal_loop_body worker_fuel(source_contract_index target)(source_contract_memory target)(PhysicalContext limits physical)setup
     (independent_worker_induction roles)[independent_worker_carry roles;independent_worker_bookkeeping roles]
     [FloatingType Binary32;ScalarType(Integer W1)](protocol_local_body syntax))
   (Z.of_nat lane)(Z.of_nat lanes*full+Z.of_nat tail_count)(Z.of_nat lanes)[source_half_dot_zero;held](collective_memory state)=
   Returned([FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)],collective_memory state)->
 nth_error(tail_values++skipn tail_count full_values)lane=Some(FloatingBinding(FloatBits Binary32 raw))/\flag=1.
Proof.
 intros input focus row column_entry local source_remaining parent source_fuel after_full full_values tail_values invocation state limits physical
 instances origin setup lane worker_fuel raw flag Caller Row Column Bound Prefix Source FullTypes TailTypes Bind Loop Tail Prepared Reach
 RowCoordinate ColumnCoordinate Scope Context Origin OriginModels Lane Tid Setup Worker.
 pose proof(independent_names_full _ _ _ _ _ _ _ _ names)as FullFamily.
 destruct(checked_independent_parent_family_actual_component _ _ _ _ _ _ _ _ _ _ _ _ _ FullFamily lane Lane)
   as[argument[proposed[Argument[checked]]]].
 assert(Parameters:parameter_environment(decoded_function_parameters(carry_current_kernel target session))(input_values input)parent).
 { eapply independent_source_carry_parent_parameters;[exact Row|exact Column|exact Bound|exact Prefix]. }
 pose proof(actual_independent_source_owned_input_views target session bound rows columns site source candidate names input focus row column_entry parent
   invocation state Caller Row Column Parameters Prepared Reach)as Allocations.
 assert(FullParameters:parameter_environment(decoded_function_parameters(carry_current_kernel target session))(input_values input)after_full).
 { eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Bind|exact Parameters]. }
 pose proof(actual_independent_source_owned_input_views target session bound rows columns site source candidate names input focus row column_entry after_full
   invocation state Caller Row Column FullParameters Prepared Reach)as TailAllocations.
 assert(Globals:caller_globalsb(input_caller input)=true).
 { destruct Caller as[values[entries[Same[Contract Globals]]]];subst input;exact Globals. }
 pose proof(actual_collective_reachable_initialized_extension _ _ Reach)as Initialized.
 destruct(actual_independent_full_lane_entry target session bound rows columns site source candidate names input focus row column_entry local
   (focused_source_column_fuel row)source_remaining parent(source_entry_before column_entry)limits physical instances origin setup
   (collective_memory(prepared_initial invocation))(collective_memory state)lane argument proposed checked Lane Argument Row Column Bound Prefix
   RowCoordinate ColumnCoordinate Scope Context Origin OriginModels Initialized Globals Allocations Tid Setup)as[Parents Agreement].
 pose(Component:=independent_entry_component _ _ _ _ _ _ _ _ _ _ _ _ _(independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)).
 pose(Entry:=independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _(independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)).
 assert(TailEntry:independent_actual_active_tail_entry bound views tail_body(protocol_local_body syntax)lane roles
   worker_facts(independent_candidate_tail_facts _ _ _ _ _ _ _ candidate)(carry_column_results column)(source_contract_index target)
   (source_contract_memory target)(carry_serial_context target)(PhysicalContext limits physical)(listed_memory(input_caller input))
   (collective_memory(prepared_initial invocation))(source_entry_before column_entry)(collective_memory state)after_full setup
   full tail_count(carry_column_upper column)full_values lanes).
 { intros Active.
   destruct(checked_independent_parent_family_actual_component _ _ _ _ _ _ _ _ _ _ _ _ _
     (independent_names_static_tail _ _ _ _ _ _ _ _ names)lane Active)as[tail_argument[tail_proposal[At[tail_checked]]]].
   exists tail_argument,tail_proposal,(independent_entry_component _ _ _ _ _ _ _ _ _ _ _ _ _
     (independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail_checked)),
     (independent_entry_partition _ _ _ _ _ _ _ _ _ _ _ _ _(independent_parent_component _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail_checked)).
   eapply(actual_independent_static_tail_entry target session bound rows columns site source candidate names input focus row column_entry local
     (focused_source_column_fuel row)source_remaining parent(source_entry_before column_entry)(PhysicalContext limits physical)
     (collective_memory(prepared_initial invocation))setup(collective_memory state)lane argument proposed Entry Parents
     source_fuel after_full full_values tail_argument tail_proposal tail_checked);
     [exact Active|exact At|exact Row|exact Column|exact Bound|exact Prefix|exact Agreement|exact FullTypes|exact Bind|exact Loop|exact TailAllocations]. }
 assert(Full:0<=full).
 { pose proof(carry_site_groups_representable _ _ _ _ _ site)as Range;pose proof(decoded_carry_tail_short _ _ _ decoded)as Short.
   change(0<32*(Z.of_nat lanes*full+Z.of_nat tail_count)<scalar_half(source_contract_index target)Index)in Range.
   change((tail_count<lanes)%nat)in Short;nia. }
 assert(InitialTypes:runtime_arguments_check(source_contract_index target)types(repeat source_half_dot_zero lanes)=true).
 { clear;unfold types;generalize lanes as count;induction count as[|count IH];[reflexivity|].
   cbn[repeat runtime_arguments_check];rewrite IH;destruct(source_contract_index target);reflexivity. }
 assert(Projection:singleton_carry_projection lane(repeat source_half_dot_zero lanes)=[source_half_dot_zero]).
 { apply singleton_projection_at_index;apply nth_error_repeat;exact Lane. }
 replace[source_half_dot_zero;held]with(singleton_carry_projection lane(repeat source_half_dot_zero lanes)++[held])in Worker
   by(rewrite Projection;reflexivity).
 destruct(completed_actual_independent_lane bound views(carry_column_loop_body column)tail_body(protocol_local_body syntax)lane
   (carry_column_induction column)argument roles proposed Component facts worker_facts(independent_candidate_tail_facts _ _ _ _ _ _ _ candidate)
   (carry_column_arguments column)(carry_column_results column)
   Entry
   source_fuel source_fuel worker_fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)(PhysicalContext limits physical)
   (listed_memory(input_caller input))(collective_memory(prepared_initial invocation))(source_entry_before column_entry)(collective_memory state)parent after_full setup
   held full tail_count(carry_column_upper column)(repeat source_half_dot_zero lanes)full_values tail_values lanes Parents
   source_fuel worker_fuel(source_entry_before column_entry)(source_entry_before column_entry)
   [FloatingBinding(FloatBits Binary32 raw);ScalarBinding(Bits(Integer W1)flag)](collective_memory state)
   Full(decoded_carry_tail_short _ _ _ decoded)(proj2(carry_site_groups_representable _ _ _ _ _ site))InitialTypes FullTypes TailTypes TailEntry Source Tail Worker)
   as[Values Memory].
 pose proof(runtime_arguments_length _ _ _ FullTypes)as FullCount;unfold types in FullCount;rewrite repeat_length in FullCount.
 pose proof(runtime_arguments_length _ _ _ TailTypes)as TailCount;rewrite repeat_length in TailCount.
 assert(FinalCount:(length(tail_values++skipn tail_count full_values)=lanes)%nat).
 { rewrite length_app,length_skipn;pose proof(decoded_carry_tail_short _ _ _ decoded)as Short.
   change((tail_count<lanes)%nat)in Short;lia. }
 destruct(nth_error(tail_values++skipn tail_count full_values)lane)as[value|]eqn:At.
 - rewrite(singleton_projection_at_index _ _ _ _ At)in Values;cbn[app held]in Values.
   inversion Values;subst;split;reflexivity.
 - apply nth_error_None in At;rewrite FinalCount in At;lia.
Qed.
End ActualLane.

End OutputProfile.
