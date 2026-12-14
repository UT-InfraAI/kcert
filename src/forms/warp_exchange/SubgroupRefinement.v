(** * The warp program of [loop.reduce_i32_subgroup] refines the source (#1701)

    [wsg_refines]: for every session, selected plan and accepted caller, the
    source has a result [final]. On any device that satisfies the shuffle
    premise, every accepted launch of the program can finish; and every run of
    it is race-free, never undefined, and can only stop finished with memory
    [final]. [wsb_checkb] compares the decoded typing module with the body that
    the proofs run; emission must refuse a program that fails it. The meaning
    of the printed text stays the printer boundary: [wsg_refines] is about the
    program that [wp_print_module] prints, and does not mention the text. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR RuntimeStructured ExecutionOutcome NormalizedTypes NormalizedStructured
  NormalizedDeclarations WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier Baseline PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence FixedViews LaunchContext ThreadStep Interleaving Invocation StaticScratch
  StaticAttributions AttributedInvocation SerialInvocation NormalizedInvocation Barrier Trace Progress LaunchCoverage PhaseAdmission WarpExchange.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation base.ContractInitialization prefix.PurePrefix execution.IterationControl
  execution.RegionComparison execution.StructuredEquality correspondence.OriginalInputOutputEvents integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
  integer.SubgroupNativeOrigin integer.SubgroupRecipeFacts integer.SubgroupSourceRecipe integer.SubgroupSourceExecution integer.SubgroupSourceEvents
  integer.SubgroupSourceWrites integer.SubgroupKernelWrites integer.SubgroupRootCaptures integer.SubgroupOutputObservation integer.SubgroupContractInputs
  integer.I32SubgroupEpilogue integer.I32SubgroupMemory integer.I32SubgroupLaunch rewrite.NormalizedSourceRewrite warpexchange.CodeTransport.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import SubgroupNativeAdmission ContractBoundsPrinter WarpProgramPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram SubgroupBody SubgroupSource SubgroupThread SubgroupFilled SubgroupPool.
Import ListNotations.
Open Scope Z_scope.

(** ** The launched pool *)
Lemma wsr_selected : forall target typed selector input dynamic digest receipt invocation,
  prepare_normalized_invocation target typed selector input dynamic digest receipt=Returned invocation ->
  exists gpu,In (DecodedGpuItem gpu) (decoded_module_items (prepared_module invocation)) /\ In (prepared_kernel invocation) (decoded_gpu_functions gpu).
Proof.
  intros target typed selector input dynamic digest receipt invocation Prepare;unfold prepare_normalized_invocation in Prepare.
  destruct (decode_normalized_module _ _) as [module|];[|discriminate];destruct (select_decoded_kernel module selector) as [kernel|] eqn:Select;[|discriminate].
  destruct (_&&_);[|discriminate];destruct (initialize_attributed_invocation _ _ _ _ _ _ _ _ _) as [initial| | | |];cbn [bind_execution] in Prepare;try discriminate.
  destruct (initial_bindings_check _ _ _);[|discriminate];injection Prepare as <-;cbn [prepared_module prepared_kernel].
  unfold select_decoded_kernel in Select;destruct (lookup_decoded_gpu_module _ _) as [gpu|] eqn:Gpu;[|discriminate].
  exists gpu;split;[exact (proj1 (lookup_decoded_gpu_member _ _ _ Gpu))|exact (proj1 (lookup_decoded_function_member _ _ _ Select))].
Qed.
Lemma wsr_no_instances : forall iw cfg instances owners,check_attribution_coverage iw cfg [] instances owners=true -> instances=[].
Proof.
  intros iw cfg instances owners Covered;apply check_attribution_coverage_spec in Covered as [[_ [_ Valid]] _].
  destruct instances as [|instance rest];[reflexivity|inversion Valid as [|? ? [attribution [Bad _]]];discriminate].
Qed.

(** The source run, with its attached arguments. *)
Lemma wsr_source : forall target (session:source_session target) bits capabilities enabled sites function plan values entries,
  let original:=source_api_native_origin target session in
  subgroup_selected_native_plan (Some original) bits capabilities enabled
    (native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session)) sites function=Some plan ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  exists recipe fuel arguments final,
  subgroup_check_native_recipe function plan=Some recipe /\ subgroup_origin_matchesb original recipe=true /\
  attach_arguments (subgroup_origin_parameters original) values=Returned arguments /\ NoDup (map fst (subgroup_origin_parameters original)) /\
  forallb (fun parameter=>identity_argument_type (snd parameter)) (subgroup_origin_parameters original)=true /\
  input_contract_valid Index64 (source_contract_memory target) (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries /\
  check_execution_context Index64 (source_subgroup_context target)=Returned tt /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  eval_region_in_context fuel Index64 (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (decoded_body (decoded_function_region (subgroup_recipe_decoded recipe))) (argument_environment arguments) (listed_memory entries)=Returned ([],final).
Proof.
  intros target session bits capabilities enabled sites function plan values entries original Selected Input.
  destruct (subgroup_selected_plan_origin _ _ _ _ _ _ _ _ Selected) as [actual [recipe [Origin [Plan [Recipe Matched]]]]];injection Origin as <-.
  destruct (subgroup_native_origin_checked _ _ Matched) as [Index [Signature Body]];change (source_contract_index target=Index64) in Index.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract;rewrite Index in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute];pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [Ids [Types [Program [Function [Launch Rest]]]]]]]]].
  assert (Context:check_execution_context Index64 (source_subgroup_context target)=Returned tt) by (rewrite <-Index;apply serial_execution_context_checked;exact Launch).
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session)))) as budget eqn:Budget in Run.
  rewrite Index in Run;rewrite (subgroup_native_origin_execution _ _ Matched) in Run.
  exists recipe,budget,arguments,final;split;[exact Recipe|split;[exact Matched|split;[reflexivity|split;[exact Unique|
  split;[exact Identity|split;[exact Contract|split;[exact Context|split;[exact Execute|exact Run]]]]]]]].
Qed.

Theorem wsg_refines : forall target (session:source_session target) bits capabilities enabled sites source function plan values entries typed,
  let original:=source_api_native_origin target session in
  let flags:=native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session) in
  let initial:=initial_source_stage _ _ _ _ (session_admission _ session) in
  let program:=wsg_program source function plan in
  subgroup_selected_native_plan (Some original) bits capabilities enabled flags sites function=Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source=Some sites ->
  wp_typing_module program=Some typed -> wsb_checkb function plan typed=true ->
  source_api_input_check target session initial values entries=true ->
  exists final,source_api_execute target session initial values entries=Returned ([],final) /\
  forall device input dynamic digest receipt invocation,ptx_shfl_sync_bfly device ->
  input_values input=values -> input_caller input=entries ->
  prepare_normalized_invocation target typed (session_selector _ session) input dynamic digest receipt=Returned invocation ->
  let action:=wx_action device (wp_exchanges program) in
  let run schedule:=wx_run device (wp_exchanges program) schedule (prepared_initial invocation) in
  (exists schedule state events,run schedule=Returned (state,events) /\ collective_finished state) /\
  (forall schedule state events,run schedule=Returned (state,events) ->
    phase_ordered_trace events /\ (forall step reason,action step state<>Undefined reason) /\
    ((forall step next,action step state<>Returned next) -> collective_finished state /\ byte_memory_equiv final (collective_memory state))).
Proof.
  intros target session bits capabilities enabled sites source function plan values entries typed original flags initial program Selected BoundPlan Typed Checked Input.
  subst original flags initial;destruct (wsr_source _ _ _ _ _ _ _ _ _ _ Selected Input)
    as [recipe [fuel [arguments [final [Recipe [Matched [Attached [Unique [Identity [Contract [Context [Execute Run]]]]]]]]]]]].
  exists final;split;[exact Execute|].
  intros device input dynamic digest receipt invocation Premise Values Caller Prepare action run;subst values entries.
  set (entries:=input_caller input) in *;set (values:=input_values input) in *;set (cfg:=source_contract_memory target) in *;set (context:=source_subgroup_context target) in *.
  set (entry:=argument_environment arguments) in *;set (syntax:=subgroup_recipe_source recipe).
  pose proof (attached_parameter_environment _ _ _ Unique Attached) as Parameters;fold entry in Parameters.
  destruct (subgroup_native_origin_checked _ _ Matched) as [Index [Signature _]].
  destruct (subgroup_selected_caller_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Selected BoundPlan Contract Parameters)
    as [actual [groups [Actual [_ [Noalias [GroupValue [GroupRange GroupLimit]]]]]]].
  rewrite Recipe in Actual;injection Actual as <-.
  destruct (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Noalias) as [[view Output] Separated].
  rewrite Signature in Contract,Noalias,Parameters,Unique,Identity,Attached.
  destruct (subgroup_recipe_source_read_facts _ _ _ Recipe) as [Dimensions [_ [_ [_ [_ [_ [_ [_ [_ OutputPosition]]]]]]]]].
  assert (Sizes:0<subgroup_column_count plan<=subgroup_output_count plan /\ subgroup_output_count plan<2147483648 /\
    subgroup_output_count plan=4*(subgroup_output_count plan/4) /\ 0<=subgroup_word_count plan /\ 16*subgroup_word_count plan<9223372036854775808).
  { pose proof Dimensions as D;unfold subgroup_native_dimensions_checkb in D;repeat rewrite Bool.andb_true_iff in D.
    destruct D as [[[[[[C O] N] _] Four] Low] High];apply Z.eqb_eq in Four;apply Z.ltb_lt in C,N,High;apply Z.leb_le in O,Low.
    pose proof (Z.div_mod (subgroup_output_count plan) 4 ltac:(lia));lia. }
  destruct Sizes as [Columns [Outputs [Four [Words WordLimit]]]].
  destruct (subgroup_recipe_source_events function plan recipe fuel cfg context entry (listed_memory entries) [] final groups Recipe Context GroupValue GroupRange Run)
    as [_ [root [events [RootRun [Chain [Captures [Bounds Coverage]]]]]]].
  assert (Safe:Forall (fun event=>0<=source_event_group event /\ 0<=source_event_column event<subgroup_column_count plan /\
    0<=source_event_group event*subgroup_column_count plan+source_event_column event<scalar_modulus Index64 Scalar.Index) events).
  { eapply Forall_impl;[|exact Bounds];intros event [[GroupLower GroupUpper] [ColLower ColUpper]].
    change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616;repeat split;nia. }
  destruct (subgroup_recipe_chain_writes function plan recipe cfg context entry root (listed_memory entries) _ _ values entries view
    (listed_memory entries) events final Recipe eq_refl Contract Noalias Parameters Output Context RootRun Chain Captures Safe ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admit [allocation [Present Live]]]].
  assert (Length:forall output,List.length (wso_payload plan recipe cfg context root (listed_memory entries) output)=4%nat)
    by (intros output;apply subgroup_output_epilogue_length).
  assert (Active:Z.to_nat (groups*subgroup_column_count plan)=(Z.to_nat groups*Z.to_nat (subgroup_column_count plan))%nat) by (apply Z2Nat.inj_mul;lia).
  assert (Bytes:byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation view) allocation
    (I32SubgroupLaunch.subgroup_reference_cells (wso_payload plan recipe cfg context root (listed_memory entries)) (seq 0 (Z.to_nat (groups*subgroup_column_count plan))) (allocation_cells allocation)))).
  { eapply subgroup_source_complete_bytes;[exact Chain|exact Writes|exact Present|rewrite Coverage,Active;apply Permutation_refl|exact Length]. }
  pose proof (wso_chain plan recipe cfg context root (listed_memory entries) view function Recipe entry _ values entries Contract Noalias Parameters Output Context RootRun
    _ _ _ Chain Captures Safe) as Sources.
  destruct (wso_root_view plan recipe cfg context root view function Recipe entry _ values entries Contract Parameters Output RootRun) as [RootOutput Flat].
  destruct (subgroup_recipe_root_loop_values function plan recipe cfg context entry root (listed_memory entries) Recipe Context RootRun)
    as [Zero [_ [Count [Initial [InitialRange _]]]]].
  destruct (subgroup_native_recipe_source_execution _ _ _ Recipe) as [Decode Controls].
  destruct (subgroup_source_function_checked _ _ _ Decode) as [_ [_ [Constants [RowPure ColumnPure]]]].
  unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls;destruct Controls as [_ ColumnControl].
  pose proof (subgroup_recipe_root_literal function plan recipe cfg context entry root (listed_memory entries) (source_columns syntax) Scalar.Index (subgroup_column_count plan)
    Recipe Context RootRun ColumnControl) as RootColumns.
  unfold make_bits in RootColumns;rewrite normalize_bits_small in RootColumns by (change (0<=subgroup_column_count plan<18446744073709551616);lia).
  (* the launch *)
  pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Prepare) as Origin.
  destruct (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Origin) as [Complete [_ [Settings Memory]]].
  destruct (wsr_selected _ _ _ _ _ _ _ _ Prepare) as [gpu [GpuMember KernelMember]].
  destruct Origin as [Module [_ [_ [Shape [_ [Start _]]]]]].
  change (source_contract_index target=Index64) in Index;change (decode_normalized_module (source_contract_index target) typed=Some (prepared_module invocation)) in Module.
  rewrite Index in Module;unfold wsb_checkb in Checked;rewrite Recipe,Module in Checked;apply Bool.andb_true_iff in Checked as [Syntax Kernels].
  rewrite forallb_forall in Kernels;specialize (Kernels _ GpuMember);cbn beta iota in Kernels;rewrite forallb_forall in Kernels;specialize (Kernels _ KernelMember).
  set (base:=normalized_rewrite_fresh_base function) in *;set (kernel:=prepared_kernel invocation) in *.
  unfold wsb_kernelb in Kernels;repeat rewrite Bool.andb_true_iff in Kernels;destruct Kernels as [[[Body Kernel_parameters] Attributions] Launch].
  apply structured_region_equalb_spec in Body;apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Kernel_parameters.
  destruct (decoded_function_attributions kernel) eqn:NoAttributions;[|discriminate];destruct Shape as [Block Grid];fold kernel in Block,Grid.
  destruct (property_known_block (decoded_function_properties kernel)) as [block|];[|discriminate];destruct (property_known_grid (decoded_function_properties kernel)) as [grid|];[|discriminate].
  cbn [optional_launch_size] in Block,Grid;repeat rewrite Bool.andb_true_iff in Launch;destruct Launch as [[[[[BX BY] BZ] GX] GY] GZ];apply Z.eqb_eq in BX,BY,BZ,GX,GY,GZ.
  fold kernel in Start;rewrite Body,Kernel_parameters in Start;unfold wsb_parameters in Start;fold values entries in Start.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Start) as [Globals [_ [_ [Instances _]]]].
  pose proof (wsr_no_instances _ _ _ _ Instances) as NoInstances.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Start) as [_ [_ [_ [_ Disjoint]]]].
  fold entries in Memory;rewrite NoInstances in Memory;unfold invocation_entries,extended_entries in Memory;cbn [invocation_reservations map] in Memory;rewrite app_nil_r in Memory.
  destruct (attributed_invocation_threads _ _ _ _ _ _ _ _ _ _ Start) as [launched [participants [_ [LaunchedSignature [LaunchedValues [_ [Participants Threads]]]]]]].
  assert (Launched:launched=arguments).
  { destruct (attach_arguments_exact _ _ _ Attached) as [A B];clear -A B LaunchedSignature LaunchedValues.
    revert arguments A B;generalize (decoded_function_parameters (subgroup_recipe_decoded recipe)) values LaunchedSignature LaunchedValues;clear.
    induction launched as [|[id ty binding] launched IH];intros parameters values Signature Values [|[id' ty' binding'] arguments] A B;subst;cbn in *;try discriminate;[reflexivity|].
    injection A as -> -> A;injection B as -> B;f_equal;eapply IH;[reflexivity|reflexivity|exact A|exact B]. }
  subst launched.
  assert (Started:forall thread,In thread (collective_threads (prepared_initial invocation)) -> collective_wait thread=None /\ collective_generation thread=0%N /\
    thread_state (collective_thread thread)=ThreadRunning ReturnExit [] (wsb_body base syntax) entry FinishThread).
  { intros thread Member;rewrite Threads in Member;apply in_map_iff in Member as [participant [<- Member]];rewrite Forall_forall in Participants.
    specialize (Participants _ Member);cbn [bind_attributions] in Participants;injection Participants as Environment.
    split;[reflexivity|split;[reflexivity|cbn;rewrite <-Environment;reflexivity]]. }
  assert (GridValue:settings_shape (collective_settings (prepared_initial invocation))=
    {|launch_grid:={|dim_x:=subgroup_output_count plan/4;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=128;dim_y:=1;dim_z:=1|}|}).
  { rewrite Settings;cbn [baseline_settings settings_shape];destruct (input_shape input) as [actual_grid actual_block];cbn [launch_grid launch_block] in Block,Grid;subst actual_grid actual_block.
    destruct grid,block;cbn in *;subst;reflexivity. }
  assert (Config:settings_memory (collective_settings (prepared_initial invocation))=cfg) by (rewrite Settings;reflexivity).
  assert (Width:launch_index_width (settings_limits (collective_settings (prepared_initial invocation)))=Index64) by (rewrite Settings;exact Index).
  assert (Closed:forall id,~In id (map fst (wsb_parameters recipe)) -> entry id=None).
  { intros id Out;destruct (entry id) as [binding|] eqn:Found;[|reflexivity];exfalso;apply Out.
    destruct (lookup_argument_entry _ _ _ Found) as [argument [Member [Id _]]];destruct (attach_arguments_exact _ _ _ Attached) as [Same _].
    unfold wsb_parameters;rewrite <-Same;unfold argument_signature;rewrite map_map;apply in_map_iff;exists argument;split;[exact Id|exact Member]. }
  assert (Readable:ct_views (view_allocation view) (wsb_views recipe) entry).
  { intros id Member;unfold wsb_views in Member;apply filter_In in Member as [Member Different];apply Bool.negb_true_iff,Nat.eqb_neq in Different.
    apply in_map_iff in Member as [[other ty] [Same Member]];cbn in Same;subst other;apply In_nth_error in Member as [position Position].
    destruct (Parameters _ _ _ Position) as [binding [Value Found]];exists binding;split;[exact Found|intros layout Layout].
    intros Bad;refine (Separated position view layout _ Output _ (eq_sym Bad)).
    - intros <-;unfold wsb_parameters in Position;rewrite Position in OutputPosition;apply Nat.eqb_eq in OutputPosition;contradiction.
    - unfold argument_view;rewrite Value;destruct binding;exact Layout. }
  assert (RootPure:forallb pure_prefix_instruction (source_root_prefix syntax)=true).
  { apply forallb_forall;intros instruction Member;apply (proj1 (forallb_forall _ _) Constants) in Member;destruct instruction;try discriminate;reflexivity. }
  assert (Frame:wso_frame (listed_memory entries) view (listed_memory entries)) by (split;[reflexivity|exists allocation,allocation;auto]).
  specialize (Sources Frame);rewrite Coverage,Forall_forall in Sources.
  rewrite <-Memory in Present,Length,Bytes,Sources;rewrite <-Config in Length,Bytes,Sources.
  destruct (wsp_runs (prepared_initial invocation) plan recipe context Context entry root view base Syntax) with (groups:=groups) (grid:=subgroup_output_count plan/4)
    (allocation:=allocation) (device:=device) as [Finish All].
  { rewrite Memory;intros id found Found;exact (checked_caller_global _ _ _ Globals Found). }
  { exact Flat. }
  { exact Closed. }
  { exact Readable. }
  { exact RootRun. }
  { exact RootPure. }
  { exact RowPure. }
  { exact ColumnPure. }
  { change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616;change (scalar_half Index64 Scalar.Index) with 9223372036854775808 in GroupRange;lia. }
  { change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616;lia. }
  { unfold wso_count;rewrite Z2Nat.id by lia;change (scalar_half Index64 Scalar.Index) with 9223372036854775808;lia. }
  { exact InitialRange. }
  { exact Zero. }
  { eapply pure_prefix_preserves_existing;[exact RootRun|exact GroupValue]. }
  { exact RootColumns. }
  { exact Count. }
  { exact Initial. }
  { exact RootOutput. }
  { intros output Below;apply Sources,in_seq;lia. }
  { exact Width. }
  { exact Complete. }
  { exact GridValue. }
  { lia. }
  { lia. }
  { exact Started. }
  { exact (contract_argument_environment_injective _ _ _ _ _ _ _ Contract Identity Attached). }
  { rewrite Memory;rewrite Memory in Disjoint;exact Disjoint. }
  { exact Present. }
  { exact Length. }
  { exact Premise. }
  split;[exact Finish|intros schedule state trace Reached;destruct (All _ _ _ Reached) as [Order [Defined Stuck]];split;[exact Order|split;[exact Defined|]]].
  intros Maximal;destruct (Stuck Maximal) as [Finished Same];split;[exact Finished|].
  eapply byte_memory_equiv_trans;[exact Bytes|apply byte_memory_equiv_sym;exact Same].
Qed.
