(** * End-to-end refinement of the [redux.sync] subgroup warp program

    Proves [wsg_redux_refines]: for every session, selected plan and accepted
    caller, the serial source has a result [final]. On any device satisfying
    [redux_sync_conformance] ([a100_redux_sync_conformance] or
    [h100_redux_sync_conformance]), every accepted launch of [wsg_redux_program]
    can finish; every run is phase-ordered, never undefined, and terminates with
    memory [final]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StaticTypes RuntimeBinding RuntimeTypes RuntimeMemory StructuredIR RuntimeStructured ExecutionOutcome NormalizedTypes NormalizedStructured
  NormalizedDeclarations WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxReduxSync Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory KernelArguments Memref MemoryEquivalence AddressBinding FixedViews LaunchContext ThreadStep Interleaving Invocation StaticScratch
  StaticAttributions AttributedInvocation SerialInvocation NormalizedInvocation Barrier AccessEvents Trace Ordering Progress LaunchCoverage CollectiveRank PhaseAdmission I32Subgroup I32SubgroupLaunch WarpExchange.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import admission.SourceAdmission base.NativeArgumentSeparation base.ContractInitialization prefix.PurePrefix execution.IterationControl
  execution.RegionComparison execution.StructuredEquality correspondence.OriginalInputOutputEvents integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
  integer.SubgroupNativeOrigin integer.SubgroupRecipeFacts integer.SubgroupSourceRecipe integer.SubgroupSourceExecution integer.SubgroupSourceEvents
  integer.SubgroupSourceWrites integer.SubgroupKernelWrites integer.SubgroupRootCaptures integer.SubgroupOutputObservation integer.SubgroupContractInputs
  integer.I32SubgroupArithmetic integer.I32SubgroupExecution integer.I32SubgroupEpilogue integer.I32SubgroupMemory integer.I32SubgroupLaunch integer.I32SubgroupRefinement
  integer.ReduxSyncTheory rewrite.NormalizedSourceRewrite phases.PhaseRun phases.SegmentRun phases.SegmentFold phases.PhasePlan phases.PhaseCertificate phases.PhaseViews phases.ScalarSteps
  warpexchange.CodeTransport warpexchange.WarpFill warpexchange.WarpPending warpexchange.WarpReduxRuns.
From Kcert.Analyses.integer Require Import SubgroupNativePlan.
From Kcert.Emit Require Import SubgroupNativeAdmission ContractBoundsPrinter WarpProgramPrinter.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission.
From Kcert.Forms Require Import row_scan_stage.StagedThread row_scan_stage.StagedControl row_scan_stage.StagedViews.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram SubgroupBody SubgroupSource SubgroupSteps SubgroupFold SubgroupHead SubgroupTail SubgroupThread SubgroupGeometry SubgroupFilled SubgroupPool SubgroupRefinement.
Import ListNotations.
Open Scope list_scope.
Open Scope Z_scope.

Local Notation i32 value := (ScalarBinding (Bits (Integer W32) value)).

(** ** Arithmetic equivalence between [redux.sync.add.s32] and [subgroup_i32_fold] *)

Lemma fold_left_add_map_eq : forall (f : nat -> Z) (ls : list nat) (init : Z),
  fold_left (fun acc l => acc + f l) ls init = init + fold_right Z.add 0 (map f ls).
Proof.
  intros f ls; induction ls as [|l ls IH]; intros init; cbn; [lia|].
  rewrite IH; lia.
Qed.

Theorem redux_warp_add_eq_subgroup_fold : forall (words : nat -> Z),
  redux_warp_eval ReduxAdd words = subgroup_i32_fold (map words subgroup_members) 0.
Proof.
  intros words.
  rewrite redux_warp_add_mod, subgroup_fold_sum.
  unfold subgroup_members, u32_modulus, subgroup_i32_modulus.
  rewrite fold_left_add_map_eq. reflexivity.
Qed.

Lemma redux_warp_add_range : forall (words : nat -> Z),
  0 <= redux_warp_eval ReduxAdd words < subgroup_i32_modulus.
Proof.
  intros words. rewrite redux_warp_add_eq_subgroup_fold. apply subgroup_fold_range.
Qed.

(** ** Single-redux filled body and pending list *)

Definition wsrg_redux base : wp_redux :=
  {| wpr_result := wsb_sum base 5; wpr_word := wsb_partial base; wpr_op := ReduxAdd |}.
Definition wsrg_reduxes base : list wp_redux := [wsrg_redux base].
Definition wsrg_exchanges base : list wp_exchange := map wx_of_redux (wsrg_reduxes base).

Definition wsrg_filled_body recipe base (total : Z) : structured_region :=
  let syntax := subgroup_recipe_source recipe in
  fold_right RegionDo (RegionEnd ReturnExit [])
    (wsb_head base syntax ++
     [wsb_fold base syntax; ScalarInstruction (wsb_sum base 5) (wf_constant total) []] ++
     wsb_tail base syntax).

Section ReduxFilled.
Variable base : nat.
Local Notation exchanges := (wsrg_exchanges base).

Lemma wsrg_find_total : wf_find exchanges (wsb_sum base 5) = Some (wx_of_redux (wsrg_redux base)).
Proof.
  unfold wf_find, wsrg_exchanges, wsrg_reduxes, wsrg_redux, wx_of_redux; cbn.
  rewrite Nat.eqb_refl; reflexivity.
Qed.

Lemma wsrg_find_other : forall id, id <> wsb_sum base 5 -> wf_find exchanges id = None.
Proof.
  intros id Diff; unfold wf_find, wsrg_exchanges, wsrg_reduxes, wsrg_redux, wx_of_redux, wsb_sum in *; cbn.
  destruct (Nat.eqb_spec (base + 24) id); [lia|reflexivity].
Qed.

Definition wsrg_far instruction := forall id, In id (ct_defines instruction) -> id <> wsb_sum base 5.

Lemma wsrg_fill_far : forall answer instruction, wsrg_far instruction -> wf_instruction exchanges answer instruction = instruction.
Proof.
  intros answer instruction Far; destruct instruction; try reflexivity; cbn [wf_instruction].
  rewrite wsrg_find_other; [reflexivity|apply Far; left; reflexivity].
Qed.

Lemma wsrg_fill_all_far : forall answer code, Forall wsrg_far code -> map (wf_instruction exchanges answer) code = code.
Proof.
  intros answer code Far; induction Far as [|instruction code Far _ IH]; [reflexivity|cbn [map]; rewrite (wsrg_fill_far _ _ Far), IH; reflexivity].
Qed.

Lemma wsrg_pending_far : forall code, Forall wsrg_far code ->
  flat_map (fun instruction => match instruction with
    | ScalarInstruction result _ _ => match wf_find exchanges result with Some ex => [ex] | None => [] end
    | _ => [] end) code = [].
Proof.
  intros code Far; induction Far as [|instruction code Far _ IH]; [reflexivity|cbn [flat_map]; rewrite IH, app_nil_r].
  destruct instruction; try reflexivity; rewrite wsrg_find_other; [reflexivity|apply Far; left; reflexivity].
Qed.

Variable recipe : subgroup_native_recipe.
Local Notation syntax := (subgroup_recipe_source recipe).
Hypothesis checked : wsb_syntaxb base recipe = true.

Lemma wsrg_far_code : forall code, (forall id, In id (flat_map ct_defines code) -> id <> wsb_sum base 5) -> Forall wsrg_far code.
Proof. intros code Far; apply Forall_forall; intros instruction Member id Defined; apply Far, in_flat_map; exists instruction; auto. Qed.

Lemma wsrg_head_far : Forall wsrg_far (wsb_head base syntax).
Proof.
  destruct (wsx_ids_checked _ _ checked) as [code [next [later Ids]]].
  apply wsrg_far_code; unfold wsb_head; intros id Member; rewrite !flat_map_app, !in_app_iff in Member.
  assert (Outer : In id (wsb_outer syntax) \/ In id (flat_map ct_defines (wsb_setup base syntax)))
    by (unfold wsb_outer; rewrite !flat_map_app, !in_app_iff; tauto).
  destruct Outer as [Outer|Setup]; [destruct (ids_outer_far _ _ _ _ _ Ids _ Outer) as [_ [_ [_ Far]]]; unfold wsb_sum; lia|].
  destruct (ids_group _ _ _ _ _ Ids) as [_ [_ Group]], (ids_column _ _ _ _ _ Ids) as [_ Column].
  cbn [flat_map ct_defines wsb_setup app In] in Setup.
  unfold wsb_c32, wsb_c4, wsb_zero, wsb_bid, wsb_tid, wsb_warp, wsb_lane, wsb_blockbase, wsb_output, wsb_active, wsb_inbounds, wsb_sum in *; lia.
Qed.

Lemma wsrg_tail_far : Forall wsrg_far (wsb_tail base syntax).
Proof. apply wsrg_far_code; cbn [flat_map ct_defines wsb_tail app In]; unfold wsb_writer, wsb_go, wsb_sum; lia. Qed.

Lemma wsrg_fold_far : Forall wsrg_far [wsb_fold base syntax].
Proof. apply wsrg_far_code; intros id []. Qed.

Lemma wsrg_fill_code : forall answer kind ids code,
  wf_region exchanges answer (fold_right RegionDo (RegionEnd kind ids) code) =
  fold_right RegionDo (RegionEnd kind ids) (map (wf_instruction exchanges answer) code).
Proof. intros answer kind ids; induction code as [|instruction code IH]; [reflexivity|cbn [fold_right wf_region map]; rewrite IH; reflexivity]. Qed.

Lemma wsrg_filled : forall answer total,
  answer (wx_of_redux (wsrg_redux base)) = total ->
  wf_region exchanges answer (wsb_redux_body base syntax) = wsrg_filled_body recipe base total.
Proof.
  intros answer total Same; unfold wsb_redux_body, wsrg_filled_body.
  rewrite wsrg_fill_code, !map_app.
  rewrite (wsrg_fill_all_far _ _ wsrg_head_far), (wsrg_fill_all_far _ _ wsrg_tail_far).
  cbn [map].
  rewrite (wsrg_fill_far _ _ (Forall_inv wsrg_fold_far)).
  unfold wsb_redux; cbn [wf_instruction].
  rewrite wsrg_find_total, Same. reflexivity.
Qed.

Lemma wsrg_body_pending : wf_region_pending exchanges (wsb_redux_body base syntax) = exchanges.
Proof.
  unfold wsb_redux_body.
  assert (Hcode : forall kind ids code,
    wf_region_pending exchanges (fold_right RegionDo (RegionEnd kind ids) code) =
    flat_map (fun instruction => match instruction with
      | ScalarInstruction result _ _ => match wf_find exchanges result with Some ex => [ex] | None => [] end
      | _ => [] end) code).
  { intros kind ids; induction code as [|instruction code IH]; [reflexivity|].
    cbn [fold_right wf_region_pending flat_map]; rewrite <- IH; destruct instruction; try reflexivity;
    destruct (wf_find exchanges result); reflexivity. }
  rewrite Hcode, !flat_map_app.
  rewrite (wsrg_pending_far _ wsrg_head_far), (wsrg_pending_far _ wsrg_tail_far).
  unfold wsb_redux, wsb_fold; cbn [flat_map app]. rewrite app_nil_r, wsrg_find_total. reflexivity.
Qed.

Lemma wsrg_body_views : forall total, phase_fixed_views_region (wsrg_filled_body recipe base total) = true.
Proof.
  intros total; destruct (wsx_ids_checked _ _ checked) as [code [next [later Ids]]].
  unfold wsrg_filled_body.
  apply wsp_region_views; unfold wsb_head; rewrite !forallb_app, !Bool.andb_true_iff; split; [|split].
  - destruct (ids_root_flow _ _ _ _ _ Ids) as [l Root]; pose proof (wsh_chain_flow (wsb_views recipe) _ _ (ids_chain _ _ _ _ _ Ids)) as Chain.
    apply wsp_flow_views in Root, Chain; rewrite forallb_app, Bool.andb_true_iff in Chain; destruct Chain as [Row Column].
    split; [exact Root|split; [reflexivity|split; [exact Row|exact Column]]].
  - pose proof (ids_word _ _ _ _ _ Ids) as Word; unfold wsb_word_code in Word.
    destruct (wsb_flat (source_word_region syntax)) as [[found ids]|] eqn:Flat; [|discriminate]; destruct ids as [|id [|]]; try discriminate.
    injection Word as -> ->; apply wsf_flat in Flat; cbn [forallb wsb_fold wsb_for phase_fixed_views_instruction phase_fixed_views_region]; rewrite Flat.
    rewrite (wsp_region_views _ _ _ (wsp_flow_views _ _ _ _ (ids_word_flow _ _ _ _ _ Ids))); reflexivity.
  - reflexivity.
Qed.
End ReduxFilled.

(** ** Single-thread execution of the filled [redux.sync] body *)

Section ReduxThread.
Variable plan : i32_subgroup_plan.
Variable recipe : subgroup_native_recipe.
Variable cfg : byte_memory_config.
Variable source_context : thread_execution_context.
Hypothesis source_checked : check_execution_context Index64 source_context = Returned tt.
Variables entry root : runtime_environment.
Variable snapshot : byte_memory.
Variable view : memref_descriptor.
Variable base : nat.
Local Notation syntax := (subgroup_recipe_source recipe).
Local Notation ids := (source_epilogue syntax).
Local Notation forbidden := (view_allocation view).
Local Notation count := (wso_count plan).
Local Notation columns := (subgroup_column_count plan).
Local Notation modulus := (scalar_modulus Index64 Index).
Hypothesis syntax_checked : wsb_syntaxb base recipe = true.
Hypothesis global : forall id allocation, snapshot id = Some allocation -> allocation_domain allocation = GlobalDomain.
Hypothesis flat : view_element view = Store32 /\ view_offset view = 0 /\ view_strides view = [1].
Hypothesis closed : forall id, ~ In id (map fst (wsb_parameters recipe)) -> entry id = None.
Hypothesis readable : ct_views forbidden (wsb_views recipe) entry.
Hypothesis root_run : eval_pure_prefix Index64 source_context (source_root_prefix syntax) entry = Returned root.
Hypothesis root_pure : forallb pure_prefix_instruction (source_root_prefix syntax) = true.
Hypothesis row_pure : forallb pure_prefix_instruction (source_row_prefix syntax) = true.
Hypothesis column_pure : forallb pure_prefix_instruction (source_column_prefix syntax) = true.
Variables groups initial : Z.
Hypothesis groups_range : 0 <= groups < modulus.
Hypothesis columns_range : 0 < columns < modulus.
Hypothesis active_range : groups * columns < modulus.
Hypothesis count_range : Z.of_nat count + 32 < scalar_half Index64 Index.
Hypothesis initial_range : 0 <= initial < subgroup_i32_modulus.
Hypothesis root_zero : root (source_zero syntax) = Some (ScalarBinding (Bits Index 0)).
Hypothesis root_groups : root (source_groups syntax) = Some (ScalarBinding (Bits Index groups)).
Hypothesis root_columns : root (source_columns syntax) = Some (ScalarBinding (Bits Index columns)).
Hypothesis root_count : root (source_count syntax) = Some (ScalarBinding (Bits Index (Z.of_nat count))).
Hypothesis root_initial : root (source_initial syntax) = Some (ScalarBinding (Bits (Integer W32) initial)).
Hypothesis root_output : root (epi_output ids) = Some (FloatingMemrefBinding Binary32 view).
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Variables block thread : Z.
Variable output : nat.
Hypothesis block_value : dim_x (context_block_coordinates launch) = block.
Hypothesis thread_value : dim_x (context_thread_coordinates launch) = thread.
Hypothesis block_range : 0 <= block < 2147483648.
Hypothesis thread_range : 0 <= thread < 128.
Hypothesis position : Z.of_nat output = block * 4 + thread / 32.
Hypothesis active : (Z.of_nat output <? groups * columns) = true -> wso_output plan recipe cfg source_context root snapshot view output.
Variable total : Z.
Hypothesis total_range : 0 <= total < subgroup_i32_modulus.
Local Notation writer := ((Z.of_nat output <? groups * columns) && (thread mod 32 =? 0)).
Hypothesis writer_total : writer = true -> subgroup_i32_add total initial = wso_total plan recipe cfg source_context root snapshot output.

Local Notation run := (phase_run Index64 cfg context).
Local Notation body := (wsrg_filled_body recipe base total).
Local Notation partial_val := (wsx_partial plan recipe cfg source_context root snapshot groups output (Z.to_nat (thread mod 32))).

Lemma wsrg_thread : exists steps final,
  run (ThreadRunning ReturnExit [] body entry FinishThread) snapshot steps ThreadFinished final /\
  (exists first rest env next, steps = first ++ rest /\
    run (ThreadRunning ReturnExit [] body entry FinishThread) snapshot first
      (ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wsb_sum base 5) (wf_constant total) []) next) env FinishThread) snapshot /\
    env (wsb_partial base) = Some (i32 partial_val)) /\
  wsx_events plan recipe cfg source_context root snapshot view groups thread output steps.
Proof.
  destruct (wsx_ids_checked _ _ syntax_checked) as [code [next [later Ids]]].
  destruct (ids_group _ _ _ _ _ Ids) as [GroupFree [GroupColumn GroupFar]], (ids_column _ _ _ _ _ Ids) as [ColumnFree ColumnFar].
  destruct (wsh_head syntax base cfg source_context source_checked limits launch checked width snapshot global forbidden (wsb_views recipe) entry root entry
    root_run root_pure row_pure column_pure (ids_root_flow _ _ _ _ _ Ids) (ids_chain _ _ _ _ _ Ids) (ids_outer _ _ _ _ _ Ids)
    (fun id Member => proj2 (ids_outer_far _ _ _ _ _ Ids id Member)) GroupFar ColumnFar GroupColumn
    (fun id Member => closed _ (proj1 (ids_outer_far _ _ _ _ _ Ids id Member))) (closed _ GroupFree) (closed _ ColumnFree)
    (fun id Range => closed _ (ids_own _ _ _ _ _ Ids id Range)) (fun id value Found => Found) readable block thread groups columns output
    block_value thread_value block_range thread_range position groups_range columns_range active_range root_groups root_columns)
    as [head [env [Head [HeadReads [Views [Old [At [Frame Parents]]]]]]]].
  assert (OwnOpen : forall id, (base + 11 <= id <= base + 24)%nat -> env id = None).
  { intros id Range; rewrite Frame; [apply closed, (ids_own _ _ _ _ _ Ids); lia| | | |lia].
    - intros Bad; destruct (ids_outer_far _ _ _ _ _ Ids _ Bad) as [_ [_ [_ Far]]]; lia.
    - intros ->; lia.
    - intros ->; lia. }
  assert (WordsOpen : forall code' next' later', wsx_ids base recipe code' next' later' ->
    forall id, In id (source_induction syntax :: source_carry syntax :: flat_map ct_defines code') -> env id = None).
  { intros c n l I id Member; destruct (ids_words_far _ _ _ _ _ I _ Member) as [Free [Outer [Group [Column Far]]]].
    rewrite Frame; [exact (closed _ Free)|exact Outer|exact Group|exact Column|lia]. }
  set (a_fake := fun k : nat => match k with O => (total - partial_val) mod subgroup_i32_modulus | S _ => 0 end).
  assert (Hfake_word : wsx_word a_fake partial_val 5 = total).
  { cbn [wsx_word a_fake]; unfold subgroup_i32_add.
    rewrite !Z.add_0_r, !Z.mod_mod by (unfold subgroup_i32_modulus; lia).
    rewrite Z.add_mod_idemp_r by (unfold subgroup_i32_modulus; lia).
    replace (partial_val + (total - partial_val)) with total by lia.
    apply Z.mod_small; exact total_range. }
  assert (Hfake_total : writer = true -> subgroup_i32_add (wsx_word a_fake partial_val 5) initial = wso_total plan recipe cfg source_context root snapshot output).
  { rewrite Hfake_word; exact writer_total. }
  destruct (wsx_fold_run plan recipe cfg source_context source_checked root snapshot view base syntax_checked global
    groups initial count_range root_count limits launch checked thread output active a_fake Hfake_total env
    At Views Old OwnOpen WordsOpen Parents) as [fold [Fold FoldReads]].
  set (start_env := extend env (wsb_partial base) (i32 partial_val)) in *.
  assert (Partial : start_env (wsb_partial base) = Some (i32 partial_val)) by (unfold start_env, extend; rewrite Nat.eqb_refl; reflexivity).
  assert (Same : forall id, id <> wsb_partial base -> start_env id = env id)
    by (intros id Other; unfold start_env, extend; destruct (Nat.eqb_spec id (wsb_partial base)); [contradiction|reflexivity]).
  assert (SumOpen : start_env (wsb_sum base 5) = None) by (rewrite Same by (unfold wsb_sum, wsb_partial; lia); apply OwnOpen; unfold wsb_sum; lia).
  set (after_redux := extend start_env (wsb_sum base 5) (i32 total)) in *.
  assert (ReduxStep : code_run Index64 cfg context ReturnExit [] [ScalarInstruction (wsb_sum base 5) (wf_constant total) []] start_env snapshot [None] after_redux snapshot).
  { apply code_run_single; intros rest.
    eapply segment_scalar; [exact checked|reflexivity|apply wst_eval_word, total_range|apply bind_fresh_extend; exact SumOpen]. }
  assert (AfterSum : after_redux (wsb_sum base 5) = Some (i32 total)) by (unfold after_redux, extend; rewrite Nat.eqb_refl; reflexivity).
  assert (AfterOther : forall id, id <> wsb_sum base 5 -> id <> wsb_partial base -> after_redux id = env id).
  { intros id D1 D2; unfold after_redux, extend; destruct (Nat.eqb_spec id (wsb_sum base 5)); [contradiction|apply Same; exact D2]. }
  assert (Kept : forall id value, env id = Some value -> after_redux id = Some value).
  { intros id value Found; rewrite AfterOther; [exact Found| |].
    - intros ->; rewrite OwnOpen in Found by (unfold wsb_sum; lia); discriminate.
    - intros ->; rewrite OwnOpen in Found by (unfold wsb_partial; lia); discriminate. }
  destruct At as [_ [_ [Lane Inbounds]]].
  destruct (wsx_tail_run plan recipe cfg source_context root snapshot view base syntax_checked global flat groups initial initial_range
    root_zero root_initial root_output limits launch checked thread output active a_fake Hfake_total after_redux)
    as [tail [after [final [Tail Events]]]].
  { exact (Kept _ _ Lane). }
  { exact (Kept _ _ Inbounds). }
  { intros id value Found; exact (Kept _ _ (Old _ _ Found)). }
  { rewrite Hfake_word; exact AfterSum. }
  { intros id Member; destruct (Views id Member) as [binding [Found Far]]; exists binding; split; [exact (Kept _ _ Found)|exact Far]. }
  { rewrite AfterOther by (unfold wsb_writer, wsb_sum, wsb_partial; lia); apply OwnOpen; unfold wsb_writer; lia. }
  { rewrite AfterOther by (unfold wsb_go, wsb_sum, wsb_partial; lia); apply OwnOpen; unfold wsb_go; lia. }
  { intros id Member; destruct (ids_epilogue_far _ _ _ _ _ Ids _ Member) as [Free [Outer [Group [Column Far]]]].
    rewrite AfterOther by (unfold wsb_sum, wsb_partial; lia); rewrite Frame; [exact (closed _ Free)|exact Outer|exact Group|exact Column|lia]. }
  { intros Active parent Parent id value Found; exact (Kept _ _ (Parents Active _ Parent _ _ Found)). }
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Head Fold) as Early.
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Early ReduxStep) as Middle.
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Middle Tail) as Whole.
  exists ((((head ++ fold) ++ [None]) ++ tail) ++ [None]), final; split; [|split].
  - unfold body, wsrg_filled_body; apply phase_run_app; eexists _, _; split.
    + replace ((((wsb_head base syntax ++ [wsb_fold base syntax]) ++ [ScalarInstruction (wsb_sum base 5) (wf_constant total) []]) ++ wsb_tail base syntax))
        with (wsb_head base syntax ++ [wsb_fold base syntax; ScalarInstruction (wsb_sum base 5) (wf_constant total) []] ++ wsb_tail base syntax)
        in Whole by (rewrite <- !app_assoc; reflexivity).
      exact (Whole _ FinishThread).
    + econstructor; [unfold step_thread; rewrite checked; reflexivity|reflexivity|constructor].
  - exists (head ++ fold), ([None] ++ tail ++ [None]), start_env, (fold_right RegionDo (RegionEnd ReturnExit []) (wsb_tail base syntax)).
    split; [rewrite <- !app_assoc; reflexivity|split].
    + unfold body, wsrg_filled_body.
      replace (wsb_head base syntax ++ [wsb_fold base syntax; ScalarInstruction (wsb_sum base 5) (wf_constant total) []] ++ wsb_tail base syntax)
        with ((wsb_head base syntax ++ [wsb_fold base syntax]) ++ (ScalarInstruction (wsb_sum base 5) (wf_constant total) [] :: wsb_tail base syntax))
        by (rewrite <- !app_assoc; reflexivity).
      rewrite fold_right_app; exact (Early _ FinishThread).
    + exact Partial.
  - destruct Events as [reads [Reads Events]]; exists (run_events (head ++ fold) ++ reads); split.
    + intros read Member; apply in_app_or in Member as [Member|Member]; [|exact (Reads _ Member)].
      rewrite run_events_app in Member; apply in_app_or in Member as [Member|Member]; [exact (HeadReads _ Member)|exact (FoldReads _ Member)].
    + assert (All : run_events ((((head ++ fold) ++ [None]) ++ tail) ++ [None]) = run_events (head ++ fold) ++ run_events tail).
      { rewrite !run_events_app; cbn; rewrite !app_nil_r; reflexivity. }
      rewrite All; destruct (wsh_active groups columns output && (thread mod 32 =? 0)); [destruct Events as [event [Events Written]]; exists event; split; [rewrite Events, app_assoc; reflexivity|exact Written]|
        rewrite Events; reflexivity].
Qed.
End ReduxThread.

(** ** Pool-level runs of [wsg_redux_program] *)

Section ReduxPool.
Variable initial : barrier_state.
Local Notation threads := (collective_threads initial).
Local Notation settings := (collective_settings initial).
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Local Notation snapshot := (collective_memory initial).
Variable plan : i32_subgroup_plan.
Variable recipe : subgroup_native_recipe.
Variable source_context : thread_execution_context.
Hypothesis source_checked : check_execution_context Index64 source_context = Returned tt.
Variables entry root : runtime_environment.
Variable view : memref_descriptor.
Variable base : nat.
Local Notation syntax := (subgroup_recipe_source recipe).
Local Notation ids := (source_epilogue syntax).
Local Notation forbidden := (view_allocation view).
Local Notation count := (wso_count plan).
Local Notation columns := (subgroup_column_count plan).
Local Notation modulus := (scalar_modulus Index64 Index).
Hypothesis syntax_checked : wsb_syntaxb base recipe = true.
Hypothesis global : forall id allocation, snapshot id = Some allocation -> allocation_domain allocation = GlobalDomain.
Hypothesis flat : view_element view = Store32 /\ view_offset view = 0 /\ view_strides view = [1].
Hypothesis closed : forall id, ~ In id (map fst (wsb_parameters recipe)) -> entry id = None.
Hypothesis readable : ct_views forbidden (wsb_views recipe) entry.
Hypothesis root_run : eval_pure_prefix Index64 source_context (source_root_prefix syntax) entry = Returned root.
Hypothesis root_pure : forallb pure_prefix_instruction (source_root_prefix syntax) = true.
Hypothesis row_pure : forallb pure_prefix_instruction (source_row_prefix syntax) = true.
Hypothesis column_pure : forallb pure_prefix_instruction (source_column_prefix syntax) = true.
Variable groups : Z.
Hypothesis groups_range : 0 <= groups < modulus.
Hypothesis columns_range : 0 < columns < modulus.
Hypothesis count_range : Z.of_nat count + 32 < scalar_half Index64 Index.
Hypothesis initial_range : 0 <= subgroup_native_initial_bits plan < subgroup_i32_modulus.
Hypothesis root_zero : root (source_zero syntax) = Some (ScalarBinding (Bits Index 0)).
Hypothesis root_groups : root (source_groups syntax) = Some (ScalarBinding (Bits Index groups)).
Hypothesis root_columns : root (source_columns syntax) = Some (ScalarBinding (Bits Index columns)).
Hypothesis root_count : root (source_count syntax) = Some (ScalarBinding (Bits Index (Z.of_nat count))).
Hypothesis root_initial : root (source_initial syntax) = Some (ScalarBinding (Bits (Integer W32) (subgroup_native_initial_bits plan))).
Hypothesis root_output : root (epi_output ids) = Some (FloatingMemrefBinding Binary32 view).
Hypothesis source : forall output, Z.of_nat output < groups * columns -> wso_output plan recipe cfg source_context root snapshot view output.
Hypothesis width : launch_index_width limits = Index64.
Hypothesis complete : launch_pool_complete initial.
Variable grid : Z.
Hypothesis shape : settings_shape settings = {| launch_grid := {| dim_x := grid; dim_y := 1; dim_z := 1 |}; launch_block := {| dim_x := 128; dim_y := 1; dim_z := 1 |} |}.
Hypothesis grid_bound : grid <= 2147483648.
Hypothesis grid_outputs : groups * columns <= 4 * grid.
Hypothesis started : forall thread, In thread threads -> collective_wait thread = None /\ collective_generation thread = 0%N /\
  thread_state (collective_thread thread) = ThreadRunning ReturnExit [] (wsb_redux_body base syntax) entry FinishThread.
Hypothesis injective : environment_views descriptor_injective entry.
Hypothesis disjoint : allocations_disjoint snapshot.
Variable allocation : byte_allocation.
Hypothesis present : snapshot forbidden = Some allocation.
Hypothesis payload_length : forall output, List.length (wso_payload plan recipe cfg source_context root snapshot output) = 4%nat.

Local Notation reduxes := (wsrg_reduxes base).
Local Notation exchanges := (wsrg_exchanges base).
Definition wsrg_output thread := Z.to_nat (wsg_block thread * 4 + wx_thread_x thread / 32).
Definition wsrg_partials output := wsx_partial plan recipe cfg source_context root snapshot groups output.
Definition wsrg_total output := redux_warp_eval ReduxAdd (wsrg_partials output).
Definition wsrg_word index (_ : wp_redux) := match nth_error threads index with
  | Some thread => wsrg_partials (wsrg_output thread) (wx_lane thread) | None => 0 end.
Definition wsrg_answer index (_ : wp_exchange) := match nth_error threads index with
  | Some thread => wsrg_total (wsrg_output thread) | None => 0 end.
Definition wsrg_writer thread := (Z.of_nat (wsrg_output thread) <? groups * columns) && (wx_thread_x thread mod 32 =? 0).
Local Notation context thread := (PhysicalContext limits (thread_context (collective_thread thread))).
Local Notation fbody thread := (ThreadRunning ReturnExit [] (wsrg_filled_body recipe base (wsrg_total (wsrg_output thread))) entry FinishThread).

Lemma wsrg_position : forall thread, In thread threads -> Z.of_nat (wsrg_output thread) = wsg_block thread * 4 + wx_thread_x thread / 32 /\ 0 <= wx_thread_x thread / 32 < 4.
Proof.
  intros thread Member; pose proof (wsg_thread initial complete grid shape _ Member) as Placed; pose proof (placed_x _ _ _ Placed); pose proof (placed_block _ _ _ Placed).
  assert (Warp : 0 <= wx_thread_x thread / 32 < 4) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
  unfold wsrg_output; rewrite Z2Nat.id by lia; auto.
Qed.

Lemma wsrg_checked : forall thread, In thread threads -> check_execution_context Index64 (context thread) = Returned tt /\
  check_bound_launch_context limits (settings_shape settings) (thread_context (collective_thread thread)) = Returned tt.
Proof.
  intros thread Member; pose proof (wsg_thread initial complete grid shape _ Member) as Placed.
  assert (Check : check_launch_context limits (thread_context (collective_thread thread)) = Returned tt) by (apply wsp_launch_checked, (placed_context _ _ _ Placed)).
  split; [cbn [check_execution_context]; rewrite width; exact Check|].
  unfold check_bound_launch_context; rewrite (placed_launch _ _ _ Placed), (proj2 (launch_shape_eqb_spec _ _) eq_refl); exact Check.
Qed.

Definition wsrg_thread_run thread steps := exists final,
  phase_run Index64 cfg (context thread) (fbody thread) snapshot steps ThreadFinished final /\
  (exists first rest env next, steps = first ++ rest /\
    phase_run Index64 cfg (context thread) (fbody thread) snapshot first
      (ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wsb_sum base 5) (wf_constant (wsrg_total (wsrg_output thread))) []) next) env FinishThread) snapshot /\
    env (wsb_partial base) = Some (i32 (wsrg_partials (wsrg_output thread) (wx_lane thread)))) /\
  wsx_events plan recipe cfg source_context root snapshot view groups (wx_thread_x thread) (wsrg_output thread) steps.

Lemma wsrg_thread_exists : forall thread, In thread threads -> exists steps, wsrg_thread_run thread steps.
Proof.
  intros thread Member; pose proof (wsg_thread initial complete grid shape _ Member) as Placed; destruct (wsrg_position _ Member) as [Position Warp].
  pose proof (placed_block _ _ _ Placed) as Block.
  destruct (wsrg_thread plan recipe cfg source_context source_checked entry root snapshot view base syntax_checked global flat closed readable root_run root_pure row_pure column_pure
    groups (subgroup_native_initial_bits plan) groups_range columns_range ltac:(change modulus with 18446744073709551616; lia) count_range initial_range
    root_zero root_groups root_columns root_count root_initial root_output limits (thread_context (collective_thread thread)) (proj1 (wsrg_checked _ Member)) width
    (wsg_block thread) (wx_thread_x thread) (wsrg_output thread) eq_refl eq_refl ltac:(lia) (placed_x _ _ _ Placed) Position
    (fun Active => source _ (proj1 (Z.ltb_lt _ _) Active)) (wsrg_total (wsrg_output thread)) (redux_warp_add_range _)) as [steps [final Run]]; [|exists steps, final; exact Run].
  intros Writer; apply Bool.andb_true_iff in Writer as [Active _].
  unfold wsrg_total. rewrite redux_warp_add_eq_subgroup_fold.
  unfold wso_total; rewrite <- subgroup_partitioned_value_exact; unfold subgroup_i32_add at 1 2; rewrite Z.add_comm; do 3 f_equal.
  apply map_ext; intros lane; unfold wsrg_partials, wsx_partial, wsh_active; rewrite Active; reflexivity.
Qed.

Section ReduxPlan.
Variable steps : nat -> list (option byte_access_event).
Hypothesis runs : forall index thread, nth_error threads index = Some thread -> wsrg_thread_run thread (steps index).
Local Notation start := (wf_state exchanges wsrg_answer initial).
Definition wsrg_plan := {| plan_phases := fun _ => 0%nat; plan_site := fun _ _ => 0%N; plan_loops := fun _ _ => [];
  plan_start := fun index _ => match nth_error threads index with Some thread => fbody thread | None => ThreadFinished end;
  plan_steps := fun index _ => steps index; plan_stop := fun _ _ => ThreadFinished |}.

Lemma wsrg_filled_thread : forall index thread, nth_error (collective_threads start) index = Some thread -> exists origin,
  nth_error threads index = Some origin /\ thread = wf_thread exchanges (wsrg_answer index) origin /\
  thread_state (collective_thread thread) = fbody origin /\ thread_context (collective_thread thread) = thread_context (collective_thread origin) /\
  collective_wait thread = None /\ collective_generation thread = 0%N.
Proof.
  intros index thread Found; cbn [wf_state with_collective collective_threads] in Found; rewrite wf_threads_nth in Found; cbn [Nat.add] in Found.
  destruct (nth_error threads index) as [origin|] eqn:Origin; [|discriminate]; injection Found as <-.
  destruct (started _ (nth_error_In _ _ Origin)) as [Wait [Generation State]].
  exists origin; split; [reflexivity|split; [reflexivity|]]; unfold wf_thread; cbn [collective_thread thread_state thread_context collective_wait collective_generation].
  rewrite Wait, State; split; [|auto]; cbn [wf_control wf_top]; f_equal; apply wsrg_filled; [exact syntax_checked|].
  unfold wsrg_answer; rewrite Origin; reflexivity.
Qed.

Lemma wsrg_event : forall index thread event, nth_error threads index = Some thread -> In event (run_events (steps index)) ->
  event_valid Index64 cfg snapshot event /\ ((event_mode event = ReadAccess /\ event_allocation event <> forbidden) \/
    (wsrg_writer thread = true /\ wsx_write plan recipe cfg source_context root snapshot view (wsrg_output thread) event)).
Proof.
  intros index thread event Found Member; destruct (runs _ _ Found) as [final [Run [_ [reads [Reads Events]]]]].
  split; [exact (phase_run_events_valid _ _ _ _ _ _ _ _ _ Run Member)|].
  change (if wsrg_writer thread then exists written, run_events (steps index) = reads ++ [written] /\
    wsx_write plan recipe cfg source_context root snapshot view (wsrg_output thread) written else run_events (steps index) = reads) in Events.
  destruct (wsrg_writer thread); [|rewrite Events in Member; left; exact (Reads _ Member)].
  destruct Events as [written [Events Written]]; rewrite Events in Member; apply in_app_or in Member as [Member|[<-|[]]]; [left; exact (Reads _ Member)|right; auto].
Qed.

Lemma wsrg_no_conflict : forall first second left right a b, first <> second -> nth_error threads first = Some left -> nth_error threads second = Some right ->
  In a (run_events (steps first)) -> In b (run_events (steps second)) -> ~ byte_conflict a b.
Proof.
  intros first second left right a b Different Left Right A B; destruct (wsrg_event _ _ _ Left A) as [ValidA CaseA], (wsrg_event _ _ _ Right B) as [ValidB CaseB].
  destruct CaseA as [[ModeA FarA]|[WriterA [ModeA [PlaceA [OffsetA BytesA]]]]], CaseB as [[ModeB FarB]|[WriterB [ModeB [PlaceB [OffsetB BytesB]]]]].
  - intros [_ [_ [Bad|Bad]]]; congruence.
  - apply (wsp_apart _ _ _ _ _ disjoint ValidA ValidB); congruence.
  - apply (wsp_apart _ _ _ _ _ disjoint ValidA ValidB); congruence.
  - intros [_ [[One Two] _]]; apply Different; unfold event_end, event_address in One, Two.
    destruct ValidA as [x [X [_ [BaseA [_ [_ [_ [_ [LengthA _]]]]]]]]], ValidB as [y [Y [_ [BaseB [_ [_ [_ [_ [LengthB _]]]]]]]]].
    rewrite PlaceA in X; rewrite PlaceB in Y; rewrite X in Y; injection Y as <-.
    rewrite BytesA, payload_length in LengthA; rewrite BytesB, payload_length in LengthB; rewrite BaseA, BaseB, OffsetA, OffsetB, <- LengthA, <- LengthB in *.
    assert (Same : wsrg_output left = wsrg_output right) by lia.
    destruct (wsrg_position _ (nth_error_In _ _ Left)) as [PositionA WarpA], (wsrg_position _ (nth_error_In _ _ Right)) as [PositionB WarpB].
    unfold wsrg_writer in WriterA, WriterB; apply Bool.andb_true_iff in WriterA as [_ LaneA], WriterB as [_ LaneB]; apply Z.eqb_eq in LaneA, LaneB.
    pose proof (Z.div_mod (wx_thread_x left) 32 ltac:(lia)); pose proof (Z.div_mod (wx_thread_x right) 32 ltac:(lia)).
    apply (wsg_unique initial complete grid shape first second left right Left Right); lia.
Qed.

Lemma wsrg_plan_valid : phase_plan_valid (collective_settings start) (collective_threads start) (collective_memory start) wsrg_plan.
Proof.
  split.
  - intros thread Member; apply In_nth_error in Member as [index Found]; destruct (wsrg_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]].
    rewrite Context; exact (proj2 (wsrg_checked _ (nth_error_In _ _ Origin))).
  - intros index thread Found; destruct (wsrg_filled_thread _ _ Found) as [origin [Origin [_ [State [_ [Wait Generation]]]]]].
    cbn [plan_start wsrg_plan]; rewrite Origin, State; auto.
  - intros index thread phase Found Bound; cbn [plan_phases wsrg_plan] in Bound; assert (phase = 0%nat) by lia; subst phase.
    destruct (wsrg_filled_thread _ _ Found) as [origin [Origin [_ [_ [Context _]]]]]; destruct (runs _ _ Origin) as [final [Run _]].
    exists final; cbn [plan_start plan_steps plan_stop wsrg_plan frozen]; unfold plan_context; rewrite Origin, Context; cbn [wf_state with_collective collective_settings collective_memory].
    rewrite width; exact Run.
  - intros index thread phase _ Bound; cbn [plan_phases wsrg_plan] in Bound; lia.
  - reflexivity.
  - intros first second left right phase a b Different Left Right _ _ A B; cbn [plan_steps wsrg_plan] in A, B.
    destruct (wsrg_filled_thread _ _ Left) as [l [Left' _]], (wsrg_filled_thread _ _ Right) as [r [Right' _]].
    exact (wsrg_no_conflict _ _ _ _ _ _ Different Left' Right' A B).
  - intros first second left right phase other a b Left Right Blocks _ _ A B; cbn [plan_steps wsrg_plan] in A, B.
    destruct (wsrg_filled_thread _ _ Left) as [l [Left' _]], (wsrg_filled_thread _ _ Right) as [r [Right' _]].
    refine (wsrg_no_conflict _ _ _ _ _ _ _ Left' Right' A B); intros Same; subst second; rewrite Left in Right; injection Right as <-; apply Blocks; reflexivity.
  - intros index thread phase prefix rest control memory Found Bound Steps Run; cbn [plan_start wsrg_plan] in Run.
    destruct (wsrg_filled_thread _ _ Found) as [origin [Origin _]]; rewrite Origin in Run.
    pose proof (phase_run_views descriptor_injective _ _ _ _ _ _ _ _ Run) as Views.
    assert (Control : phase_control_views descriptor_injective control) by (apply Views; split; [apply wsrg_body_views; exact syntax_checked|split; [exact injective|exact I]]).
    destruct control as [expected types region env continuation|]; [|exact I]; destruct Control as [_ [Env _]]; intros id descriptor Has; exact (Env id _ Has).
Qed.

Lemma wsrg_sequence : forall event, In event (plan_sequence start wsrg_plan) <->
  exists index thread, nth_error threads index = Some thread /\ In event (run_events (steps index)).
Proof.
  intros event; unfold plan_sequence; rewrite in_flat_map; split.
  - intros [phase [_ Member]]; apply pool_events_member in Member as [index [thread [Found Member]]]; cbn [Nat.add] in Member.
    destruct (Nat.leb phase _); [|destruct Member]; destruct (wsrg_filled_thread _ _ Found) as [origin [Origin _]]; exists index, origin; auto.
  - intros [index [thread [Found Member]]]; exists 0%nat; split; [apply in_seq; unfold plan_bound; lia|].
    apply wsp_pool_member with (index := index) (thread := wf_thread exchanges (wsrg_answer index) thread); [|exact Member].
    cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Found; reflexivity.
Qed.

Definition wsrg_final := subgroup_output_memory snapshot forbidden allocation
  (subgroup_reference_cells (wso_payload plan recipe cfg source_context root snapshot) (seq 0 (Z.to_nat (groups * columns))) (allocation_cells allocation)).

Lemma wsrg_memory : byte_memory_equiv (apply_writes snapshot (plan_sequence start wsrg_plan)) wsrg_final.
Proof.
  set (events := plan_sequence start wsrg_plan).
  apply cells_byte_memory_equiv.
  - eapply memory_headers_equal_trans'; [|].
    + intros id; symmetry; exact (apply_writes_headers events snapshot id).
    + intros id; unfold wsrg_final, subgroup_output_memory, replace_allocation; destruct (Nat.eqb_spec id forbidden) as [->|_]; [rewrite present|]; reflexivity.
  - intros id offset; destruct (Nat.eq_dec id forbidden) as [->|Other].
    + set (payload := wso_payload plan recipe cfg source_context root snapshot).
      assert (Covered : forall event index thread, nth_error threads index = Some thread -> In event (run_events (steps index)) -> writes_cell event forbidden offset = true ->
        wsx_write plan recipe cfg source_context root snapshot view (wsrg_output thread) event /\ wsrg_writer thread = true /\ 4 * Z.of_nat (wsrg_output thread) <= offset < 4 * Z.of_nat (wsrg_output thread) + 4).
      { intros event index thread Found Member Writes; unfold writes_cell, covers_cell in Writes; repeat rewrite Bool.andb_true_iff in Writes.
        destruct Writes as [Mode [[_ Low] High]]; apply Z.leb_le in Low; apply Z.ltb_lt in High.
        destruct (wsrg_event _ _ _ Found Member) as [_ [[Read _]|[Writer Written]]]; [unfold access_writes in Mode; rewrite Read in Mode; discriminate|].
        pose proof Written as [_ [_ [Offset Bytes]]]; rewrite Offset in Low, High; rewrite Bytes, payload_length in High; split; [exact Written|split; [exact Writer|lia]]. }
      rewrite (wsp_written_cell _ _ (nth_error (payload (Z.to_nat (offset / 4))) (Z.to_nat (offset mod 4)))).
      * unfold wsrg_final, subgroup_output_memory, phase_cell at 2, replace_allocation; rewrite Nat.eqb_refl; cbn [allocation_cells with_cells].
        rewrite wsp_reference_cell by exact payload_length; unfold phase_cell; rewrite present.
        match goal with |- (if ?p then _ else _) = (if ?q then _ else _) => assert (Same : p = q); [|rewrite Same; reflexivity] end.
        apply Bool.eq_iff_eq_true; rewrite Bool.andb_true_iff, Z.leb_le, !existsb_exists; split.
        -- intros [event [Member Writes]]; apply wsrg_sequence in Member as [index [thread [Found Member]]].
           destruct (Covered _ _ _ Found Member Writes) as [_ [Writer Range]]; unfold wsrg_writer in Writer; apply Bool.andb_true_iff in Writer as [Active _]; apply Z.ltb_lt in Active.
           split; [lia|exists (wsrg_output thread); split; [apply in_seq; lia|apply Nat.eqb_eq]].
           assert (offset / 4 = Z.of_nat (wsrg_output thread)) by (symmetry; apply Z.div_unique with (offset - 4 * Z.of_nat (wsrg_output thread)); lia); lia.
        -- intros [Low [output [Member Same]]]; apply Nat.eqb_eq in Same; apply in_seq in Member.
           pose proof (Z.div_mod offset 4 ltac:(lia)) as Split; pose proof (Z.mod_pos_bound offset 4 ltac:(lia)) as Byte; pose proof (Z.div_pos offset 4 Low ltac:(lia)) as Nonnegative.
           pose proof (Z.div_mod (offset / 4) 4 ltac:(lia)) as BlockSplit; pose proof (Z.mod_pos_bound (offset / 4) 4 ltac:(lia)) as WarpByte.
           pose proof (Z.div_pos (offset / 4) 4 Nonnegative ltac:(lia)) as BlockLow.
           destruct (wsg_cover initial complete grid shape (offset / 4 / 4) (32 * ((offset / 4) mod 4)) ltac:(lia) ltac:(lia)) as [thread [InPool [Block Place]]].
           assert (Output : wsrg_output thread = output).
           { unfold wsrg_output; rewrite Block, Place, (Z.mul_comm 32), Z.div_mul by lia; lia. }
           apply In_nth_error in InPool as [index Found]; destruct (runs _ _ Found) as [final [_ [_ [reads [_ Events]]]]].
           change (if wsrg_writer thread then exists written, run_events (steps index) = reads ++ [written] /\
             wsx_write plan recipe cfg source_context root snapshot view (wsrg_output thread) written else run_events (steps index) = reads) in Events.
           replace (wsrg_writer thread) with true in Events.
           2:{ symmetry; unfold wsrg_writer; apply Bool.andb_true_iff; split; [apply Z.ltb_lt; rewrite Output; lia|apply Z.eqb_eq; rewrite Place, Z.mul_comm, Z.mod_mul by lia; reflexivity]. }
           destruct Events as [event [Events [Mode [Where [Offset Bytes]]]]]; exists event; split.
           ++ apply wsrg_sequence; exists index, thread; split; [exact Found|rewrite Events; apply in_or_app; right; left; reflexivity].
           ++ unfold writes_cell, covers_cell, access_writes; rewrite Mode, Where, Nat.eqb_refl, Offset, Bytes, payload_length, Output; cbn [andb].
              apply Bool.andb_true_iff; split; [apply Z.leb_le; lia|apply Z.ltb_lt; lia].
      * rewrite present; discriminate.
      * intros event Member Writes; apply wsrg_sequence in Member as [index [thread [Found Member]]]; destruct (Covered _ _ _ Found Member Writes) as [[_ [_ [Offset Bytes]]] [_ Range]].
        rewrite Offset, Bytes; assert (Place : offset / 4 = Z.of_nat (wsrg_output thread)) by (symmetry; apply Z.div_unique with (offset - 4 * Z.of_nat (wsrg_output thread)); lia).
        pose proof (Z.div_mod offset 4 ltac:(lia)) as Split; unfold payload; rewrite Place, Nat2Z.id; f_equal; lia.
    + rewrite (wsp_written_cell_other id offset).
      * unfold wsrg_final, subgroup_output_memory, phase_cell, replace_allocation; destruct (Nat.eqb_spec id forbidden); [contradiction|reflexivity].
      * intros event Member; apply wsrg_sequence in Member as [index [thread [Found Member]]].
        destruct (wsrg_event _ _ _ Found Member) as [_ [[Read _]|[_ [_ [Where _]]]]]; unfold writes_cell, covers_cell, access_writes; [rewrite Read; reflexivity|].
        rewrite Where; destruct (Nat.eqb_spec forbidden id); [congruence|apply Bool.andb_false_r].
Qed.
End ReduxPlan.

Theorem wsrg_runs : forall device, redux_sync_conformance device ->
  (exists schedule state events, wxr_run device reduxes schedule initial = Returned (state, events) /\ collective_finished state) /\
  forall schedule state events, wxr_run device reduxes schedule initial = Returned (state, events) ->
    phase_ordered_trace events /\ (forall step reason, wxr_action device reduxes step state <> Undefined reason) /\
    ((forall step next, wxr_action device reduxes step state <> Returned next) -> collective_finished state /\ byte_memory_equiv (collective_memory state) wsrg_final).
Proof.
  intros device Premise; destruct (wsp_choice _ _ (fun _ thread steps => wsrg_thread_run thread steps) [] threads
    (fun index thread Found => wsrg_thread_exists thread (nth_error_In _ _ Found))) as [steps Runs].
  destruct (warp_redux_runs device Premise reduxes) with (answer := wsrg_answer) (word := wsrg_word) (initial := initial) (plan := wsrg_plan steps) as [Finish All].
  - cbn; repeat constructor; intros [].
  - intros index exchange; unfold wsrg_answer; destruct (nth_error threads index); [apply redux_warp_add_range|lia].
  - exact (wsrg_plan_valid steps Runs).
  - destruct complete as [[_ [_ Capable]] _]; exact Capable.
  - reflexivity.
  - apply Forall_forall; intros thread Member; apply In_nth_error in Member as [index Found]; destruct (wsrg_filled_thread _ _ Found) as [origin [_ [_ [State [_ [Wait _]]]]]].
    unfold barrier_thread_positive; rewrite Wait, State; exact I.
  - intros thread Member; destruct (started _ Member) as [_ [_ State]]; rewrite State; cbn [wf_pending wf_top_pending]; apply wsrg_body_pending; exact syntax_checked.
  - intros leader Member; exact (wsg_warps initial complete grid shape leader Member).
  - intros index thread r Found Member; destruct Member as [<-|[]]; destruct (Runs _ _ Found) as [final [_ [Arrivals _]]].
    destruct Arrivals as [first [rest [env [next [Split [Run Word]]]]]].
    exists first, rest, (ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wsb_sum base 5) (wf_constant (wsrg_total (wsrg_output thread))) []) next) env FinishThread), snapshot, env, next.
    split; [exact Split|split; [cbn [plan_start wsrg_plan]; rewrite Found, width; exact Run|split]].
    + cbn [wf_at]; change (map wx_of_redux (wsrg_reduxes base)) with (wsrg_exchanges base); rewrite wsrg_find_total; reflexivity.
    + cbn [wpr_word wsrg_redux]; rewrite Word; unfold wsrg_word; rewrite Found; reflexivity.
  - intros index thread r Member Found; destruct Member as [<-|[]].
    exists (wsrg_partials (wsrg_output thread)); split.
    + intros peer partner Peer Same. unfold wsrg_word; rewrite Peer.
      apply (wsg_same_warp initial complete grid shape) in Same as [Block Warp];
        [|exact (nth_error_In _ _ Found)|exact (nth_error_In _ _ Peer)].
      unfold wsrg_output; rewrite Block, Warp; reflexivity.
    + unfold wsrg_answer; rewrite Found; reflexivity.
  - split; [exact Finish|intros schedule state events Run; destruct (All _ _ _ Run) as [Order [Defined Stuck]]; split; [exact Order|split; [exact Defined|]]].
    intros Maximal; destruct (Stuck Maximal) as [Finished Memory]; split; [exact Finished|eapply byte_memory_equiv_trans; [exact Memory|exact (wsrg_memory steps Runs)]].
Qed.
End ReduxPool.

(** ** Top-level refinement theorem for [wsg_redux_program] *)

Theorem wsg_redux_refines : forall target (session : source_session target) bits capabilities enabled sites source function plan values entries typed,
  let original := source_api_native_origin target session in
  let flags := native_noalias_mask (map snd (subgroup_origin_parameters original)) (session_schema _ session) in
  let initial := initial_source_stage _ _ _ _ (session_admission _ session) in
  let program := wsg_redux_program source function plan in
  subgroup_selected_native_plan (Some original) bits capabilities enabled flags sites function = Some plan ->
  contract_native_bound_plan Index64 (subgroup_origin_parameters original) (session_schema _ session) source = Some sites ->
  wrp_typing_module program = Some typed -> wsb_redux_checkb function plan typed = true ->
  source_api_input_check target session initial values entries = true ->
  exists final, source_api_execute target session initial values entries = Returned ([], final) /\
  forall device input dynamic digest receipt invocation, redux_sync_conformance device ->
  input_values input = values -> input_caller input = entries ->
  prepare_normalized_invocation target typed (session_selector _ session) input dynamic digest receipt = Returned invocation ->
  let action := wxr_action device (wrp_reduxes program) in
  let run schedule := wxr_run device (wrp_reduxes program) schedule (prepared_initial invocation) in
  (exists schedule state events, run schedule = Returned (state, events) /\ collective_finished state) /\
  (forall schedule state events, run schedule = Returned (state, events) ->
    phase_ordered_trace events /\ (forall step reason, action step state <> Undefined reason) /\
    ((forall step next, action step state <> Returned next) -> collective_finished state /\ byte_memory_equiv final (collective_memory state))).
Proof.
  intros target session bits capabilities enabled sites source function plan values entries typed original flags initial program Selected BoundPlan Typed Checked Input.
  subst original flags initial; destruct (wsr_source _ _ _ _ _ _ _ _ _ _ Selected Input)
    as [recipe [fuel [arguments [final [Recipe [Matched [Attached [Unique [Identity [Contract [Context [Execute Run]]]]]]]]]]]].
  exists final; split; [exact Execute|].
  intros device input dynamic digest receipt invocation Premise Values Caller Prepare action run; subst values entries.
  set (entries := input_caller input) in *; set (values := input_values input) in *; set (cfg := source_contract_memory target) in *; set (context := source_subgroup_context target) in *.
  set (entry := argument_environment arguments) in *; set (syntax := subgroup_recipe_source recipe).
  pose proof (attached_parameter_environment _ _ _ Unique Attached) as Parameters; fold entry in Parameters.
  destruct (subgroup_native_origin_checked _ _ Matched) as [Index [Signature _]].
  destruct (subgroup_selected_caller_facts _ _ _ _ _ _ _ _ _ _ _ _ _ _ Selected BoundPlan Contract Parameters)
    as [actual [groups [Actual [_ [Noalias [GroupValue [GroupRange GroupLimit]]]]]]].
  rewrite Recipe in Actual; injection Actual as <-.
  destruct (native_argument_noalias_sound _ _ _ _ _ _ _ Contract Noalias) as [[view Output] Separated].
  rewrite Signature in Contract, Noalias, Parameters, Unique, Identity, Attached.
  destruct (subgroup_recipe_source_read_facts _ _ _ Recipe) as [Dimensions [_ [_ [_ [_ [_ [_ [_ [_ OutputPosition]]]]]]]]].
  assert (Sizes : 0 < subgroup_column_count plan <= subgroup_output_count plan /\ subgroup_output_count plan < 2147483648 /\
    subgroup_output_count plan = 4 * (subgroup_output_count plan / 4) /\ 0 <= subgroup_word_count plan /\ 16 * subgroup_word_count plan < 9223372036854775808).
  { pose proof Dimensions as D; unfold subgroup_native_dimensions_checkb in D; repeat rewrite Bool.andb_true_iff in D.
    destruct D as [[[[[[C O] N] _] Four] Low] High]; apply Z.eqb_eq in Four; apply Z.ltb_lt in C, N, High; apply Z.leb_le in O, Low.
    pose proof (Z.div_mod (subgroup_output_count plan) 4 ltac:(lia)); lia. }
  destruct Sizes as [Columns [Outputs [Four [Words WordLimit]]]].
  destruct (subgroup_recipe_source_events function plan recipe fuel cfg context entry (listed_memory entries) [] final groups Recipe Context GroupValue GroupRange Run)
    as [_ [root [events [RootRun [Chain [Captures [Bounds Coverage]]]]]]].
  assert (Safe : Forall (fun event => 0 <= source_event_group event /\ 0 <= source_event_column event < subgroup_column_count plan /\
    0 <= source_event_group event * subgroup_column_count plan + source_event_column event < scalar_modulus Index64 Scalar.Index) events).
  { eapply Forall_impl; [|exact Bounds]; intros event [[GroupLower GroupUpper] [ColLower ColUpper]].
    change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616; repeat split; nia. }
  destruct (subgroup_recipe_chain_writes function plan recipe cfg context entry root (listed_memory entries) _ _ values entries view
    (listed_memory entries) events final Recipe eq_refl Contract Noalias Parameters Output Context RootRun Chain Captures Safe ltac:(intros id Different; reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admit [allocation [Present Live]]]].
  assert (Length : forall output, List.length (wso_payload plan recipe cfg context root (listed_memory entries) output) = 4%nat)
    by (intros output; apply subgroup_output_epilogue_length).
  assert (Active : Z.to_nat (groups * subgroup_column_count plan) = (Z.to_nat groups * Z.to_nat (subgroup_column_count plan))%nat) by (apply Z2Nat.inj_mul; lia).
  assert (Bytes : byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation view) allocation
    (I32SubgroupLaunch.subgroup_reference_cells (wso_payload plan recipe cfg context root (listed_memory entries)) (seq 0 (Z.to_nat (groups * subgroup_column_count plan))) (allocation_cells allocation)))).
  { eapply subgroup_source_complete_bytes; [exact Chain|exact Writes|exact Present|rewrite Coverage, Active; apply Permutation_refl|exact Length]. }
  pose proof (wso_chain plan recipe cfg context root (listed_memory entries) view function Recipe entry _ values entries Contract Noalias Parameters Output Context RootRun
    _ _ _ Chain Captures Safe) as Sources.
  destruct (wso_root_view plan recipe cfg context root view function Recipe entry _ values entries Contract Parameters Output RootRun) as [RootOutput Flat].
  destruct (subgroup_recipe_root_loop_values function plan recipe cfg context entry root (listed_memory entries) Recipe Context RootRun)
    as [Zero [_ [Count [Initial [InitialRange _]]]]].
  destruct (subgroup_native_recipe_source_execution _ _ _ Recipe) as [Decode Controls].
  destruct (subgroup_source_function_checked _ _ _ Decode) as [_ [_ [Constants [RowPure ColumnPure]]]].
  unfold subgroup_source_controls_checkb in Controls; repeat rewrite Bool.andb_true_iff in Controls; destruct Controls as [_ ColumnControl].
  pose proof (subgroup_recipe_root_literal function plan recipe cfg context entry root (listed_memory entries) (source_columns syntax) Scalar.Index (subgroup_column_count plan)
    Recipe Context RootRun ColumnControl) as RootColumns.
  unfold make_bits in RootColumns; rewrite normalize_bits_small in RootColumns by (change (0 <= subgroup_column_count plan < 18446744073709551616); lia).
  pose proof (prepare_normalized_invocation_sound _ _ _ _ _ _ _ _ Prepare) as Origin.
  destruct (prepared_invocation_initial_valid _ _ _ _ _ _ _ _ Origin) as [Complete [_ [Settings Memory]]].
  destruct (wsr_selected _ _ _ _ _ _ _ _ Prepare) as [gpu [GpuMember KernelMember]].
  destruct Origin as [Module [_ [_ [Shape [_ [Start _]]]]]].
  change (source_contract_index target = Index64) in Index; change (decode_normalized_module (source_contract_index target) typed = Some (prepared_module invocation)) in Module.
  rewrite Index in Module; unfold wsb_redux_checkb in Checked; rewrite Recipe, Module in Checked; apply Bool.andb_true_iff in Checked as [Syntax Kernels].
  rewrite forallb_forall in Kernels; specialize (Kernels _ GpuMember); cbn beta iota in Kernels; rewrite forallb_forall in Kernels; specialize (Kernels _ KernelMember).
  set (base := normalized_rewrite_fresh_base function) in *; set (kernel := prepared_kernel invocation) in *.
  unfold wsb_redux_kernelb in Kernels; repeat rewrite Bool.andb_true_iff in Kernels; destruct Kernels as [[[Body Kernel_parameters] Attributions] Launch].
  apply structured_region_equalb_spec in Body; apply (list_equalb_spec _ _ subgroup_origin_parameter_eqb_spec) in Kernel_parameters.
  destruct (decoded_function_attributions kernel) eqn:NoAttributions; [|discriminate]; destruct Shape as [Block Grid]; fold kernel in Block, Grid.
  destruct (property_known_block (decoded_function_properties kernel)) as [block|]; [|discriminate]; destruct (property_known_grid (decoded_function_properties kernel)) as [grid|]; [|discriminate].
  cbn [optional_launch_size] in Block, Grid; repeat rewrite Bool.andb_true_iff in Launch; destruct Launch as [[[[[BX BY] BZ] GX] GY] GZ]; apply Z.eqb_eq in BX, BY, BZ, GX, GY, GZ.
  fold kernel in Start; rewrite Body, Kernel_parameters in Start; unfold wsb_parameters in Start; fold values entries in Start.
  destruct (attributed_invocation_origin _ _ _ _ _ _ _ _ _ _ Start) as [Globals [_ [_ [Instances _]]]].
  pose proof (wsr_no_instances _ _ _ _ Instances) as NoInstances.
  destruct (attributed_invocation_sound _ _ _ _ _ _ _ _ _ _ Start) as [_ [_ [_ [_ Disjoint]]]].
  fold entries in Memory; rewrite NoInstances in Memory; unfold invocation_entries, extended_entries in Memory; cbn [invocation_reservations map] in Memory; rewrite app_nil_r in Memory.
  destruct (attributed_invocation_threads _ _ _ _ _ _ _ _ _ _ Start) as [launched [participants [_ [LaunchedSignature [LaunchedValues [_ [Participants Threads]]]]]]].
  assert (Launched : launched = arguments).
  { destruct (attach_arguments_exact _ _ _ Attached) as [A B]; clear -A B LaunchedSignature LaunchedValues.
    revert arguments A B; generalize (decoded_function_parameters (subgroup_recipe_decoded recipe)) values LaunchedSignature LaunchedValues; clear.
    induction launched as [|[id ty binding] launched IH]; intros parameters values Signature Values [|[id' ty' binding'] arguments] A B; subst; cbn in *; try discriminate; [reflexivity|].
    injection A as -> -> A; injection B as -> B; f_equal; eapply IH; [reflexivity|reflexivity|exact A|exact B]. }
  subst launched.
  assert (Started : forall thread, In thread (collective_threads (prepared_initial invocation)) -> collective_wait thread = None /\ collective_generation thread = 0%N /\
    thread_state (collective_thread thread) = ThreadRunning ReturnExit [] (wsb_redux_body base syntax) entry FinishThread).
  { intros thread Member; rewrite Threads in Member; apply in_map_iff in Member as [participant [<- Member]]; rewrite Forall_forall in Participants.
    specialize (Participants _ Member); cbn [bind_attributions] in Participants; injection Participants as Environment.
    split; [reflexivity|split; [reflexivity|cbn; rewrite <- Environment; reflexivity]]. }
  assert (GridValue : settings_shape (collective_settings (prepared_initial invocation)) =
    {| launch_grid := {| dim_x := subgroup_output_count plan / 4; dim_y := 1; dim_z := 1 |}; launch_block := {| dim_x := 128; dim_y := 1; dim_z := 1 |} |}).
  { rewrite Settings; cbn [baseline_settings settings_shape]; destruct (input_shape input) as [actual_grid actual_block]; cbn [launch_grid launch_block] in Block, Grid; subst actual_grid actual_block.
    destruct grid, block; cbn in *; subst; reflexivity. }
  assert (Config : settings_memory (collective_settings (prepared_initial invocation)) = cfg) by (rewrite Settings; reflexivity).
  assert (Width : launch_index_width (settings_limits (collective_settings (prepared_initial invocation))) = Index64) by (rewrite Settings; exact Index).
  assert (Closed : forall id, ~ In id (map fst (wsb_parameters recipe)) -> entry id = None).
  { intros id Out; destruct (entry id) as [binding|] eqn:Found; [|reflexivity]; exfalso; apply Out.
    destruct (lookup_argument_entry _ _ _ Found) as [argument [Member [Id _]]]; destruct (attach_arguments_exact _ _ _ Attached) as [Same _].
    unfold wsb_parameters; rewrite <- Same; unfold argument_signature; rewrite map_map; apply in_map_iff; exists argument; split; [exact Id|exact Member]. }
  assert (Readable : ct_views (view_allocation view) (wsb_views recipe) entry).
  { intros id Member; unfold wsb_views in Member; apply filter_In in Member as [Member Different]; apply Bool.negb_true_iff, Nat.eqb_neq in Different.
    apply in_map_iff in Member as [[other ty] [Same Member]]; cbn in Same; subst other; apply In_nth_error in Member as [position Position].
    destruct (Parameters _ _ _ Position) as [binding [Value Found]]; exists binding; split; [exact Found|intros layout Layout].
    intros Bad; refine (Separated position view layout _ Output _ (eq_sym Bad)).
    - intros <-; unfold wsb_parameters in Position; rewrite Position in OutputPosition; apply Nat.eqb_eq in OutputPosition; contradiction.
    - unfold argument_view; rewrite Value; destruct binding; exact Layout. }
  assert (RootPure : forallb pure_prefix_instruction (source_root_prefix syntax) = true).
  { apply forallb_forall; intros instruction Member; apply (proj1 (forallb_forall _ _) Constants) in Member; destruct instruction; try discriminate; reflexivity. }
  assert (Frame : wso_frame (listed_memory entries) view (listed_memory entries)) by (split; [reflexivity|exists allocation, allocation; auto]).
  specialize (Sources Frame); rewrite Coverage, Forall_forall in Sources.
  rewrite <- Memory in Present, Length, Bytes, Sources; rewrite <- Config in Length, Bytes, Sources.
  assert (Hreduxes : wrp_reduxes program = wsrg_reduxes base) by reflexivity.
  destruct (wsrg_runs (prepared_initial invocation) plan recipe context Context entry root view base Syntax) with (groups := groups) (grid := subgroup_output_count plan / 4)
    (allocation := allocation) (device := device) as [Finish All].
  { rewrite Memory; intros id found Found; exact (checked_caller_global _ _ _ Globals Found). }
  { exact Flat. }
  { exact Closed. }
  { exact Readable. }
  { exact RootRun. }
  { exact RootPure. }
  { exact RowPure. }
  { exact ColumnPure. }
  { change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616; change (scalar_half Index64 Scalar.Index) with 9223372036854775808 in GroupRange; lia. }
  { change (scalar_modulus Index64 Scalar.Index) with 18446744073709551616; lia. }
  { unfold wso_count; rewrite Z2Nat.id by lia; change (scalar_half Index64 Scalar.Index) with 9223372036854775808; lia. }
  { exact InitialRange. }
  { exact Zero. }
  { eapply pure_prefix_preserves_existing; [exact RootRun|exact GroupValue]. }
  { exact RootColumns. }
  { exact Count. }
  { exact Initial. }
  { exact RootOutput. }
  { intros output Below; apply Sources, in_seq; lia. }
  { exact Width. }
  { exact Complete. }
  { exact GridValue. }
  { lia. }
  { lia. }
  { exact Started. }
  { exact (contract_argument_environment_injective _ _ _ _ _ _ _ Contract Identity Attached). }
  { rewrite Memory; rewrite Memory in Disjoint; exact Disjoint. }
  { exact Present. }
  { exact Length. }
  { exact Premise. }
  unfold action, run; rewrite Hreduxes.
  split; [exact Finish|intros schedule state trace Reached; destruct (All _ _ _ Reached) as [Order [Defined Stuck]]; split; [exact Order|split; [exact Defined|]]].
  intros Maximal; destruct (Stuck Maximal) as [Finished Same]; split; [exact Finished|].
  eapply byte_memory_equiv_trans; [exact Bytes|apply byte_memory_equiv_sym; exact Same].
Qed.
