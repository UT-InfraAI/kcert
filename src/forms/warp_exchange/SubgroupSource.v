(** * What the serial run of the subgroup source shows about each output
    The serial loop computes the outputs one after another. For every output,
    [wso_output] gives the runs that a thread of the warp program repeats: one
    run of the word code per word, from some accumulator, and the epilogue. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR Structured RuntimeTypes NormalizedDeclarations ExecutionOutcome
  FloatingBits FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext I32Subgroup.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl
  execution.StructuredBindingFrame base.NativeArgumentSeparation integer.NormalizedI32Subgroup integer.SubgroupNativeRecipe
  integer.SubgroupRecipeFacts integer.SubgroupSourceRecipe integer.SubgroupSourceExecution integer.SubgroupSourceWrites
  integer.SubgroupSourceOutput integer.SubgroupCapturedAddress integer.SubgroupCallerViews integer.SubgroupRootCaptures
  integer.SubgroupObservedTerm integer.SubgroupObservedOutput integer.SubgroupContractInputs integer.SubgroupOutputObservation
  integer.SubgroupObserverFuel integer.SourceI32Fold integer.I32SubgroupArithmetic integer.I32SubgroupMemory integer.I32SubgroupEpilogue
  integer.SubgroupEventWrites integer.SubgroupKernelWrites integer.I32SubgroupLaunch readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Open Scope Z_scope.

(** Every iteration of a returned unit-step loop returned. *)
Lemma wso_iterations : forall fuel body term memory start count initial values final,
  0<=initial<subgroup_i32_modulus -> source_i32_iteration_summary count body term memory ->
  run_runtime_for fuel Index64 [ScalarType (Integer W32)] body (Z.of_nat start) (Z.of_nat count) 1 [source_i32_binding initial] memory=Returned (values,final) ->
  forall index,(start<=index<count)%nat -> exists carry,0<=carry<subgroup_i32_modulus /\
    body (Z.of_nat index) [source_i32_binding carry] memory=Returned ([source_i32_binding (subgroup_i32_add carry (term index))],memory).
Proof.
  induction fuel as [|fuel IH];intros body term memory start count initial values final Initial Summary Run index Range;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run;rewrite source_i32_nat_ltb in Run;
    destruct (Nat.ltb start count) eqn:Active;try discriminate;try (apply Nat.ltb_ge in Active;lia).
  destruct (signed_index_rangeb Index64 (Z.of_nat start+1));[|discriminate].
  destruct (check_typed_region_result (runtime_arguments_check Index64 [ScalarType (Integer W32)])
    (body (Z.of_nat start) [source_i32_binding initial] memory)) as [[carried state]| | | |] eqn:Body;cbn [bind_execution] in Run;try discriminate.
  pose proof (source_i32_checked_result _ _ _ _ _ Body) as Returned.
  destruct (Summary _ _ _ _ (proj1 (Nat.ltb_lt _ _) Active) Initial Returned) as [-> ->].
  destruct (Nat.eq_dec index start) as [->|Other];[exists initial;auto|].
  replace (Z.of_nat start+1) with (Z.of_nat (S start)) in Run by lia.
  eapply IH;[|exact Summary|exact Run|lia];unfold subgroup_i32_add;apply Z.mod_pos_bound;reflexivity.
Qed.

Section Output.
Variable plan:i32_subgroup_plan.
Variable recipe:subgroup_native_recipe.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable root:runtime_environment.
Variable snapshot:byte_memory.
Variable view:memref_descriptor.
Local Notation syntax:=(subgroup_recipe_source recipe).
Local Notation cols:=(subgroup_column_count plan).
Local Notation ids:=(source_epilogue syntax).
Definition wso_count := Z.to_nat (subgroup_word_count plan).
Definition wso_term output := subgroup_output_term syntax (subgroup_recipe_word recipe) cfg context root snapshot cols output.
Definition wso_total output := subgroup_i32_fold (map (wso_term output) (seq 0 wso_count)) (subgroup_native_initial_bits plan).
Definition wso_payload := subgroup_kernel_payload plan recipe cfg context root snapshot.

Definition wso_epilogue output parent before := exists after fuel remaining local raw allocation final,
  bind_runtime_values parent [source_sum syntax] [source_i32_binding (wso_total output)]=Returned after /\
  eval_instruction_prefix fuel Index64 cfg context (subgroup_epilogue_prefix ids) after before=Returned (remaining,(local,before)) /\
  local (epi_product1 ids)=Some (FloatingBinding (FloatBits Binary32 raw)) /\ 0<=raw<4294967296 /\
  local (epi_output_index ids)=Some (ScalarBinding (Bits Index (Z.of_nat output))) /\
  wso_payload output=encode_integer (config_byte_order cfg) Store32 raw /\
  before (view_allocation view)=Some allocation /\
  eval_runtime_memref_store Index64 cfg (execution_access_context context) before (FloatingMemrefBinding Binary32 view)
    [Bits Index (Z.of_nat output)] (FloatingBinding (FloatBits Binary32 raw))=Returned final.
Definition wso_frame (before:byte_memory) := (forall id,id<>view_allocation view -> before id=snapshot id) /\
  exists a b,before (view_allocation view)=Some a /\ snapshot (view_allocation view)=Some b /\ allocation_header a=allocation_header b.
Definition wso_output output := exists before parent,wso_frame before /\
  subgroup_output_parent syntax context root cols output=Returned parent /\
  (forall index,(index<wso_count)%nat -> exists fuel carry,0<=carry<subgroup_i32_modulus /\
    subgroup_source_fold_body syntax fuel cfg context parent (Z.of_nat index) [source_i32_binding carry] before=
      Returned ([source_i32_binding (subgroup_i32_add carry (wso_term output index))],before)) /\
  wso_epilogue output parent before.

Variable function:normalized_function.
Hypothesis checked:subgroup_check_native_recipe function plan=Some recipe.
Variable entry:runtime_environment.
Variable schema:input_contract_schema.
Variable values:list runtime_binding.
Variable entries:list FiniteMemory.allocation_entry.
Local Notation parameters:=(decoded_function_parameters (subgroup_recipe_decoded recipe)).
Hypothesis contract:input_contract_valid Index64 cfg (map snd parameters) schema values entries.
Hypothesis noalias:native_argument_noaliasb (map snd parameters) schema 3=true.
Hypothesis bound:parameter_environment parameters values entry.
Hypothesis output_view:argument_view values 3=Some view.
Hypothesis context_checked:check_execution_context Index64 context=Returned tt.
Hypothesis root_run:eval_pure_prefix Index64 context (source_root_prefix syntax) entry=Returned root.

Theorem wso_root_view : root (epi_output ids)=Some (FloatingMemrefBinding Binary32 view) /\
  view_element view=Store32 /\ view_offset view=0 /\ view_strides view=[1].
Proof.
  destruct (subgroup_recipe_source_read_facts _ _ _ checked) as [_ [_ [_ [_ [_ [_ [_ [_ [Output Position]]]]]]]]].
  assert (Root:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact root_run|exact bound]).
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ contract Root Output) as [actual [Found Shape]].
  replace view with actual;[split;[exact Found|exact Shape]|].
  destruct (nth_error parameters 3) as [[id ty]|] eqn:At;[|discriminate];apply Nat.eqb_eq in Position;subst id.
  destruct (Root _ _ _ At) as [binding [Value Known]];rewrite Found in Known;injection Known as <-.
  pose proof output_view as Same;unfold argument_view in Same;rewrite Value in Same;injection Same as Same;exact Same.
Qed.

Theorem wso_event : forall event,subgroup_source_event_capture syntax context root event -> subgroup_source_event_exec syntax cfg context event ->
  0<=source_event_group event -> 0<=source_event_column event<cols ->
  0<=source_event_group event*cols+source_event_column event<scalar_modulus Index64 Index ->
  wso_frame (source_event_before event) -> wso_output (subgroup_source_output cols event).
Proof.
  intros event Capture Execute Group Column AddressRange [Frame Header].
  destruct (subgroup_recipe_source_read_facts _ _ _ checked)
    as [Dimensions [AddressCheck [RowReadonly [EpiChecked [WordChecked [WordInputs [EpiInputs [ActivationInputs _]]]]]]]].
  destruct (subgroup_dimensions_source_bounds _ Dimensions) as [Cols [ColsOutputs [Outputs [Words [WordBound CountRange]]]]].
  destruct (subgroup_native_recipe_source_execution _ _ _ checked) as [Decode Controls].
  destruct (subgroup_source_function_checked _ _ _ Decode) as [Decoded [Canonical [Constants [RowPure ColumnPure]]]].
  destruct wso_root_view as [RootOutput [Width [Offset Strides]]].
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact root_run|exact bound]).
  destruct (subgroup_recipe_root_loop_values function plan recipe cfg context entry root snapshot checked context_checked root_run)
    as [Zero [One [Count [Initial [InitialRange CountBounds]]]]].
  pose proof (subgroup_recipe_root_word_captures function plan recipe cfg context entry root snapshot parameters schema values entries
    checked eq_refl contract bound context_checked root_run) as RootWord.
  unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls;destruct Controls as [_ Columns].
  pose proof (subgroup_recipe_root_literal function plan recipe cfg context entry root snapshot (source_columns syntax) Index cols
    checked context_checked root_run Columns) as RootColumns.
  unfold make_bits in RootColumns;rewrite normalize_bits_small in RootColumns by (change (0<=cols<18446744073709551616);lia).
  pose proof Execute as Run;unfold subgroup_source_event_exec,subgroup_source_column in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ context_checked ColumnPure Run) as [remaining [parent [Parent Tail]]].
  assert (ParentCapture:subgroup_parent_capture syntax context root (source_event_group event) (source_event_column event)=Returned parent).
  { unfold subgroup_parent_capture;unfold subgroup_source_event_capture in Capture;rewrite Capture;exact Parent. }
  destruct (subgroup_parent_capture_address syntax cfg context root (source_event_group event) (source_event_column event) parent snapshot
    cols context_checked RowPure RowReadonly AddressCheck RootColumns
    ltac:(change (0<=source_event_group event<18446744073709551616);change (scalar_modulus Index64 Index) with 18446744073709551616 in AddressRange;nia)
    ltac:(change (0<=source_event_column event<18446744073709551616);lia) ltac:(nia) ParentCapture) as [Base [ParentColumn Kept]].
  assert (ParentParameters:parameter_environment parameters values parent)
    by (eapply parameter_environment_preserved;[exact Kept|exact RootParameters]).
  assert (ParentWord:subgroup_word_captures (subgroup_recipe_word recipe) parent (Z.to_nat (subgroup_word_count plan)))
    by (eapply subgroup_word_captures_preserved;[exact Kept|exact RootWord]).
  assert (WordValid:subgroup_native_word_valid syntax (subgroup_recipe_word recipe)).
  { destruct (subgroup_native_recipe_checked _ _ _ checked) as [_ Word];eapply subgroup_native_word_checked;exact Word. }
  assert (WordFrame:subgroup_observer_input_frame syntax (subgroup_recipe_word recipe) parent (source_event_before event) snapshot).
  { eapply subgroup_caller_observer_snapshot_frame;[exact contract|exact noalias|exact ParentParameters|exact output_view|exact WordInputs|exact Frame]. }
  assert (ActivationFrame:subgroup_activation_input_frame (subgroup_recipe_word recipe) parent (source_event_before event) snapshot).
  { eapply subgroup_caller_activation_snapshot_frame;[exact contract|exact noalias|exact ParentParameters|exact output_view|exact ActivationInputs|exact Frame]. }
  pose proof (subgroup_event_parent_observation _ _ _ _ _ _ _ Group Column ParentCapture) as OutputParent.
  fold (subgroup_source_output cols event) in OutputParent.
  assert (Position:Z.of_nat (subgroup_source_output cols event)=source_event_group event*cols+source_event_column event)
    by (unfold subgroup_source_output;rewrite Z2Nat.id by lia;reflexivity).
  assert (Term:wso_term (subgroup_source_output cols event)=subgroup_observed_term syntax (subgroup_recipe_word recipe) cfg context parent snapshot).
  { unfold wso_term,subgroup_output_term;rewrite OutputParent;reflexivity. }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail) as [budget [after [state [Fuel [Loop End]]]]].
  pose proof (subgroup_observed_snapshot_summary syntax (subgroup_recipe_word recipe) budget cfg context parent wso_count (source_event_before event) snapshot
    WordValid ParentWord WordChecked WordFrame ActivationFrame) as Summary.
  assert (Bounds:subgroup_source_bounds Index64 parent (source_zero syntax) (source_count syntax) (source_one syntax)=Returned (0,Z.of_nat wso_count))
    by (eapply subgroup_source_bounds_known;[exact (Kept _ _ Zero)|exact (Kept _ _ Count)|exact (Kept _ _ One)|exact CountBounds]).
  assert (Start:lookup_bindings parent [source_initial syntax]=Returned [source_i32_binding (subgroup_native_initial_bits plan)]).
  { cbn [lookup_bindings];rewrite (Kept _ _ Initial);reflexivity. }
  destruct (subgroup_source_unit_for_run Index64 cfg context budget parent (source_event_before event) (source_zero syntax) (source_count syntax)
    (source_one syntax) (source_induction syntax) [source_carry syntax] [source_initial syntax] [source_sum syntax] [ScalarType (Integer W32)]
    [source_i32_binding (subgroup_native_initial_bits plan)] (source_word_region syntax) 0 (Z.of_nat wso_count) after state Bounds Start Loop)
    as [results [Fold Bound]].
  change (run_runtime_for budget Index64 [ScalarType (Integer W32)] (subgroup_source_fold_body syntax budget cfg context parent)
    (Z.of_nat 0) (Z.of_nat wso_count) 1 [source_i32_binding (subgroup_native_initial_bits plan)] (source_event_before event)=Returned (results,state)) in Fold.
  pose proof (wso_iterations _ _ _ _ _ _ _ _ _ InitialRange Summary Fold) as Iterations.
  destruct (source_i32_full_fold_value _ _ _ _ _ _ _ _ InitialRange Summary Fold) as [-> ->].
  rewrite <-Term in Bound,Iterations;fold (wso_total (subgroup_source_output cols event)) in Bound.
  exists (source_event_before event),parent;split;[split;assumption|split;[exact OutputParent|split]].
  { intros index Range;destruct (Iterations index ltac:(lia)) as [carry [Carry Returned]];exists budget,carry;auto. }
  assert (KeptAfter:forall id value,parent id=Some value -> after id=Some value).
  { intros id value Known;eapply bind_runtime_values_preserves_existing;[exact Bound|exact Known]. }
  unfold subgroup_epilogue_region in End.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ End) as [rest [local [state [Prefix Last]]]].
  assert (Memory:state=source_event_before event) by (eapply (readonly_prefix_memory (subgroup_epilogue_prefix ids));[reflexivity|exact Prefix]).
  subst state.
  pose proof (subgroup_epilogue_index_value _ _ _ _ _ _ _ _ _ _ _ (KeptAfter _ _ Base) (KeptAfter _ _ ParentColumn) Prefix) as Index.
  unfold make_bits in Index;rewrite normalize_bits_small in Index by exact AddressRange;rewrite <-Position in Index.
  destruct rest as [|rest];cbn [eval_region_in_context] in Last;rewrite context_checked in Last;cbn [bind_execution] in Last;try discriminate.
  destruct (eval_instruction_in_context Index64 cfg context rest (eval_region_in_context rest Index64 cfg context)
    (StoreInstruction (epi_output ids) (epi_product1 ids) [epi_output_index ids]) local (source_event_before event))
    as [[last written]| | | |] eqn:Store;cbn [bind_execution] in Last;try discriminate.
  destruct (subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Store) as [-> [descriptor [binding [args [KnownView [Value [Args Write]]]]]]].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix _ _ (KeptAfter _ _ (Kept _ _ RootOutput))) as Output.
  unfold lookup_runtime_view in KnownView;rewrite Output in KnownView;injection KnownView as <-.
  cbn [lookup_scalars] in Args;rewrite Index in Args;cbn [bind_execution] in Args;injection Args as <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Write) as [raw [allocation [-> [Valid [Present Written]]]]].
  exists after,budget,(S rest),local,raw,allocation,written.
  split;[exact Bound|split;[exact Prefix|split;[exact Value|split;[exact Valid|split;[exact Index|split;[|split;[exact Present|exact Write]]]]]]].
  unfold wso_payload,subgroup_kernel_payload,subgroup_source_payload,subgroup_output_epilogue;rewrite OutputParent.
  change (match subgroup_source_payload_observer syntax cfg context parent snapshot (wso_total (subgroup_source_output cols event)) with
    | Some bytes=>bytes | None=>[0;0;0;0] end=encode_integer (config_byte_order cfg) Store32 raw).
  rewrite <-(subgroup_payload_observer_snapshot syntax cfg context parent (source_event_before event) snapshot).
  - unfold subgroup_source_payload_observer;rewrite Bound.
    rewrite (subgroup_epilogue_observer_minimal ids budget cfg context after (source_event_before event) (encode_integer (config_byte_order cfg) Store32 raw));
      [reflexivity|unfold observe_subgroup_epilogue;rewrite Prefix,Value;reflexivity].
  - exact EpiChecked.
  - intros other Other;eapply subgroup_caller_prefix_snapshot_frame;[exact contract|exact noalias| |exact output_view|exact EpiInputs|exact Frame].
    eapply parameter_environment_preserved;[eapply bind_runtime_values_preserves_existing;exact Other|exact ParentParameters].
Qed.

Theorem wso_chain : forall memory events final,subgroup_source_chain syntax cfg context memory events final ->
  Forall (subgroup_source_event_capture syntax context root) events ->
  Forall (fun event=>0<=source_event_group event /\ 0<=source_event_column event<cols /\
    0<=source_event_group event*cols+source_event_column event<scalar_modulus Index64 Index) events ->
  wso_frame memory -> Forall wso_output (map (subgroup_source_output cols) events).
Proof.
  intros memory events final Chain;induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Frame;[constructor|].
  inversion Captures as [|? ? Capture Later];subst;inversion Bounds as [|? ? [Group [Column Address]] LaterBounds];subst.
  cbn [map];constructor;[exact (wso_event event Capture Execute Group Column Address Frame)|apply IH;[exact Later|exact LaterBounds|]].
  destruct Frame as [Frame [a [b [Before [Snapshot Header]]]]].
  destruct (subgroup_recipe_event_write function plan recipe cfg context entry root snapshot parameters schema values entries view event checked eq_refl
    contract noalias bound output_view context_checked root_run Capture Execute Group Column Address Frame) as [allocation [Present Written]].
  rewrite Before in Present;injection Present as <-;rewrite Written;unfold wso_frame,subgroup_output_memory;split.
  - intros id Different;rewrite replace_allocation_other by exact Different;exact (Frame _ Different).
  - eexists _,b;split;[unfold replace_allocation;rewrite Nat.eqb_refl;reflexivity|split;[exact Snapshot|rewrite <-Header;reflexivity]].
Qed.
End Output.
