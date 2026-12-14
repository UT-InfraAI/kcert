(** * The words an exact flushing flat stage writes (#1356)

    The whole-stage form of [FlushUnitStage.ff_iteration_premises]: the original source of a stage that
    [ffx_stage_recipe] accepts (an [Index64] flat same-index loop over [0, count) whose body is a checked flat tail
    ending in the flush tail, with unit-stride FP32 caller views) runs to a final memory in which every word of the
    output view below [count] is finite, below [2^54] and zero or normal ([ffx_source_words]). The run is the
    source's own ([source_api_execute], as [WgmmaConvPremiseRange.ttx_source_bytes]), so the result holds for any exact
    pass that schedules the stage. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding StructuredIR Structured RuntimeStructured
 ExecutionOutcome StaticTypes RuntimeTypes FloatingBits RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref MemoryEquivalence
 LaunchContext SerialInvocation MemoryTotality Invocation NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract ValuePremise.
From Kcert.Analyses Require Import admission.SourceAdmission execution.IterationControl integer.SubgroupNativeOrigin
 integer.SubgroupCallerViews integer.I32SubgroupMemory readonly.ReadonlyRegion prefix.PrefixExecution prefix.PurePrefix
 prefix.PurePrefixPositiveAgreement.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexLoop SameIndexIteration.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceIteration Tf32SourcePrefix.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail GemmSourceKernel.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
From Kcert.Analyses.numerics Require Import FlushUnitWord FlushUnitTail.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceSubgroupAdmission SourcePipeline.
From Kcert.Numerics.output Require Import FlushUnitStage WgmmaConvPremiseRange.
Import ListNotations.
Open Scope nat_scope.

(** ** The recipe of an exact flushing flat stage *)
(** The column width the source's remainder divides by (any width works when there is no remainder). *)
Definition ffx_width (body:structured_region) : nat :=
  match describe_store_loop body with
  | Some loop=>match sl_body loop with
    | _::ScalarInstruction _ _ [_;divisor]::_=>
      match tc_root_constant (sl_prefix loop) divisor Index with Some w=>Z.to_nat w | None=>1 end
    | _=>1 end
  | None=>1 end.

Definition ffx_source_recipe (parameters:list (nat*runtime_type)) (body:structured_region) : option (gf_tail*(nat*nat)) :=
  let width:=ffx_width body in
  match gf_decode_tail width body with
  | Some tail=>let loop:=gf_loop tail in
    match wf_parameter_position parameters (sl_upper loop),wf_parameter_position parameters (sl_view loop) with
    | Some count,Some output=>
      if ff_gf_checkb tail && (Z.of_nat width <? 2^62)%Z && tc_root_constantsb (sl_prefix loop) &&
         tc_constant_is (sl_prefix loop) (sl_lower loop) Index 0 && tc_constant_is (sl_prefix loop) (sl_step loop) Index 1 &&
         subgroup_caller_fp32_viewb parameters (gf_input tail) && subgroup_caller_fp32_viewb parameters (sl_view loop) &&
         forallb (subgroup_caller_fp32_viewb parameters) (ep_tail_views (gf_instructions tail))
      then Some (tail,(count,output)) else None
    | _,_=>None end
  | None=>None end.

Definition ffx_stage_recipe (original:subgroup_native_origin) : option (gf_tail*(nat*nat)) :=
  match subgroup_origin_index original with
  | Index64=>ffx_source_recipe (subgroup_origin_parameters original) (subgroup_origin_body original)
  | Index32=>None end.
Definition ffx_pipeline_recipe target (component:source_pipeline_component target) :=
  ffx_stage_recipe (source_api_native_origin target (pipeline_session _ component)).

Lemma ffx_root_readonly : forall root,tc_root_constantsb root=true -> forallb readonly_primitiveb root=true.
Proof.
  unfold tc_root_constantsb;induction root as [|i rest IH];intros C;[reflexivity|].
  cbn [forallb] in C|-*;apply Bool.andb_true_iff in C as [H R].
  rewrite (IH R),Bool.andb_true_r.
  destruct i;cbn in H|-*;first [reflexivity|discriminate].
Qed.

Lemma ffx_half : scalar_half Index64 Index=9223372036854775808%Z.
Proof. reflexivity. Qed.

Lemma ffx_loop_value_below : forall hv,(loop_value Index64 hv<scalar_half Index64 Index)%Z.
Proof.
  intros [t b|t];cbn [loop_value].
  - exact (proj2 (signed_bits_index_range Index64 b)).
  - rewrite ffx_half;lia.
Qed.

(** The four bytes of the word [w] at element [j] of an allocation. *)
Definition ffx_word_at cfg (a:byte_allocation) j w :=
  forall t,t<4 -> allocation_cells a (4*Z.of_nat j+Z.of_nat t)%Z=nth_error (encode_integer (config_byte_order cfg) Store32 w) t.
Definition ffx_premised (w:Z) := (0<=w<2^32)%Z /\ value_premise_wordb 54 w=true /\ normal_premise_wordb w=true.

Lemma ffx_word_written : forall cfg a k w,
  ffx_word_at cfg (with_cells a (write_bytes (allocation_cells a) (4*Z.of_nat k)%Z (encode_integer (config_byte_order cfg) Store32 w))) k w.
Proof.
  intros cfg a k w t T;cbn [allocation_cells with_cells];unfold write_bytes.
  rewrite encode_integer_length;change (storage_bytes Store32) with 4.
  replace ((4*Z.of_nat k <=? 4*Z.of_nat k+Z.of_nat t) && (4*Z.of_nat k+Z.of_nat t <? 4*Z.of_nat k+Z.of_nat 4))%Z with true
    by (symmetry;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
  replace (4*Z.of_nat k+Z.of_nat t-4*Z.of_nat k)%Z with (Z.of_nat t) by lia;rewrite Nat2Z.id;reflexivity.
Qed.
Lemma ffx_word_kept : forall cfg a k j w bs,j<>k -> List.length bs=4 ->
  ffx_word_at cfg a j w -> ffx_word_at cfg (with_cells a (write_bytes (allocation_cells a) (4*Z.of_nat k)%Z bs)) j w.
Proof.
  intros cfg a k j w bs Other Length At t T;cbn [allocation_cells with_cells];unfold write_bytes;rewrite Length.
  replace ((4*Z.of_nat k <=? 4*Z.of_nat j+Z.of_nat t) && (4*Z.of_nat j+Z.of_nat t <? 4*Z.of_nat k+Z.of_nat 4))%Z with false.
  - exact (At t T).
  - symmetry;apply Bool.andb_false_iff;destruct (Nat.lt_ge_cases j k);[left;apply Z.leb_gt|right;apply Z.ltb_ge];lia.
Qed.

(** A premised word read back through a unit-stride FP32 view at offset 0. *)
Lemma ffx_read_word : forall cfg ctx (memory:byte_memory) d a j w raw,
  memory (view_allocation d)=Some a -> view_element d=Store32 -> view_offset d=0%Z -> view_strides d=[1%Z] ->
  ffx_word_at cfg a j w -> ffx_premised w ->
  premise_word Index64 cfg ctx memory d (Z.of_nat j)=Some raw -> value_premise_wordb 54 raw=true /\ normal_premise_wordb raw=true.
Proof.
  intros cfg ctx memory d a j w raw Present Element Offset Strides At [Range Premised] Word.
  unfold premise_word in Word.
  destruct (eval_runtime_memref_load _ _ _ _ _ _) as [[s|m|[fmt r|fmt]|fmt m]| | | |] eqn:Load;try discriminate.
  destruct fmt;try discriminate;injection Word as <-.
  assert (Raw:r=normalize_bits Index64 (storage_type Store32)
    (decode_integer (config_byte_order cfg) (encode_integer (config_byte_order cfg) Store32 w))).
  { apply (ttx_load_bytes Index64 cfg ctx memory d a (Z.of_nat j) r _ Present Element Offset Strides
      (encode_integer_length (config_byte_order cfg) Store32 w) (encode_integer_valid _ _ _));[|exact Load].
    intros k K;exact (At k K). }
  rewrite Raw.
  change (2^32)%Z with 4294967296%Z in Range.
  rewrite (decode_encode_integer Index64) by (unfold value_well_formed;
    change (scalar_modulus Index64 (storage_type Store32)) with 4294967296%Z;lia).
  rewrite normalize_bits_small by (change (scalar_modulus Index64 (storage_type Store32)) with 4294967296%Z;lia).
  exact Premised.
Qed.

(** ** The source run of an exact flushing flat stage *)
Theorem ffx_source_words : forall target (session:source_session target) tail countp outputp values entries,
  let original:=source_api_native_origin target session in
  ffx_stage_recipe original=Some (tail,(countp,outputp)) ->
  source_api_input_check target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=true ->
  let cfg:=source_contract_memory target in let context:=source_subgroup_context target in
  exists final output_view hv,
  source_contract_index target=Index64 /\
  source_api_execute target session (initial_source_stage _ _ _ _ (session_admission _ session)) values entries=Returned ([],final) /\
  argument_view values outputp=Some output_view /\
  nth_error values countp=Some (ScalarBinding hv) /\
  ((0<loop_value Index64 hv)%Z -> exists allocation,listed_memory entries (view_allocation output_view)=Some allocation) /\
  forall i raw,(0<=i<loop_value Index64 hv)%Z ->
    premise_word Index64 cfg (execution_access_context context) final output_view i=Some raw ->
    value_premise_wordb 54 raw=true /\ normal_premise_wordb raw=true.
Proof.
  intros target session tail countp outputp values entries original Selected Input cfg context.
  unfold ffx_stage_recipe in Selected.
  destruct (subgroup_origin_index original) eqn:Width64;[discriminate|].
  unfold ffx_source_recipe in Selected.
  destruct (gf_decode_tail _ _) as [tail'|] eqn:Decode;[|discriminate].
  destruct (wf_parameter_position _ (sl_upper (gf_loop tail'))) as [count'|] eqn:CountPosition;[|discriminate].
  destruct (wf_parameter_position _ (sl_view (gf_loop tail'))) as [output'|] eqn:OutputPosition;[|discriminate].
  destruct (_ && _) eqn:Checks;[|discriminate].
  injection Selected as -> -> ->.
  repeat rewrite Bool.andb_true_iff in Checks.
  destruct Checks as [[[[[[[Flush WidthBound] Roots] Lower] Step] InputView] OutputView] TailViews].
  apply Z.ltb_lt in WidthBound.
  change (source_contract_index target=Index64) in Width64.
  destruct (source_api_checked_input_contract _ _ _ _ _ Input) as [Contract Globals].
  change (input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (subgroup_origin_parameters original)) (session_schema _ session) values entries) in Contract.
  rewrite Width64 in Contract.
  destruct (source_api_execute_total _ _ _ _ _ Input) as [final Execute].
  pose proof Execute as Run;unfold source_api_execute in Run;rewrite Input in Run.
  unfold source_api_run in Run;cbn [initial_source_stage stage_checked] in Run.
  destruct (attach_arguments _ values) as [arguments| | | |] eqn:Attached;try discriminate.
  change (attach_arguments (subgroup_origin_parameters original) values=Returned arguments) in Attached.
  destruct (serial_kernel_check_sound _ _ (serial_source_checked _ _ _ _ (session_admission _ session)))
    as [Attributions [Unique [Integers [Identity [IdsChecked [Types [Program [FunctionCheck [Launch Rest]]]]]]]]].
  assert (ParameterEnvironment:parameter_environment (subgroup_origin_parameters original) values (argument_environment arguments)).
  { eapply attached_parameter_environment;[exact Unique|exact Attached]. }
  assert (ContextChecked:check_execution_context Index64 (source_subgroup_context target)=Returned tt).
  { rewrite <-Width64;apply serial_execution_context_checked;exact Launch. }
  change (eval_region_in_context
    (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    (source_contract_index target) (source_contract_memory target) (source_subgroup_context target) ReturnExit []
    (subgroup_origin_body original) (argument_environment arguments) (listed_memory entries)=Returned ([],final)) in Run.
  remember (source_execution_fuel _ _ _ _ _ (plan_execution _ _ _ _ (serial_source_plan _ _ _ _ (session_admission _ session))))
    as budget eqn:Budget in Run.
  rewrite Width64 in Run.
  set (parameters:=subgroup_origin_parameters original) in *.
  set (env0:=argument_environment arguments) in *.
  set (width:=ffx_width (subgroup_origin_body original)) in *.
  set (loop:=gf_loop tail) in *.
  destruct (gf_decode_shape _ _ _ Decode) as [Columns [Positive [Describe _]]].
  rewrite (describe_store_loop_sound _ _ Describe) in Run;unfold flat_region in Run.
  destruct (flat_loop_region_returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ ContextChecked Run)
    as [rest [local [middle [lo [hi [st [Prefix [Lo [Hi [St Loop]]]]]]]]]].
  (* The root constants. *)
  assert (Pure:forallb pure_prefix_instruction (sl_prefix loop)=true) by (apply gm_root_constants_pure;exact Roots).
  pose proof (actual_pure_prefix_execution_has_history _ _ _ _ _ _ _ _ _ _ Pure Prefix) as PurePrefix.
  pose proof (readonly_prefix_memory _ _ _ _ _ _ _ _ _ _ (ffx_root_readonly _ Roots) Prefix) as ->.
  pose proof (tc_pure_keeps _ _ _ _ PurePrefix) as Keep.
  pose proof (tc_root_prefix _ _ _ _ ContextChecked Roots PurePrefix) as RootBound.
  assert (RootIndex:forall id v,tc_constant_is (sl_prefix loop) id Index v=true ->
    local id=Some (ScalarBinding (make_bits Index64 Index v))).
  { intros id v Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (sl_prefix loop) id Index) as [w|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst w.
    destruct (tc_root_constant_member _ _ _ _ Roots Found) as [instruction [Member Binding]].
    exact (RootBound _ _ _ Member Binding). }
  pose proof (RootIndex _ _ Lower) as LowerBound.
  change (gf_loop tail) with loop in Lo,Hi,St,Loop.
  unfold lookup_scalar in Lo,St,Hi.
  rewrite LowerBound in Lo;injection Lo as <-.
  rewrite (RootIndex _ _ Step) in St;injection St as <-.
  (* The count. *)
  destruct (wf_position_from_sound _ _ _ _ CountPosition) as [_ [count_type CountAt]];rewrite Nat.sub_0_r in CountAt.
  destruct (ParameterEnvironment _ _ _ CountAt) as [cb [CountValue CountKnown]].
  rewrite (Keep _ _ CountKnown) in Hi.
  destruct cb as [hv| | |];try discriminate;injection Hi as <-.
  (* The views. *)
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment InputView) as [xview [Hx _]].
  destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment OutputView)
    as [output_view [ViewBound [Element [Offset Strides]]]].
  destruct (wf_position_from_sound _ _ _ _ OutputPosition) as [_ [out_type ViewAt]];rewrite Nat.sub_0_r in ViewAt.
  destruct (ParameterEnvironment _ _ _ ViewAt) as [view_binding [ViewValue ViewKnown]].
  rewrite ViewBound in ViewKnown;injection ViewKnown as <-.
  assert (Output:argument_view values outputp=Some output_view)
    by (unfold argument_view;rewrite ViewValue;reflexivity).
  (* The loop. *)
  destruct (eval_runtime_for_run _ _ _ _ _ _ _ _ _ Loop) as [_ [_ Typed]].
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Typed) as [_ [n [states [First [Last LoopRun]]]]].
  change (loop_value Index64 (make_bits Index64 Index 0))%Z with 0%Z in LoopRun.
  change (loop_value Index64 (make_bits Index64 Index 1))%Z with 1%Z in LoopRun.
  set (oid:=view_allocation output_view).
  assert (StepAt:forall k,k<n -> exists allocation w,states k oid=Some allocation /\
    states (S k)=subgroup_output_memory (states k) oid allocation
      (write_bytes (allocation_cells allocation) (4*Z.of_nat k)%Z (encode_integer (config_byte_order cfg) Store32 w)) /\
    ffx_premised w).
  { intros k K.
    destruct (loop_run_steps _ _ _ _ _ _ _ LoopRun k K) as [Below Body].
    destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ Body) as [env [Fresh BodyRun]].
    assert (KRange:(0<=0+Z.of_nat k*1<scalar_half Index64 Index)%Z)
      by (pose proof (ffx_loop_value_below hv);lia).
    pose proof (tc_fresh _ _ _ _ Fresh) as Induction.
    rewrite tc_index_value in Induction by exact KRange.
    replace (0+Z.of_nat k*1)%Z with (Z.of_nat k) in Induction by lia.
    pose proof (tc_keeps_fresh _ _ _ _ Fresh) as KeepFresh.
    assert (KeepAll:tc_keeps env0 env) by (eapply tc_keeps_trans;[exact Keep|exact KeepFresh]).
    set (load:=fun (v n:nat)=>match env0 v with
      | Some (FloatingMemrefBinding Binary32 d)=>Some (tc_load_word cfg context (states k) d (Z.of_nat n))
      | _=>None end).
    destruct (ff_iteration_premises cfg context width (subgroup_origin_body original) tail load k env rest (states k)
      (states (S k)) xview output_view Decode Flush ContextChecked Induction) as [allocation [w [Present [Next Premises]]]].
    - apply KeepFresh,LowerBound.
    - pose proof (ffx_loop_value_below hv);lia.
    - apply KeepAll,Hx.
    - apply KeepAll,ViewBound.
    - intros id Is;apply KeepFresh;rewrite (RootIndex _ _ Is),tc_index_value by (rewrite ffx_half;lia);reflexivity.
    - intros id Literal;destruct (ep_root_environment_member _ _ Literal) as [instruction [b [Member [Binding Model]]]].
      exists b;split;[apply KeepFresh;exact (RootBound _ _ _ Member Binding)|exact Model].
    - intros view Member.
      assert (Checked:subgroup_caller_fp32_viewb parameters view=true)
        by (rewrite forallb_forall in TailViews;exact (TailViews _ Member)).
      destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParameterEnvironment Checked) as [d [Hd _]].
      exists d;split;[apply KeepAll,Hd|intros m;unfold load;rewrite Hd;reflexivity].
    - exact Element.
    - exact Offset.
    - exact Strides.
    - exact BodyRun.
    - exists allocation,w;split;[exact Present|split;[exact Next|exact Premises]]. }
  assert (Inv:forall k,k<=n -> forall j,j<k -> exists a w,states k oid=Some a /\ ffx_word_at cfg a j w /\ ffx_premised w).
  { induction k as [|k IH];intros K j J;[lia|].
    destruct (StepAt k ltac:(lia)) as [allocation [w [Present [Next Pw]]]].
    rewrite Next;unfold subgroup_output_memory.
    exists (with_cells allocation (write_bytes (allocation_cells allocation) (4*Z.of_nat k)%Z
      (encode_integer (config_byte_order cfg) Store32 w))).
    rewrite replace_allocation_same.
    destruct (Nat.eq_dec j k) as [->|Other].
    - exists w;split;[reflexivity|split;[apply ffx_word_written|exact Pw]].
    - destruct (IH ltac:(lia) j ltac:(lia)) as [a [w' [Pa [At Pw']]]].
      rewrite Pa in Present;injection Present as ->.
      exists w';split;[reflexivity|split;[apply ffx_word_kept;[exact Other|apply encode_integer_length|exact At]|exact Pw']]. }
  exists final,output_view,hv.
  pose proof (loop_run_stop _ _ _ _ _ _ _ LoopRun) as Stop.
  split;[exact Width64|split;[exact Execute|split;[exact Output|split;[exact CountValue|split]]]].
  { intros Nonempty.
    destruct (StepAt 0 ltac:(lia)) as [allocation [_ [Present _]]].
    rewrite First in Present;exists allocation;exact Present. }
  intros i raw I Word.
  destruct (Inv n (le_n n) (Z.to_nat i) ltac:(lia)) as [a [w [Pa [At Pw]]]].
  rewrite Last in Pa.
  replace i with (Z.of_nat (Z.to_nat i)) in Word by lia.
  exact (ffx_read_word cfg _ final output_view a (Z.to_nat i) w raw Pa Element Offset Strides At Pw Word).
Qed.
