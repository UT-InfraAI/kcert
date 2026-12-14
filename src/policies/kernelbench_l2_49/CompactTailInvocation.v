(** Entry constants and nested-loop origins of the accepted compact tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Reals.Reals Logic.FunctionalExtensionality Lia.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome FloatingBits FloatingOps RuntimeMemory NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext Memref.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingSubtraction PolicyOperations.
From Kcert.Analyses.execution Require Import RuntimeLoopPartition ScalarIterationDecomposition.
From Kcert.Analyses.grid Require Import RnnSourceRun.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixPositiveAgreement.
From Kcert.Analyses.memory Require Import MemoryInstructionScheduling.
From Kcert.Analyses.numerics Require Import PhaseTailLayout.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourcePrefix.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource CompactChannelExecution CompactChannelMemory.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactArithmetic CompactLayout CompactTailAddress CompactTailGather
  CompactTailMemory CompactTailPixel CompactTailPixelWrites CompactTailRow CompactTailSerial.
From Kcert.Numerics.output Require Import Tf32PipelineStage.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_checked_root_instruction : forall instruction,
  vcr_root_constantb instruction=true ->
  pure_prefix_instruction instruction=true /\ readonly_primitiveb instruction=true /\
  (exists description,tc_root_binding instruction=Some description).
Proof.
  intros instruction Allowed. unfold vcr_root_constantb in Allowed.
  destruct instruction;try discriminate.
  - destruct operation as [opcode inputs result_type flags]. destruct opcode;try discriminate.
    destruct inputs as [|input inputs],result_type as [[]|],flags as [|flag flags],operands as [|arg operands];try discriminate.
    cbn [pure_prefix_instruction readonly_primitiveb tc_root_binding]. repeat split. eexists. reflexivity.
  - destruct operation;try discriminate. destruct format,operands as [|arg operands];try discriminate.
    cbn [pure_prefix_instruction readonly_primitiveb tc_root_binding]. repeat split. eexists. reflexivity.
Qed.

Theorem l49_decoded_root_values : forall cfg context fuel root initial memory remaining final state,
  check_execution_context Index64 context=Returned tt ->
  forallb vcr_root_constantb root=true ->
  eval_instruction_prefix fuel Index64 cfg context root initial memory=Returned (remaining,(final,state)) ->
  state=memory /\ l49_root_index_values root final /\
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) /\
  (forall identity word,tc_constant_is root identity Index word=true ->
    final identity=Some (ScalarBinding (make_bits Index64 Index word))).
Proof.
  intros cfg context fuel root initial memory remaining final state Context Checked Run.
  assert (Allowed:forall step,In step root->vcr_root_constantb step=true) by (now apply forallb_forall).
  assert (Pure:forallb pure_prefix_instruction root=true).
  { apply forallb_forall. intros step Member. exact (proj1 (l49_checked_root_instruction _ (Allowed _ Member))). }
  assert (Readonly:forallb readonly_primitiveb root=true).
  { apply forallb_forall. intros step Member. exact (proj1 (proj2 (l49_checked_root_instruction _ (Allowed _ Member)))). }
  assert (Constants:tc_root_constantsb root=true).
  { unfold tc_root_constantsb. apply forallb_forall. intros step Member.
    destruct (l49_checked_root_instruction _ (Allowed _ Member)) as [_ [_ [binding Read]]]. now rewrite Read. }
  pose proof (actual_pure_prefix_execution_has_history _ _ _ _ _ _ _ _ _ _ Pure Run) as PureRun.
  pose proof (tc_root_prefix _ _ _ _ Context Constants PureRun) as Values.
  split;[eapply readonly_prefix_memory;eassumption|]. split.
  - intros identity word Member.
    pose proof (Allowed _ Member) as Range.
    cbn [vcr_root_constantb] in Range. apply andb_true_iff in Range as [Lower Upper].
    apply Z.leb_le in Lower,Upper.
    specialize (Values _ _ _ Member eq_refl).
    change (final identity=Some (ScalarBinding (make_bits Index64 Index word))) in Values.
    now rewrite tc_make_index_small in Values by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  - split.
    + intros identity word Member. split.
      * exact (Values _ _ _ Member eq_refl).
      * pose proof (Allowed _ Member) as Check. cbn [vcr_root_constantb] in Check.
        apply orb_true_iff in Check as [Zero|One];apply Z.eqb_eq in Zero || apply Z.eqb_eq in One;
          subst word;apply floating_raw_validb_spec;reflexivity.
    + intros identity word Check. unfold tc_constant_is in Check.
      destruct (tc_root_constant root identity Index) as [actual|] eqn:Constant;[|discriminate].
      apply Z.eqb_eq in Check as ->.
      destruct (tc_root_constant_member _ _ _ _ Constants Constant) as [instruction [Member Bound]].
      exact (Values _ _ _ Member Bound).
Qed.

Lemma l49_runtime_loop_visit : forall iterations body start limit index memory final (invariant:byte_memory->Prop),
  start<=index<limit ->
  invariant memory ->
  (forall i before values after,start<=i<limit -> invariant before -> body i [] before=Returned (values,after) -> invariant after) ->
  run_runtime_for iterations Index64 [] body start limit 1 [] memory=Returned ([],final) ->
  exists before after,invariant before /\ body index [] before=Returned ([],after).
Proof.
  intros iterations body start limit index memory final invariant Range Initial Step Run.
  destruct (runtime_empty_loop_split iterations Index64 body start index limit memory final ltac:(lia) Run)
    as (prefix & suffix & before & Earlier & Later).
  assert (At:invariant before).
  { eapply (rs_unit_loop (fun _=>invariant) prefix body start index memory [] before);[lia|exact Initial| |exact Earlier].
    intros i here values there I Here Visit. exact (Step i here values there ltac:(lia) Here Visit). }
  destruct suffix as [|rest].
  { cbn [run_runtime_for run_typed_for] in Later.
    rewrite (proj2 (Z.ltb_lt _ _) (proj2 Range)) in Later. discriminate. }
  destruct (runtime_empty_iteration_origin _ _ _ _ _ _ _ _ (proj2 Range) Later) as [after [Visited _]].
  now exists before,after.
Qed.

Lemma l49_decoded_counted_run : forall cfg context fuel expected lower upper step induction body
    env memory final start limit,
  check_execution_context Index64 context=Returned tt ->
  env lower=Some (ScalarBinding (Bits Index start)) ->
  env upper=Some (ScalarBinding (Bits Index limit)) ->
  env step=Some (ScalarBinding (Bits Index 1)) ->
  0<=start<scalar_half Index64 Index -> 0<=limit<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context expected []
    (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd expected [])) env memory
    =Returned ([],final) ->
  exists inner_fuel,
    run_runtime_for inner_fuel Index64 []
      (rs_unit_body (eval_region_in_context inner_fuel Index64 cfg context) env induction body)
      start limit 1 [] memory=Returned ([],final).
Proof.
  intros cfg context [|fuel] expected lower upper step induction body env memory final start limit
    Context Lower Upper Step LoRange HiRange Run;
    cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution] in Run;[discriminate|].
  destruct (eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context)
    (ForInstruction lower upper step induction [] [] [] [] body) env memory) as [[local state]| | | |] eqn:Loop;
    cbn [bind_execution] in Run;try discriminate.
  destruct (rs_for_unit cfg context Context _ _ _ _ _ _ _ _ _ _ _ _ _ Loop Lower Upper Step LoRange HiRange)
    as [_ [out Ran]].
  assert (Empty:runtime_arguments_check Index64 [] out=true).
  { exact (run_typed_for_result_typed runtime_binding (runtime_arguments_check Index64 []) fuel Index64 _
      start limit 1 [] memory out state eq_refl Ran). }
  destruct out;[|discriminate]. exists fuel.
  assert (Same:state=final).
  { destruct fuel as [|end_fuel];cbn [eval_region_in_context] in Run;rewrite Context in Run;
      cbn [bind_execution] in Run;[discriminate|].
    destruct expected;cbn [exit_eqb check_runtime_region_result lookup_bindings check_typed_region_result
      bind_execution runtime_arguments_check] in Run;now injection Run as <-. }
  now subst state.
Qed.

Lemma l49_decoded_counted_body : forall cfg context fuel env induction body index before values after,
  0<=index<scalar_half Index64 Index ->
  rs_unit_body (eval_region_in_context fuel Index64 cfg context) env induction body index [] before=Returned (values,after) ->
  exists entered,
  bind_fresh env induction (ScalarBinding (Bits Index index))=Returned entered /\
  eval_region_in_context fuel Index64 cfg context YieldExit [] body entered before=Returned ([],after).
Proof.
  intros cfg context fuel env induction body index before values after Range Run.
  unfold rs_unit_body in Run. cbn [bind_runtime_values] in Run.
  rewrite tc_make_index_small in Run by exact Range.
  destruct (bind_fresh env induction (ScalarBinding (Bits Index index))) as [entered| | | |] eqn:Bound;
    cbn [bind_execution] in Run;try discriminate.
  pose proof (eval_region_in_context_result_typed _ _ _ _ _ _ _ _ _ _ _ Run) as Typed.
  destruct values;[|discriminate]. now exists entered.
Qed.

Section CountedVisit.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable fuel:nat.
Variable expected:region_exit.
Variables lower upper step induction:nat.
Variable body:structured_region.
Variable env:runtime_environment.
Variable memory final:byte_memory.
Variables start limit:Z.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Hypothesis Lower:env lower=Some (ScalarBinding (Bits Index start)).
Hypothesis Upper:env upper=Some (ScalarBinding (Bits Index limit)).
Hypothesis Step:env step=Some (ScalarBinding (Bits Index 1)).
Hypothesis LoRange:0<=start<scalar_half Index64 Index.
Hypothesis HiRange:0<=limit<scalar_half Index64 Index.
Hypothesis Run:eval_region_in_context fuel Index64 cfg context expected []
  (RegionDo (ForInstruction lower upper step induction [] [] [] [] body) (RegionEnd expected [])) env memory
  =Returned ([],final).
Variable invariant:byte_memory->Prop.
Hypothesis Initial:invariant memory.
Hypothesis Preserve:forall inner_fuel index entered before after,
  start<=index<limit -> bind_fresh env induction (ScalarBinding (Bits Index index))=Returned entered ->
  invariant before -> eval_region_in_context inner_fuel Index64 cfg context YieldExit [] body entered before=Returned ([],after) ->
  invariant after.

Let loop_run := l49_decoded_counted_run cfg context fuel expected lower upper step induction body env memory final
  start limit Context Lower Upper Step LoRange HiRange Run.

Lemma l49_counted_step : forall inner_fuel index before values after,
  start<=index<limit -> invariant before ->
  rs_unit_body (eval_region_in_context inner_fuel Index64 cfg context) env induction body index [] before=Returned (values,after) ->
  invariant after.
Proof.
  intros inner_fuel index before values after Range At Execute.
  destruct (l49_decoded_counted_body cfg context inner_fuel env induction body index before values after
    ltac:(lia) Execute) as [entered [Bound Body]].
  exact (Preserve inner_fuel index entered before after Range Bound At Body).
Qed.

Lemma l49_decoded_counted_frame : start<=limit -> invariant final.
Proof.
  intros Range. destruct loop_run as [inner_fuel Ran].
  exact (rs_unit_loop (fun _=>invariant) inner_fuel _ start limit memory [] final Range Initial
    (l49_counted_step inner_fuel) Ran).
Qed.

Lemma l49_decoded_counted_visit : forall index,
  start<=index<limit ->
  exists inner_fuel entered before after,
  invariant before /\ bind_fresh env induction (ScalarBinding (Bits Index index))=Returned entered /\
  eval_region_in_context inner_fuel Index64 cfg context YieldExit [] body entered before=Returned ([],after).
Proof.
  intros index Range. destruct loop_run as [inner_fuel Ran].
  destruct (l49_runtime_loop_visit _ _ _ _ _ _ _ invariant Range Initial (l49_counted_step inner_fuel) Ran)
    as [before [after [At Visit]]].
  destruct (l49_decoded_counted_body cfg context inner_fuel env induction body index before [] after
    ltac:(lia) Visit) as [entered [Bound Body]].
  now exists inner_fuel,entered,before,after.
Qed.
End CountedVisit.

Definition l49_only_output (initial:byte_memory) output_view (current:byte_memory) :=
  forall other,other<>view_allocation output_view -> current other=initial other.

Lemma l49_pixel_region_frame : forall cfg context fuel steps env memory state output output_view,
  check_execution_context Index64 context=Returned tt ->
  forallb (vcr_pixel_memoryb output) steps=true ->
  env output=Some (FloatingMemrefBinding Binary32 output_view) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo (RegionEnd YieldExit []) steps)
    env memory=Returned ([],state) ->
  l49_only_output memory output_view state.
Proof.
  intros cfg context fuel steps env memory state output output_view Context Allowed Output Run other Separate.
  destruct (region_prefix_returned steps fuel Index64 cfg context YieldExit [] (RegionEnd YieldExit [])
    env memory [] state Run) as (remaining & local & after & Prefix & End).
  assert (Same:after=state).
  { destruct remaining;cbn [eval_region_in_context] in End;rewrite Context in End;
      cbn [exit_eqb check_runtime_region_result check_typed_region_result lookup_bindings bind_execution runtime_arguments_check]
        in End;[discriminate|now injection End as <-]. }
  subst after. exact (vcr_pixel_prefix_other_allocation steps output output_view fuel cfg context env memory
    remaining local state other Allowed Output Separate Prefix).
Qed.

Theorem l49_decoded_finish_pixel_origin : forall function decoded cfg context fuel entry input result
    batches batch pixel output_view,
  vcr_match function=true -> decode_normalized_function Index64 function=Some decoded ->
  check_execution_context Index64 context=Returned tt ->
  (forall bias output output_type identity,
    skipn 8 (decoded_function_parameters decoded)=[bias;(output,output_type);(identity,ScalarType Index)] ->
    entry identity=Some (ScalarBinding (Bits Index batches)) /\
    entry output=Some (FloatingMemrefBinding Binary32 output_view)) ->
  0<=batch<batches -> batches<=16 -> 0<=pixel<131072 ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (decoded_body (decoded_function_region decoded)) entry input
    =Returned ([],result) ->
  exists root steps bias bias_type output output_type batch_parameter batch_id pixel_id
    pixel_fuel entered before remaining final after,
  skipn 8 (decoded_function_parameters decoded)=[(bias,bias_type);(output,output_type);(batch_parameter,ScalarType Index)] /\
  vcr_pixel root (map fst (firstn 8 (decoded_function_parameters decoded))) bias output batch_id pixel_id steps=Some (tt,[]) /\
  forallb (vcr_pixel_memoryb output) steps=true /\
  eval_instruction_prefix pixel_fuel Index64 cfg context steps entered before=Returned (remaining,(final,after)) /\
  l49_root_index_values root final /\
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) /\
  l49_index_value final batch_id batch /\ l49_index_value final pixel_id pixel /\
  (forall identity binding,entry identity=Some binding -> entered identity=Some binding) /\
  l49_only_output input output_view before /\ l49_only_output input output_view result.
Proof.
  intros function decoded cfg context fuel entry input result batches batch pixel output_view Match Decode Context Bindings
    Batch BatchCapacity Pixel Run.
  destruct (vcr_match_checked function Match) as (parsed & root & steps & bias & bias_type & output & output_type &
    batch_parameter & lower & outer_step & batch_id & inner_begin & inner_end & inner_step & pixel_id & Parsed & Shape).
  rewrite Decode in Parsed. injection Parsed as <-. cbn zeta in Shape.
  destruct Shape as (Parameters & PhaseTypes & BiasType & OutputType & Code & Checked &
    Lower & Begin & End & OuterStep & InnerStep & Allowed & PixelPlan).
  rewrite Code in Run.
  destruct (region_prefix_returned root fuel Index64 cfg context ReturnExit [] _ entry input [] result Run)
    as (outer_fuel & outer_env & current & Root & Outer).
  destruct (l49_decoded_root_values cfg context fuel root entry input outer_fuel outer_env current Context Checked Root)
    as [-> [IndexValues [WordValues Controls]]].
  assert (Inherit:forall id binding,entry id=Some binding -> outer_env id=Some binding).
  { eapply instruction_prefix_preserves_existing;exact Root. }
  destruct (Bindings _ _ _ _ Parameters) as [BatchBinding OutputBinding].
  pose proof (Inherit _ _ BatchBinding) as Upper.
  pose proof (Inherit _ _ OutputBinding) as Output.
  set (invariant:=l49_only_output input output_view).
  assert (Initial:invariant input) by (intros other Separate;reflexivity).
  assert (ZeroRange:0<=0<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (BatchRange:0<=batches<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (PixelRange:0<=131072<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (PixelFrame:forall parent f index entered before after,
    parent output=Some (FloatingMemrefBinding Binary32 output_view) ->
    bind_fresh parent pixel_id (ScalarBinding (Bits Index index))=Returned entered ->
    invariant before ->
    eval_region_in_context f Index64 cfg context YieldExit [] (fold_right RegionDo (RegionEnd YieldExit []) steps)
      entered before=Returned ([],after) -> invariant after).
  { intros parent f index entered before after View Bound At Execute other Apart.
    pose proof (tc_fresh_keep _ _ _ _ _ _ Bound View) as Entered.
    rewrite (l49_pixel_region_frame _ _ _ _ _ _ _ _ _ Context Allowed Entered Execute other Apart).
    exact (At other Apart). }
  assert (BatchFrame:forall f index entered before after,
    0<=index<batches -> bind_fresh outer_env batch_id (ScalarBinding (Bits Index index))=Returned entered ->
    invariant before ->
    eval_region_in_context f Index64 cfg context YieldExit []
      (RegionDo (ForInstruction inner_begin inner_end inner_step pixel_id [] [] [] []
        (fold_right RegionDo (RegionEnd YieldExit []) steps)) (RegionEnd YieldExit [])) entered before=Returned ([],after) ->
    invariant after).
  { intros f index entered before after Active Bound At Execute.
    assert (Keep:forall id binding,outer_env id=Some binding -> entered id=Some binding).
    { intros id binding Known. exact (tc_fresh_keep _ _ _ _ id binding Bound Known). }
    exact (l49_decoded_counted_frame cfg context f YieldExit inner_begin inner_end inner_step pixel_id _
      entered before after 0 131072 Context (Keep _ _ (Controls _ _ Begin)) (Keep _ _ (Controls _ _ End))
      (Keep _ _ (Controls _ _ InnerStep)) ZeroRange PixelRange Execute invariant At
      (fun f i entered before after _ B A E=>PixelFrame _ f i entered before after (Keep _ _ Output) B A E) ltac:(lia)). }
  pose proof (l49_decoded_counted_frame cfg context outer_fuel ReturnExit lower batch_parameter outer_step batch_id _
    outer_env input result 0 batches Context (Controls _ _ Lower) Upper (Controls _ _ OuterStep)
    ZeroRange BatchRange Outer invariant Initial BatchFrame ltac:(lia)) as FinalFrame.
  destruct (l49_decoded_counted_visit cfg context outer_fuel ReturnExit lower batch_parameter outer_step batch_id _
    outer_env input result 0 batches Context (Controls _ _ Lower) Upper (Controls _ _ OuterStep)
    ZeroRange BatchRange Outer invariant Initial BatchFrame batch Batch)
    as (inner_fuel & inner_env & inner_before & inner_after & InnerFrame & BoundBatch & Inner).
  assert (EnteredBatch:forall id binding,outer_env id=Some binding -> inner_env id=Some binding).
  { intros id binding Known. exact (tc_fresh_keep _ _ _ _ id binding BoundBatch Known). }
  destruct (l49_decoded_counted_visit cfg context inner_fuel YieldExit inner_begin inner_end inner_step pixel_id _
    inner_env inner_before inner_after 0 131072 Context (EnteredBatch _ _ (Controls _ _ Begin))
    (EnteredBatch _ _ (Controls _ _ End)) (EnteredBatch _ _ (Controls _ _ InnerStep))
    ZeroRange PixelRange Inner invariant InnerFrame
    (fun f i entered before after _ B A E=>PixelFrame _ f i entered before after (EnteredBatch _ _ Output) B A E) pixel Pixel)
    as (pixel_fuel & entered & before & completed & BeforeFrame & BoundPixel & PixelRun).
  assert (EnteredPixel:forall id binding,inner_env id=Some binding -> entered id=Some binding).
  { intros id binding Known. exact (tc_fresh_keep _ _ _ _ id binding BoundPixel Known). }
  destruct (region_prefix_returned steps pixel_fuel Index64 cfg context YieldExit [] (RegionEnd YieldExit [])
    entered before [] completed PixelRun) as (remaining & final & after & Executed & Exit).
  assert (Final:forall id binding,entered id=Some binding -> final id=Some binding).
  { eapply instruction_prefix_preserves_existing;exact Executed. }
  assert (ConstantValues:forall id binding,outer_env id=Some binding -> final id=Some binding) by
    (intros;apply Final,EnteredPixel,EnteredBatch;assumption).
  exists root,steps,bias,bias_type,output,output_type,batch_parameter,batch_id,pixel_id,pixel_fuel,entered,before,remaining,final,after.
  split;[exact Parameters|]. split;[exact PixelPlan|]. split;[exact Allowed|]. split;[exact Executed|].
  split;[intros id word At;apply ConstantValues,IndexValues;exact At|].
  split.
  { intros id word At. destruct (WordValues id word At) as [Bound Valid]. now split;[apply ConstantValues|]. }
  split;[apply Final,EnteredPixel;eapply tc_fresh;exact BoundBatch|].
  split;[apply Final;eapply tc_fresh;exact BoundPixel|].
  split;[intros id binding Bound;now apply EnteredPixel,EnteredBatch,Inherit|].
  now split.
Qed.

Lemma l49_caller_gather_view : forall entry final output_view identity descriptor,
  (forall id binding,entry id=Some binding -> final id=Some binding) ->
  l49_gather_view entry output_view identity descriptor -> l49_gather_view final output_view identity descriptor.
Proof. intros entry final output_view identity descriptor Frame [Binding Separate]. split;[now apply Frame|exact Separate]. Qed.

Lemma l49_caller_logit_frame : forall cfg context entry initial current output_view phases inputs bias bias_view batch pixel,
  Forall2 (l49_gather_view entry output_view) phases inputs -> l49_gather_view entry output_view bias bias_view ->
  l49_only_output initial output_view current ->
  l49_pixel_logit cfg context current inputs bias_view batch pixel=l49_pixel_logit cfg context initial inputs bias_view batch pixel.
Proof.
  intros cfg context entry initial current output_view phases inputs bias bias_view batch pixel Views Bias Frame.
  assert (Load:forall descriptor index,view_allocation descriptor<>view_allocation output_view ->
    tc_load_word cfg context current descriptor index=tc_load_word cfg context initial descriptor index).
  { intros descriptor index Apart. unfold tc_load_word.
    now rewrite (runtime_load_allocation_local Index64 cfg (execution_access_context context) current initial
      (FloatingMemrefBinding Binary32 descriptor) descriptor [Bits Index index] eq_refl (Frame _ Apart)). }
  assert (Inputs:Forall (fun descriptor=>view_allocation descriptor<>view_allocation output_view) inputs).
  { induction Views;constructor;[exact (proj2 H)|exact IHViews]. }
  apply functional_extensionality;intro channel. unfold l49_pixel_logit.
  rewrite (Load bias_view _ (proj2 Bias)).
  assert (Map:map (fun descriptor=>tc_load_word cfg context current descriptor
      (l49_pixel_compact_base batch pixel+Z.of_nat channel)) inputs =
    map (fun descriptor=>tc_load_word cfg context initial descriptor
      (l49_pixel_compact_base batch pixel+Z.of_nat channel)) inputs).
  { apply map_ext_in. intros descriptor Member. apply Load. rewrite Forall_forall in Inputs. now apply Inputs. }
  now rewrite Map.
Qed.

Theorem l49_decoded_finish_active_word : forall function decoded cfg context fuel entry input result inputs bias_view output_view
    native_cells batches batch pixel channel spread,
  let hw:=config_hardware cfg in
  let logits b p:=l49_pixel_logit cfg context input inputs bias_view (Z.of_nat b) (Z.of_nat p) in
  let row:=logits batch pixel in
  let value b c p:=l49_native_channel_word hw (logits b p) c in
  fp32_hardware_documented hw ->
  vcr_match function=true -> decode_normalized_function Index64 function=Some decoded ->
  check_execution_context Index64 context=Returned tt ->
  Forall2 (l49_gather_view entry output_view) (map fst (firstn 8 (decoded_function_parameters decoded))) inputs ->
  length inputs=8%nat ->
  (forall bias bias_type output output_type count,
    skipn 8 (decoded_function_parameters decoded)=[(bias,bias_type);(output,output_type);(count,ScalarType Index)] ->
    entry count=Some (ScalarBinding (Bits Index (Z.of_nat batches))) /\
    entry output=Some (FloatingMemrefBinding Binary32 output_view) /\ l49_gather_view entry output_view bias bias_view) ->
  view_element output_view=Store32 -> view_offset output_view=0 -> view_strides output_view=[1] ->
  (batch<batches<=16)%nat -> (pixel<131072)%nat -> (channel<64)%nat ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (decoded_body (decoded_function_region decoded)) entry input
    =Returned ([],result) ->
  (forall j,(j<64)%nat -> policy_finite (row j)) ->
  (forall a b,(a<64)%nat -> (b<64)%nat -> (fp32_word_real (row a)-fp32_word_real (row b)<=spread)%R) ->
  (forall c,(c<64)%nat ->
    let prob:=l49_native_probability hw (l49_row_term hw row (l49_owned_maximum row)) c in
    let div:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 prob)) in
    policy_finite prob /\ (bpow radix2 (-126)<=Rabs (fp32_word_real div)<bpow radix2 126)%R) ->
  let index:=l49_store_index batch (Z.of_nat pixel) channel in
  l49_only_output input output_view result /\
  read_bytes (wp_log_cells cfg (l49_tail_log batches value) native_cells) (4*index) 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 (value batch channel pixel)) /\
  exists root steps pixel_fuel entered before remaining final after rest,
    eval_instruction_prefix pixel_fuel Index64 cfg context steps entered before=Returned (remaining,(final,after)) /\
    l49_root_index_values root final /\ l49_only_output input output_view before /\
    l49_serial_output_write cfg context pixel_fuel entered before remaining final after output_view index (value batch channel pixel) rest.
Proof.
  intros function decoded cfg context fuel entry input result inputs bias_view output_view native_cells batches batch
    pixel channel spread hw logits row value Documented Match Decode Context Views Count Bindings
    Width Offset Stride Batch Pixel Channel Run Finite Span Divisor index.
  assert (BatchBound:0<=Z.of_nat batch<Z.of_nat batches) by lia.
  assert (PixelBound:0<=Z.of_nat pixel<131072).
  { split;[lia|]. change (Z.of_nat pixel<Z.of_nat 131072). now apply Nat2Z.inj_lt. }
  assert (Caller:forall bias output output_type count,
    skipn 8 (decoded_function_parameters decoded)=[bias;(output,output_type);(count,ScalarType Index)] ->
    entry count=Some (ScalarBinding (Bits Index (Z.of_nat batches))) /\
    entry output=Some (FloatingMemrefBinding Binary32 output_view)).
  { intros [bias bias_type] output output_type count Args. destruct (Bindings _ _ _ _ _ Args) as [B [O _]]. now split. }
  destruct (l49_decoded_finish_pixel_origin function decoded cfg context fuel entry input result
    (Z.of_nat batches) (Z.of_nat batch) (Z.of_nat pixel) output_view Match Decode Context Caller BatchBound ltac:(lia)
    PixelBound Run) as (root & steps & bias & bias_type & output & output_type & count & batch_id & pixel_id &
    pixel_fuel & entered & before & remaining & final & after & Args & Accepted & Allowed & Executed & Constants &
    FloatConstants & B & P & Entered & Frame & ResultFrame).
  destruct (Bindings _ _ _ _ _ Args) as [_ [Output Bias]].
  assert (Inherited:forall id binding,entry id=Some binding -> final id=Some binding).
  { intros id binding Known. eapply instruction_prefix_preserves_existing;[exact Executed|now apply Entered]. }
  assert (FinalViews:Forall2 (l49_gather_view final output_view) (map fst (firstn 8 (decoded_function_parameters decoded))) inputs).
  { clear -Views Inherited. induction Views;constructor;[eapply l49_caller_gather_view;eassumption|assumption]. }
  assert (Row:l49_pixel_logit cfg context before inputs bias_view (Z.of_nat batch) (Z.of_nat pixel)=row).
  { exact (l49_caller_logit_frame _ _ _ _ _ _ _ _ _ _ _ _ Views Bias Frame). }
  assert (Scope:forall ch,(ch<64)%nat -> let logits:=l49_pixel_logit cfg context before inputs bias_view (Z.of_nat batch) (Z.of_nat pixel) in
    let q:=l49_native_probability hw (l49_row_term hw logits (l49_owned_maximum logits)) ch in
    let d:=l49_div_denominator (l49_exp_word hw (floating_compute_flip_sign Binary32 q)) in
    policy_finite q /\ (bpow radix2 (-126)<=Rabs (fp32_word_real d)<bpow radix2 126)%R).
  { intros ch Bound. cbn beta zeta. rewrite Row. exact (Divisor ch Bound). }
  assert (Valid:forall j,(j<64)%nat -> policy_finite (l49_pixel_logit cfg context before inputs bias_view (Z.of_nat batch) (Z.of_nat pixel) j)) by (rewrite Row;exact Finite).
  assert (Spread:forall a b,(a<64)%nat -> (b<64)%nat ->
    (fp32_word_real (l49_pixel_logit cfg context before inputs bias_view (Z.of_nat batch) (Z.of_nat pixel) a)-
      fp32_word_real (l49_pixel_logit cfg context before inputs bias_view (Z.of_nat batch) (Z.of_nat pixel) b)<=spread)%R)
    by (rewrite Row;exact Span).
  destruct (l49_decoded_pixel_native_words cfg context steps entered final before pixel_fuel remaining after root
    (map fst (firstn 8 (decoded_function_parameters decoded))) inputs bias bias_view output output_view batch_id pixel_id
    batch (Z.of_nat pixel) spread Documented ltac:(lia) PixelBound Executed Allowed (Entered _ _ Output) Width Offset Stride
    Constants FloatConstants FinalViews Count (l49_caller_gather_view _ _ _ _ _ Inherited Bias) B P Accepted Valid Spread Scope)
    as [_ [Writes _]].
  destruct (Writes channel Channel) as [rest Store].
  rewrite Row in Store.
  split;[exact ResultFrame|]. split.
  - assert (Index:index=Z.of_nat (l49_output_address l49_pinned_size 64 batch channel pixel)).
    { unfold index,l49_store_index,l49_output_address. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_add,Nat2Z.inj_mul. reflexivity. }
    rewrite Index. apply (l49_tail_active_word_published cfg native_cells batches value
      (l49_tail_log batches value) batch channel pixel);try assumption.
    + exact (proj2 Batch).
    + exact (proj1 Batch).
    + apply l49_tail_log_publication.
  - exists root,steps,pixel_fuel,entered,before,remaining,final,after,rest. now split;[|split;[|split]].
Qed.
