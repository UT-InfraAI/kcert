(** The complete strict convolution source kernel with its checked scalar epilogue (#1700): every
    output event writes the epilogue's word of the declared sequential FP32 chain of its row and
    position and of the bias word of its channel [row mod OC], computed from the caller's initial
    words, and nothing else changes. Adapted from ConvSourceKernel.v through the dot projection's
    facts and [ce_source_event_store]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupCallerViews SubgroupContractInputs
 SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses Require Import execution.IterationFootprints cache.ReadonlyCacheChecks execution.StructuredEquality integer.SubgroupNativeOrigin.
From Kcert.Spec.ir Require Import StaticTypes NormalizedDeclarations NormalizedStructured.
From Kcert.Analyses.warpfold Require Import WarpFoldNormalized.
From Kcert.Analyses.ordered_conv Require Import ConvRecipe.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceFacts
 Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseEpilogueEvent.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvSourceTemplate ConvSourceFacts ConvSourceIteration ConvSourceEvent
 ConvSourceKernel ConvEpilogueRecipe ConvEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:cs_ids.
Variable s:oc_shape.
Variable tail:ce_tail.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:cs_source_facts (ce_dot_projection syntax) ids s.
Hypothesis TailCode:map tc_erase (wf_tail syntax)=ce_tail_code syntax ids tail ++ [ce_index_instruction syntax ids].
Hypothesis Value:wf_value syntax=ce_tail_result tail.
Hypothesis Literals:ce_tail_literalsb syntax tail=true.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input (csi_base ids))=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (tid_weight (csi_base ids))=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [tid_input (csi_base ids);tid_weight (csi_base ids)]=true.
Hypothesis BiasRead:subgroup_parameter_read_views_checkb parameters out_position [ce_tail_bias tail]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let oc:=Z.of_nat (oc_out_channels s).
Let lout:=Z.of_nat (oc_out_plane s).
Let bstride:=Z.of_nat (oc_in_channels s*oc_plane s).
Let terms:=Z.of_nat (oc_terms s).
Let plane:=Z.of_nat (oc_plane s).

(** The source word of output element [idx = r*OP + j]: the epilogue of the dot word and of the
    bias word of channel [r mod OC]. *)
Definition ce_source_word snapshot xview wview bview (idx:nat) : Z :=
  ce_kind_word (ce_tail_kind tail) (cs_source_word ids s cfg context snapshot xview wview idx)
    (tc_load_word cfg context snapshot bview (Z.of_nat idx/lout mod oc)).
Definition ce_source_payload snapshot xview wview bview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (ce_source_word snapshot xview wview bview idx).

Theorem ce_source_event_writes : forall env root snapshot schema values entries output_view xview wview bview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (ce_tail_bias tail)=Some (FloatingMemrefBinding Binary32 bview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> cs_source_sizes s rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout (ce_source_payload snapshot xview wview bview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview wview bview rows events memory final Contract Noalias Parameters Output
    Context Hx Hw Hb Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as Shape.
  assert (RootConstants:tc_root_constantsb (wf_root syntax)=true) by exact (csf_root _ _ _ Facts).
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ RootConstants Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context RootConstants Root _ _ _ Member Binding). }
  assert (RootLiterals:ce_tail_bindings tail root)
    by exact (ce_checked_tail_bindings context syntax tail env root Context RootConstants Literals Root).
  assert (Small:forall value,0<=value<4611686018427387904 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  pose proof (oc_terms_positive s Shape) as TermsPos;pose proof (oc_out_plane_positive s Shape) as LoutPos.
  pose proof (oc_plane_positive s Shape) as PlanePos;pose proof (ocs_oc _ Shape) as OcRange.
  assert (Lout0:0<lout) by (unfold lout;lia).
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (Terms0:0<=terms) by (unfold terms;lia).
  assert (Terms1:1<=terms) by (unfold terms;lia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia).
  assert (BsTerms:bstride<=terms*plane).
  { unfold bstride,terms,plane,oc_terms;rewrite <-Nat2Z.inj_mul;apply Nat2Z.inj_le.
    pose proof (oc_taps_positive s Shape);nia. }
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant (wf_zero syntax) _ _ (csf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant (wf_one syntax) _ _ (csf_one _ _ _ Facts));reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold cs_source_sizes in Sizes;fold oc lout bstride terms plane in Sizes.
    assert (TP0:0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (BsBound:bstride<=rows*bstride) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows bstride ltac:(lia) ltac:(lia));lia).
    assert (LoutBound:lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows lout ltac:(lia) ltac:(lia));lia).
    assert (OcBound:oc<=oc*terms) by (pose proof (Z.mul_le_mono_nonneg_l 1 terms oc ltac:(lia) ltac:(lia));lia).
    assert (RowsBound:rows<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia).
    assert (RL0:0<=row*lout) by (apply Z.mul_nonneg_nonneg;lia).
    assert (RowSmall:row*bstride+oc*terms+row*lout<scalar_half Index64 Index).
    { change (scalar_half Index64 Index) with 9223372036854775808.
      assert (row*bstride<=rows*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
      assert (row*lout<=rows*lout) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
    destruct (bind_fresh root (wf_row syntax) (ScalarBinding (make_bits Index64 Index row))) as [entered| | | |] eqn:Entered;
      cbn [bind_execution] in Capture;try discriminate.
    destruct (eval_pure_prefix Index64 context (wf_row_prefix syntax) entered) as [rowenv| | | |] eqn:RowEnv;
      cbn [bind_execution] in Capture;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ Entered) as KE.
    assert (Hrow:entered (wf_row syntax)=Some (ScalarBinding (Bits Index row))).
    { rewrite (bind_fresh_lookup _ _ _ _ Entered),Small by lia;reflexivity. }
    destruct (tc_row_prefix_channel syntax (csi_base ids) context entered rowenv row oc bstride terms lout Context (csf_row _ _ _ Facts) Hrow
      (KE _ _ ltac:(rewrite (Constant _ _ _ (csf_oc _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (csf_bstride _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (csf_terms _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (csf_lout _ _ _ Facts)),Small by lia;reflexivity))
      ltac:(lia) Oc0 Bs0 Terms0 Lout0 RowSmall RowEnv) as [KR [Hbase [Hwbase [Hobase Hchannel]]]].
    pose proof (tc_keeps_fresh _ _ _ _ Capture) as KC.
    set (parent:=wf_event_env event) in *.
    assert (Kept:tc_keeps root parent) by (intros id value Known;apply KC,KR,KE,Known).
    assert (Hj:parent (wf_column syntax)=Some (ScalarBinding (Bits Index column))).
    { rewrite (bind_fresh_lookup _ _ _ _ Capture),Small by lia;reflexivity. }
    assert (ParentParameters:parameter_environment parameters values parent)
      by (eapply parameter_environment_preserved;[intros id value Known;exact (Kept _ _ Known)|exact RootParameters]).
    destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract ParentParameters OutputView)
      as [actual [ParentView [Width [Offset Strides]]]].
    assert (SameOutput:actual=output_view).
    { destruct OutputAt as [ty At].
      destruct (ParentParameters _ _ _ At) as [binding [Value' Known]].
      rewrite ParentView in Known;injection Known as <-.
      unfold argument_view in Output;rewrite Value' in Output;injection Output as Same;exact Same. }
    subst actual.
    assert (InputsApart:forall id view,In id [tid_input (csi_base ids);tid_weight (csi_base ids)] ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (BiasApart:view_allocation bview<>view_allocation output_view).
    { exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output BiasRead
        _ _ bview (or_introl eq_refl) Hb eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    assert (FrameB:wf_event_before event (view_allocation bview)=snapshot (view_allocation bview))
      by (apply Frame;exact BiasApart).
    destruct (csf_initial _ _ _ Facts) as [init [Init InitZero]].
    change (wf_initial (ce_dot_projection syntax)) with (wf_initial syntax) in Init.
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context RootConstants Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    assert (Window:cs_window_env ids s parent).
    { apply (cs_window_env_keep ids s root);[|exact Kept].
      apply (cs_root_window (ce_dot_projection syntax) ids s Facts);[exact Constant| |];unfold plane,terms in *;lia. }
    assert (Qb:0<=row/oc*bstride) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]).
    assert (Mt:0<=row mod oc*terms) by (apply Z.mul_nonneg_nonneg;[apply Z.mod_pos_bound;lia|lia]).
    assert (QB:row/oc*bstride<=rows*bstride).
    { apply Z.mul_le_mono_nonneg_r;[lia|].
      assert (row/oc<=row) by (apply Z.div_le_upper_bound;[lia|pose proof (Z.mul_le_mono_nonneg_r 1 oc row ltac:(lia) ltac:(lia));lia]);lia. }
    assert (MT:row mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;[lia|pose proof (Z.mod_pos_bound row oc Oc0);lia]).
    assert (OB:row*lout+column<rows*lout).
    { assert (row*lout+lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia));lia);lia. }
    destruct (ce_source_event_store cfg context syntax ids s tail parent (wf_event_fuel event) (wf_event_before event)
      (wf_event_after event) (row/oc*bstride) (row mod oc*terms) (row*lout) column (row mod oc) xview wview bview output_view
      Facts TailCode Value Context Window (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (csf_terms _ _ _ Facts)),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView (Kept _ _ (RootKept _ _ Hb)) (KC _ _ Hchannel)
      (ce_tail_bindings_kept _ _ _ Kept RootLiterals) Width Offset Strides
      Qb Mt RL0 ltac:(unfold lout in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bstride in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout (ce_source_payload snapshot xview wview bview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      f_equal;f_equal.
      unfold ce_source_payload,ce_source_word,cs_source_word;rewrite Z2Nat.id by lia.
      fold oc lout bstride terms.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      rewrite (tc_load_word_frame _ _ _ _ bview _ FrameB);f_equal;f_equal.
      unfold cs_event_word;apply tc_zfold_ext;intros t a;unfold cs_event_step.
      rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW),(tc_load_word_frame _ _ _ _ xview _ FrameX);reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its declared source word. *)
Theorem ce_source_kernel_bytes : forall env schema values entries output_view xview wview bview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (ce_tail_bias tail)=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> cs_source_sizes s rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (ce_source_payload (listed_memory entries) xview wview bview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview bview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Hb Rows RowsNonnegative Sizes Run.
  assert (RootConstants:tc_root_constantsb (wf_root syntax)=true) by exact (csf_root _ _ _ Facts).
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ RootConstants) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ RootConstants Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context RootConstants Root _ _ _ Member Binding). }
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as Shape.
  pose proof (oc_out_plane_positive s Shape) as LoutPos.
  assert (Lout0:0<lout) by (unfold lout;lia).
  unfold cs_source_sizes in Sizes;fold oc lout bstride terms plane in Sizes.
  assert (LoutSmall:lout<4611686018427387904).
  { assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;unfold oc,terms;lia).
    assert (lout<=Z.of_nat (oc_plane s)) by (unfold lout;apply Nat2Z.inj_le;exact (oc_out_plane_le_plane s Shape)).
    unfold plane,terms in *;lia. }
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant (wf_zero syntax) _ _ (csf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant (wf_one syntax) _ _ (csf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant (wf_columns syntax) _ _ (csf_columns _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold lout;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia)).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;unfold oc,terms;lia).
    assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    unfold plane,terms in *;lia. }
  assert (ColumnsHalf:0<=lout<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase.
    change (wf_row_prefix syntax) with (wf_row_prefix (ce_dot_projection syntax)).
    rewrite (csf_row _ _ _ Facts);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (ce_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview bview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Hb Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold cs_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.

(** The source word of each output is the epilogue of the machine's declared chain [oc_chain] over
    the caller's initial weight and input words and of the caller's bias word of its channel. *)
Theorem ce_source_word_value : forall syntax ids s tail cfg context memory xview wview bview idx,
  cs_source_facts (ce_dot_projection syntax) ids s ->
  let r:=(idx/oc_out_plane s)%nat in
  ce_source_word ids s tail cfg context memory xview wview bview idx=
  ce_kind_word (ce_tail_kind tail)
    (oc_chain s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview) r (idx mod oc_out_plane s))
    (tc_view_words cfg context memory bview (r mod oc_out_channels s)).
Proof.
  intros syntax ids s tail cfg context memory xview wview bview idx Facts r.
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as Shape.
  pose proof (oc_out_plane_positive s Shape) as Lp;pose proof (ocs_oc _ Shape) as Oc.
  unfold ce_source_word.
  rewrite (cs_source_word_value (ce_dot_projection syntax) ids s cfg context memory xview wview idx Facts).
  f_equal.
  unfold tc_view_words,r.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod;reflexivity.
Qed.

(** The checked epilogue recipe, with the positions of its five operands. *)
Theorem ce_check_source_positions : forall parameters schema body recipe,
  ce_check_source parameters schema body=Some recipe ->
  let syntax:=ces_syntax recipe in let ids:=ces_ids recipe in let tail:=ces_tail recipe in
  wf_describe body=Some syntax /\
  cs_source_checkb (ce_dot_projection syntax) ids (ces_shape recipe)=true /\
  map tc_erase (wf_tail syntax)=ce_tail_code syntax ids tail ++ [ce_index_instruction syntax ids] /\
  wf_value syntax=ce_tail_result tail /\
  ce_tail_literalsb syntax tail=true /\
  wf_parameter_position parameters (tid_input (csi_base ids))=Some (ces_input recipe) /\
  wf_parameter_position parameters (tid_weight (csi_base ids))=Some (ces_weight recipe) /\
  wf_parameter_position parameters (wf_view syntax)=Some (ces_output recipe) /\
  wf_parameter_position parameters (wf_rows syntax)=Some (ces_rows recipe) /\
  cs_views_checkb parameters (ce_dot_projection syntax) ids (ces_output recipe)=true /\
  subgroup_caller_fp32_viewb parameters (ce_tail_bias tail)=true /\
  subgroup_parameter_read_views_checkb parameters (ces_output recipe) [ce_tail_bias tail]=true /\
  native_argument_noaliasb (map snd parameters) schema (ces_output recipe)=true /\
  exists extent,find_iteration_view parameters (ce_tail_bias tail)=Some (ces_bias recipe,Store32,extent).
Proof.
  intros parameters schema body recipe Selected;unfold ce_check_source in Selected.
  destruct (wf_describe body) as [syntax|] eqn:Described;[|discriminate].
  set (dot:=ce_dot_projection syntax) in *;set (ids:=cs_propose dot) in *.
  destruct (cs_source_shape dot ids) as [shape|];[|discriminate].
  destruct (ce_propose_tail syntax) as [tail|];[|discriminate].
  destruct (wf_parameter_position parameters (tid_input (csi_base ids))) as [input|] eqn:Input;[|discriminate].
  destruct (wf_parameter_position parameters (tid_weight (csi_base ids))) as [weight|] eqn:Weight;[|discriminate].
  destruct (find_iteration_view parameters (ce_tail_bias tail)) as [[[bias width] extent]|] eqn:Bias;[|discriminate].
  destruct (wf_parameter_position parameters (wf_view syntax)) as [output|] eqn:Output;[|discriminate].
  destruct (wf_parameter_position parameters (wf_rows syntax)) as [rows|] eqn:Rows;[|discriminate].
  match type of Selected with (if ?check then _ else _)=_=>destruct check eqn:Checks;[|discriminate] end.
  injection Selected as <-;cbn.
  repeat rewrite Bool.andb_true_iff in Checks.
  destruct Checks as [[[[[[[[[Dot Tail] Value] Literals] Views] BiasView] ReadViews] NoAlias] Extent] Initialized].
  apply tc_instructions_equalb_spec in Tail;apply Nat.eqb_eq in Value.
  pose proof BiasView as BiasView'.
  unfold subgroup_caller_fp32_viewb in BiasView';rewrite Bias in BiasView'.
  apply Bool.andb_true_iff in BiasView' as [Width _];apply storage_eqb_spec in Width;subst width.
  repeat split;try assumption.
  exists extent;exact Bias.
Qed.
