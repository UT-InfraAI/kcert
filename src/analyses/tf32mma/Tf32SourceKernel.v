(** The complete TF32 source kernel: every output event writes the declared
    sequential TF32 chain of its row and position, computed from the caller's
    initial input and weight words, and nothing else changes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.readonly Require Import ReadonlyAllocationLocalTransport.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.correspondence Require Import OriginalInputOutputEvents.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory SubgroupCallerViews SubgroupContractInputs
 SubgroupInputPositions.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldSourceEvents WarpFoldWrites WarpFoldLaunch WarpFoldKernelBytes.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceFacts
 Tf32SourcePrefix Tf32SourceEvent Tf32MmaOutput.
Import ListNotations.
Open Scope Z_scope.

Lemma tc_load_word_frame : forall cfg context first second view index,
  first (view_allocation view)=second (view_allocation view) ->
  tc_load_word cfg context first view index=tc_load_word cfg context second view index.
Proof.
  intros cfg context first second view index Same;unfold tc_load_word.
  rewrite (runtime_load_one_allocation _ _ _ first second);[reflexivity|].
  intros actual Layout;cbn in Layout;injection Layout as <-.
  unfold one_allocation_agreement;rewrite Same;destruct (second (view_allocation view));[apply allocation_equiv_refl|exact I].
Qed.
Lemma tc_zfold_ext : forall f g iv count acc,(forall t a,f t a=g t a) -> tc_zfold f iv count acc=tc_zfold g iv count acc.
Proof. intros f g iv count;revert iv;induction count;intros iv acc Same;cbn;[reflexivity|rewrite Same;apply IHcount,Same]. Qed.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:tc_ids.
Variable s:tc_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tc_source_facts syntax ids s.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input ids)=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (tid_weight ids)=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position [tid_input ids;tid_weight ids]=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Let oc:=Z.of_nat (tc_out_channels s).
Let lout:=Z.of_nat (tc_out_length s).
Let bstride:=Z.of_nat (tc_in_channels s*tc_length s).
Let terms:=Z.of_nat (tc_terms s).

(** The source word of output element [idx = r*LOUT + j]. *)
Definition tc_source_word snapshot xview wview (idx:nat) : Z :=
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  tc_event_word s cfg context snapshot xview wview (r/oc*bstride) (r mod oc*terms) j.
Definition tc_source_payload snapshot xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tc_source_word snapshot xview wview idx).

(** Size bound: every index the source computes stays below [2^62]. *)
Definition tc_source_sizes rows :=
  rows*bstride+oc*terms+rows*lout+terms*Z.of_nat (tc_length s)+Z.of_nat (tc_length s)+terms<4611686018427387904.

Theorem tc_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) -> env (tid_weight ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> tc_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout (tc_source_payload snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview wview rows events memory final Contract Noalias Parameters Output
    Context Hx Hw Root Chain.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (tc_shape_validb_facts _ (tsf_shape _ _ _ Facts)) as Shape.
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (tsf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (tsf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<4611686018427387904 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (Word:forall value,0<=value<4294967296 -> make_bits Index64 (Integer W32) value=Bits (Integer W32) value)
    by (intros;apply tc_make_word_small;assumption).
  pose proof (tcs_kernel _ Shape) as KwRange;pose proof (tcs_length _ Shape) as LenRange;pose proof (tcs_terms _ Shape) as TermsRange.
  pose proof (tcs_oc16 _ Shape) as OcRange;pose proof (tcs_warps _ Shape) as WarpsRange.
  assert (Lout0:0<lout) by (unfold lout,tc_out_length;lia).
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (Terms0:0<=terms) by (unfold terms;lia).
  assert (Terms1:1<=terms) by (unfold terms,tc_terms;pose proof (tcs_ic8 _ Shape);pose proof (tcs_blocks _ Shape);nia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia).
  (* Root facts used by every event. *)
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (tsf_zero _ _ _ Facts));reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (tsf_one _ _ _ Facts));reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold tc_source_sizes in Sizes.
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
    destruct (tc_row_prefix syntax ids context entered rowenv row oc bstride terms lout Context (tsf_row _ _ _ Facts) Hrow
      (KE _ _ ltac:(rewrite (Constant _ _ _ (tsf_oc _ _ _ Facts)),Small by lia;reflexivity)) (KE _ _ ltac:(rewrite (Constant _ _ _ (tsf_bstride _ _ _ Facts)),Small by lia;
        reflexivity)) (KE _ _ ltac:(rewrite (Constant _ _ _ (tsf_terms _ _ _ Facts)),Small by lia;reflexivity))
      (KE _ _ ltac:(rewrite (Constant _ _ _ (tsf_lout _ _ _ Facts)),Small by lia;reflexivity))
      ltac:(lia) Oc0 Bs0 Terms0 Lout0 RowSmall RowEnv) as [KR [Hbase [Hwbase Hobase]]].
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
      destruct (ParentParameters _ _ _ At) as [binding [Value Known]].
      rewrite ParentView in Known;injection Known as <-.
      unfold argument_view in Output;rewrite Value in Output;injection Output as Same;exact Same. }
    subst actual.
    (* the source loads only read inputs separated from the output *)
    assert (InputsApart:forall id view,In id [tid_input ids;tid_weight ids] -> env id=Some (FloatingMemrefBinding Binary32 view) ->
      view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    destruct (tsf_initial _ _ _ Facts) as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context (tsf_root _ _ _ Facts) Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    assert (WordConstants:tc_word_constants ids parent).
    { constructor;apply Kept;[rewrite (Constant _ _ _ (tsf_mag _ _ _ Facts))|rewrite (Constant _ _ _ (tsf_inf _ _ _ Facts))|
        rewrite (Constant _ _ _ (tsf_half _ _ _ Facts))|rewrite (Constant _ _ _ (tsf_keep _ _ _ Facts))|
        rewrite (Constant _ _ _ (tsf_nan _ _ _ Facts))];rewrite Word by lia;reflexivity. }
    assert (Qb:0<=row/oc*bstride) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]).
    assert (Mt:0<=row mod oc*terms) by (apply Z.mul_nonneg_nonneg;[apply Z.mod_pos_bound;lia|lia]).
    assert (QB:row/oc*bstride<=rows*bstride).
    { apply Z.mul_le_mono_nonneg_r;[lia|].
      assert (row/oc<=row) by (apply Z.div_le_upper_bound;[lia|pose proof (Z.mul_le_mono_nonneg_r 1 oc row ltac:(lia) ltac:(lia));lia]);lia. }
    assert (MT:row mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;[lia|pose proof (Z.mod_pos_bound row oc Oc0);lia]).
    assert (OB:row*lout+column<rows*lout).
    { assert (row*lout+lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia));lia);lia. }
    destruct (tc_event_store syntax ids s cfg context Facts Context parent (wf_event_fuel event) (wf_event_before event)
      (wf_event_after event) (row/oc*bstride) (row mod oc*terms) (row*lout) column xview wview output_view WordConstants
      (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (tsf_terms _ _ _ Facts)),Small by lia;reflexivity))
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (tsf_kw _ _ _ Facts)),Small by lia;reflexivity))
      (Kept _ _ ltac:(rewrite (Constant _ _ _ (tsf_len _ _ _ Facts)),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView Width Offset Strides
      Qb Mt RL0 ltac:(lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout (tc_source_payload snapshot xview wview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      f_equal;f_equal.
      unfold tc_source_payload,tc_source_word;rewrite Z2Nat.id by lia.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      f_equal;unfold tc_event_word;apply tc_zfold_ext;intros t a;unfold tc_event_step.
      rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW),(tc_load_word_frame _ _ _ _ xview _ FrameX);reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

Lemma tc_root_constants_pure : forall root,tc_root_constantsb root=true -> forallb pure_prefix_instruction root=true.
Proof.
  induction root as [|head rest IH];intros Constants;[reflexivity|].
  cbn [tc_root_constantsb forallb] in Constants|-*;apply Bool.andb_true_iff in Constants as [Head Rest].
  rewrite (IH Rest);destruct head;cbn in Head|-*;try discriminate;first [reflexivity|pure_prefix_floating].
Qed.

(** The complete source run: the caller memory with every output element
    [idx < rows*LOUT] replaced by its declared source word. *)
Theorem tc_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input ids)=Some (FloatingMemrefBinding Binary32 xview) -> env (tid_weight ids)=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> tc_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (tc_source_payload (listed_memory entries) xview wview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Sizes Run.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ (tsf_root _ _ _ Facts)) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ (tsf_root _ _ _ Facts) Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context (tsf_root _ _ _ Facts) Root _ _ _ Member Binding). }
  pose proof (tc_shape_validb_facts _ (tsf_shape _ _ _ Facts)) as Shape.
  pose proof (tcs_length _ Shape) as LenRange.
  assert (Lout0:0<lout) by (unfold lout,tc_out_length;lia).
  unfold tc_source_sizes in Sizes.
  assert (LoutSmall:lout<4611686018427387904).
  { assert (lout<=Z.of_nat (tc_length s)) by (unfold lout,tc_out_length;pose proof (tcs_kernel _ Shape);lia).
    assert (0<=terms*Z.of_nat (tc_length s)) by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;lia).
    assert (0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia);lia. }
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ (tsf_zero _ _ _ Facts));reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ (tsf_one _ _ _ Facts));reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant _ _ _ (tsf_columns _ _ _ Facts));unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;fold lout;lia. }
  assert (RootRows:root (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)))
    by (eapply pure_prefix_preserves_existing;[exact Root|exact Rows]).
  assert (RowsRange:0<=rows<scalar_half Index64 Index).
  { change (scalar_half Index64 Index) with 9223372036854775808.
    pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia. }
  assert (ColumnsHalf:0<=lout<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  assert (RowPure:forallb pure_prefix_instruction (wf_row_prefix syntax)=true).
  { assert (Erase:forall l,forallb pure_prefix_instruction (map tc_erase l)=forallb pure_prefix_instruction l).
    { induction l as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,(tsf_row _ _ _ Facts);reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (tc_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold tc_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.
