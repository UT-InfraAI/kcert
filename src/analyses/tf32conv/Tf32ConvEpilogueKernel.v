(** The complete generalized TF32 convolution source kernel with a general epilogue: every output
    event writes the epilogue's word of the declared sequential TF32 chain of its row and
    position, computed from the caller's initial words, and nothing else changes. Adapted from
    Tf32ConvKernel.v through the projection's facts, as
    analyses/tf32phase/Tf32PhaseEpilogueKernel.v adapts the phase kernel. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref MemoryEquivalence FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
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
 Tf32SourcePrefix Tf32SourceEvent Tf32SourceKernel.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow
 Tf32ConvBody Tf32ConvEvent Tf32ConvRecipe Tf32ConvKernel Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable epilogue:list structured_instruction.
Hypothesis Facts:tge_source_facts syntax ids s epilogue.
Lemma FactsP:tg_source_facts (tge_projection syntax ids) ids s.
Proof. exact (tgef_conv _ _ _ _ Facts). Qed.
Lemma NoBias:tg_bias s=false.
Proof. exact (tgef_no_bias _ _ _ _ Facts). Qed.
(** The projection's facts at the source's own identities (the projection shares every field but the tail). *)
Lemma F_root:tc_root_constantsb (wf_root syntax)=true.
Proof. exact (tgf_root _ _ _ FactsP). Qed.
Lemma F_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true.
Proof. exact (tgf_zero _ _ _ FactsP). Qed.
Lemma F_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true.
Proof. exact (tgf_one _ _ _ FactsP). Qed.
Lemma F_oc:tc_constant_is (wf_root syntax) (tid_oc (tgi_base ids)) Index (Z.of_nat (tg_out_channels s))=true.
Proof. exact (tgf_oc _ _ _ FactsP). Qed.
Lemma F_bstride:tc_constant_is (wf_root syntax) (tid_bstride (tgi_base ids)) Index (Z.of_nat (tg_in_channels s*tg_plane s))=true.
Proof. exact (tgf_bstride _ _ _ FactsP). Qed.
Lemma F_lout:tc_constant_is (wf_root syntax) (tid_lout (tgi_base ids)) Index (Z.of_nat (tg_out_plane s))=true.
Proof. exact (tgf_lout _ _ _ FactsP). Qed.
Lemma F_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tg_out_plane s))=true.
Proof. exact (tgf_columns _ _ _ FactsP). Qed.
Lemma F_terms:tc_constant_is (wf_root syntax) (tid_terms (tgi_base ids)) Index (Z.of_nat (tg_terms s))=true.
Proof. exact (tgf_terms _ _ _ FactsP). Qed.
Lemma F_mag:tc_constant_is (wf_root syntax) (tid_mag (tgi_base ids)) (Integer W32) 2147483647=true.
Proof. exact (tgf_mag _ _ _ FactsP). Qed.
Lemma F_inf:tc_constant_is (wf_root syntax) (tid_inf (tgi_base ids)) (Integer W32) 2139095040=true.
Proof. exact (tgf_inf _ _ _ FactsP). Qed.
Lemma F_half:tc_constant_is (wf_root syntax) (tid_half (tgi_base ids)) (Integer W32) 4096=true.
Proof. exact (tgf_half _ _ _ FactsP). Qed.
Lemma F_keep:tc_constant_is (wf_root syntax) (tid_keep (tgi_base ids)) (Integer W32) 4294959104=true.
Proof. exact (tgf_keep _ _ _ FactsP). Qed.
Lemma F_nan:tc_constant_is (wf_root syntax) (tid_nan (tgi_base ids)) (Integer W32) 2143289344=true.
Proof. exact (tgf_nan _ _ _ FactsP). Qed.
Lemma F_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true.
Proof. exact (tgf_initial _ _ _ FactsP). Qed.
Lemma F_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (tg_row_base ids).
Proof. exact (tgf_row _ _ _ FactsP). Qed.
Lemma F_shape:tg_shape_validb s=true.
Proof. exact (tgf_shape _ _ _ FactsP). Qed.
Lemma F_row_terms:tc_constant_is (wf_root syntax) (tid_terms (tg_row_base ids)) Index
  (Z.of_nat (if tg_weight_flipped s then tg_taps s else tg_terms s))=true.
Proof. exact (tg_row_terms_constant _ _ _ FactsP). Qed.
Hypothesis InputView:subgroup_caller_fp32_viewb parameters (tid_input (tgi_base ids))=true.
Hypothesis WeightView:subgroup_caller_fp32_viewb parameters (tid_weight (tgi_base ids))=true.
Hypothesis OutputView:subgroup_caller_fp32_viewb parameters (wf_view syntax)=true.
(** The views read by the source's fold: input and weight (the projection is bias-free). *)
Let tge_read_ids := tg_read_views ids.
Hypothesis ReadViews:subgroup_parameter_read_views_checkb parameters out_position tge_read_ids=true.
Hypothesis OutputAt:exists ty,nth_error parameters out_position=Some (wf_view syntax,ty).
Hypothesis TailViews:forallb (subgroup_caller_fp32_viewb parameters) (ep_tail_views epilogue)=true.
Hypothesis TailRead:subgroup_parameter_read_views_checkb parameters out_position (ep_tail_views epilogue)=true.
Let oc:=Z.of_nat (tg_out_channels s).
Let lout:=Z.of_nat (tg_out_plane s).
Let bstride:=Z.of_nat (tg_in_channels s*tg_plane s).
Let terms:=Z.of_nat (tg_terms s).
Let plane:=Z.of_nat (tg_plane s).
(** The weight row stride of a channel: [K], or [TAPS] with the flipped layout. *)
Let wterms:=Z.of_nat (if tg_weight_flipped s then tg_taps s else tg_terms s).

(** The source word of output element [idx = r*OP + j]: the epilogue's word of the chain (the
    bias-free convolution's source word). *)
Definition tge_source_word load snapshot xview wview (idx:nat) : Z :=
  let r:=Z.of_nat idx/lout in let j:=Z.of_nat idx mod lout in
  ep_word (config_hardware cfg) (wf_root syntax) epilogue (tge_dot syntax) (tge_fixed_values syntax ids r j (r mod oc)) idx load
    (tg_source_word ids s cfg context snapshot xview wview xview idx).
Definition tge_source_payload load snapshot xview wview (idx:nat) :=
  encode_integer (config_byte_order cfg) Store32 (tge_source_word load snapshot xview wview idx).

(** Size bound: every index the source computes stays below [2^62]. *)
Definition tge_source_sizes rows :=
  rows*bstride+oc*terms+rows*lout+terms*plane+plane+terms+lout<4611686018427387904.

Theorem tge_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> tge_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (wf_event_write (view_allocation output_view) lout
    (tge_source_payload (tge_event_load cfg context env snapshot) snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros env root snapshot schema values entries output_view xview wview rows events memory final Contract Noalias Parameters
    Output Context Hx Hw Root Chain.
  pose proof FactsP as FP.
  assert (RootKept:tc_keeps env root) by exact (tc_pure_keeps _ _ _ _ Root).
  assert (RootParameters:parameter_environment parameters values root)
    by (eapply parameter_environment_preserved;[intros id value Known;exact (RootKept _ _ Known)|exact Parameters]).
  pose proof (tg_shape_validb_facts _ F_shape) as Shape.
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ F_root Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context F_root Root _ _ _ Member Binding). }
  assert (Small:forall value,0<=value<9223372036854775808 -> make_bits Index64 Index value=Bits Index value).
  { intros value Range;unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
    change (scalar_modulus Index64 Index) with 18446744073709551616;lia. }
  assert (ConstantI:forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    root id=Some (ScalarBinding (Bits Index v))) by (intros id v C V;rewrite (Constant _ _ _ C),Small by exact V;reflexivity).
  assert (Word:forall value,0<=value<4294967296 -> make_bits Index64 (Integer W32) value=Bits (Integer W32) value)
    by (intros;apply tc_make_word_small;assumption).
  pose proof (tg_terms_positive s Shape) as TermsPos;pose proof (tg_out_plane_positive s Shape) as LoutPos.
  pose proof (tg_plane_positive s Shape) as PlanePos;pose proof (tgs_oc _ Shape) as OcRange.
  assert (Lout0:0<lout) by (unfold lout;lia).
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (Terms0:0<=terms) by (unfold terms;lia).
  assert (Terms1:1<=terms) by (unfold terms;lia).
  assert (Bs0:0<=bstride) by (unfold bstride;lia).
  assert (BsTerms:bstride<=terms*plane).
  { unfold bstride,terms,plane,tg_terms;rewrite <-Nat2Z.inj_mul;apply Nat2Z.inj_le.
    pose proof (tg_taps_positive s Shape);nia. }
  assert (RZero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ F_zero);reflexivity).
  assert (ROne:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ F_one);reflexivity).
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold tge_source_sizes in Sizes.
    assert (TP0:0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (BsBound:bstride<=rows*bstride) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows bstride ltac:(lia) ltac:(lia));lia).
    assert (LoutBound:lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r 1 rows lout ltac:(lia) ltac:(lia));lia).
    assert (OcBound:oc<=oc*terms) by (pose proof (Z.mul_le_mono_nonneg_l 1 terms oc ltac:(lia) ltac:(lia));lia).
    assert (RowsBound:rows<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_l 1 lout rows ltac:(lia) ltac:(lia));lia).
    assert (PlaneTerms:plane<=terms*plane) by (pose proof (Z.mul_le_mono_nonneg_r 1 terms plane ltac:(lia) ltac:(unfold plane;lia));lia).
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
    assert (Hoc:entered (tid_oc (tgi_base ids))=Some (ScalarBinding (Bits Index oc)))
      by (apply KE;rewrite (Constant _ _ _ F_oc),Small by lia;reflexivity).
    destruct (tg_wterms_range s Shape) as [WT WT4];fold wterms terms in WT,WT4;unfold tg_term_limit in WT4.
    assert (Hwterms:entered (tid_terms (tg_row_base ids))=Some (ScalarBinding (Bits Index wterms))).
    { apply KE;rewrite (Constant _ _ _ F_row_terms),Small;[reflexivity|].
      fold wterms;split;[apply WT|apply (Z.le_lt_trans _ _ _ (proj2 WT));apply (Z.le_lt_trans _ _ _ WT4);reflexivity]. }
    assert (OW:oc*wterms<=oc*terms) by (apply Z.mul_le_mono_nonneg_l;[apply Z.lt_le_incl,Oc0|apply WT]).
    assert (WRowSmall:row*bstride+oc*wterms+row*lout<scalar_half Index64 Index) by lia.
    destruct (tc_row_prefix syntax (tg_row_base ids) context entered rowenv row oc bstride wterms lout Context
      F_row Hrow
      Hoc (KE _ _ ltac:(rewrite (Constant _ _ _ F_bstride),Small by lia;reflexivity))
      Hwterms
      (KE _ _ ltac:(rewrite (Constant _ _ _ F_lout),Small by lia;reflexivity))
      ltac:(lia) Oc0 Bs0 (proj1 WT) Lout0 WRowSmall RowEnv) as [KR [Hbase [Hwbase Hobase]]].
    pose proof (tg_row_channel syntax (tg_row_base ids) context entered rowenv row oc Context
      F_row Hrow Hoc
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) Oc0 RowEnv) as Hchannel.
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
    assert (InputsApart:forall id view,In id tge_read_ids ->
      env id=Some (FloatingMemrefBinding Binary32 view) -> view_allocation view<>view_allocation output_view).
    { intros id view Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output ReadViews
        id _ view Member Known eq_refl). }
    assert (FrameX:wf_event_before event (view_allocation xview)=snapshot (view_allocation xview))
      by (apply Frame;apply (InputsApart _ _ (or_introl eq_refl) Hx)).
    assert (FrameW:wf_event_before event (view_allocation wview)=snapshot (view_allocation wview))
      by (apply Frame;apply (InputsApart _ _ (or_intror (or_introl eq_refl)) Hw)).
    destruct F_initial as [init [Init InitZero]].
    assert (HInit:root init=Some (FloatingBinding (FloatBits Binary32 0))).
    { exact (tc_root_prefix _ _ _ _ Context F_root Root _ init _ (tc_root_float_zero_member _ _ InitZero) eq_refl). }
    assert (WordConstants:tc_word_constants (tgi_base ids) parent).
    { constructor;apply Kept;[rewrite (Constant _ _ _ F_mag)|rewrite (Constant _ _ _ F_inf)|
        rewrite (Constant _ _ _ F_half)|rewrite (Constant _ _ _ F_keep)|
        rewrite (Constant _ _ _ F_nan)];rewrite Word by lia;reflexivity. }
    assert (Qb:0<=row/oc*bstride) by (apply Z.mul_nonneg_nonneg;[apply Z.div_pos;lia|lia]).
    assert (Mt:0<=row mod oc*wterms) by (apply Z.mul_nonneg_nonneg;[apply Z.mod_pos_bound;lia|lia]).
    assert (QB:row/oc*bstride<=rows*bstride).
    { apply Z.mul_le_mono_nonneg_r;[lia|].
      assert (row/oc<=row) by (apply Z.div_le_upper_bound;[lia|pose proof (Z.mul_le_mono_nonneg_r 1 oc row ltac:(lia) ltac:(lia));lia]);lia. }
    assert (MT:row mod oc*wterms<=oc*terms).
    { apply Z.mul_le_mono_nonneg;[apply (Z.mod_pos_bound row oc Oc0)|apply Z.lt_le_incl,(Z.mod_pos_bound row oc Oc0)|apply WT|apply WT]. }
    assert (OCT:Z.of_nat (tg_out_channels s*tg_terms s)=oc*terms) by (unfold oc,terms;apply Nat2Z.inj_mul).
    assert (OB:row*lout+column<rows*lout).
    { assert (row*lout+lout<=rows*lout) by (pose proof (Z.mul_le_mono_nonneg_r (row+1) rows lout ltac:(lia) ltac:(lia));lia);lia. }
    assert (Mc:0<=row mod oc) by (apply Z.mod_pos_bound;lia).
    (* the row, the channel, the root literals and the epilogue's views *)
    assert (Hr:parent (wf_row syntax)=Some (ScalarBinding (Bits Index row))) by exact (KC _ _ (KR _ _ Hrow)).
    assert (Hch:parent (tid_channel (tgi_base ids))=Some (ScalarBinding (Bits Index (row mod oc)))) by exact (KC _ _ Hchannel).
    assert (LiteralsBound:ep_root_literals_bound (wf_root syntax) parent).
    { intros id L;destruct (ep_root_environment_member _ _ L) as [instruction [b [Member [Binding EnvB]]]].
      exists b;split;[apply Kept;exact (tc_root_prefix _ _ _ _ Context F_root Root _ _ _ Member Binding)|exact EnvB]. }
    assert (TailBound:forall view,In view (ep_tail_views epilogue) ->
      exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor)).
    { intros view Member;pose proof TailViews as All;rewrite forallb_forall in All.
      destruct (subgroup_caller_fp32_view _ _ _ _ _ _ _ _ Contract Parameters (All view Member)) as [descriptor [Known _]].
      exists descriptor;exact Known. }
    assert (TailApart:forall view descriptor,In view (ep_tail_views epilogue) ->
      env view=Some (FloatingMemrefBinding Binary32 descriptor) -> view_allocation descriptor<>view_allocation output_view).
    { intros view descriptor Member Known.
      exact (subgroup_parameter_read_view_separated _ _ _ _ _ _ _ _ _ _ _ Contract Noalias Parameters Output TailRead
        view _ descriptor Member Known eq_refl). }
    destruct (tge_event_store syntax ids s epilogue cfg context Facts Context parent (wf_event_fuel event)
      (wf_event_before event) (wf_event_after event) (row/oc*bstride) (row mod oc*wterms) (row*lout) row column (row mod oc)
      xview wview output_view
      (fun id v C V=>Kept _ _ (ConstantI id v C V)) WordConstants (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ F_terms),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj Hr Hch
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView Width Offset Strides
      LiteralsBound
      ltac:(intros view M;destruct (TailBound view M) as [descriptor Known];exists descriptor;exact (Kept _ _ (RootKept _ _ Known)))
      Qb Mt RL0 ltac:(unfold lout in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;pose proof (Z.mod_pos_bound row oc Oc0);pose proof (Z.mod_le row oc ltac:(lia) Oc0);lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bstride in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold plane in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Execute) as [allocation [Present Written]].
    assert (Write:wf_event_write (view_allocation output_view) lout
      (tge_source_payload (tge_event_load cfg context env snapshot) snapshot xview wview) event).
    { exists allocation;split;[exact Present|rewrite Written].
      unfold wf_event_output;fold row column.
      rewrite Z2Nat.id by lia.
      remember (tg_event_chain ids s cfg context (wf_event_before event) xview wview
        (row/oc*bstride) (row mod oc*wterms) column) as W eqn:EW.
      f_equal;f_equal.
      unfold tge_source_payload,tge_source_word;rewrite Z2Nat.id by lia.
      replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
      replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
      assert (SameWord:W=tg_source_word ids s cfg context snapshot xview wview xview (Z.to_nat (row*lout+column))).
      { rewrite EW;unfold tg_source_word,tg_event_word;rewrite NoBias,Z2Nat.id by lia.
        fold lout oc bstride wterms.
        replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
        replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
        unfold tg_event_chain;apply tc_zfold_ext;intros t a;unfold tg_event_step.
        rewrite (tc_load_word_frame _ _ _ _ wview _ FrameW),(tc_load_word_frame _ _ _ _ xview _ FrameX);reflexivity. }
      rewrite <-SameWord.
      f_equal;apply ep_word_load_ext;intros view m Member.
      destruct (TailBound view Member) as [descriptor Known].
      unfold tge_event_load;rewrite (Kept _ _ (RootKept _ _ Known)),Known.
      rewrite (tc_load_word_frame _ _ _ _ descriptor _ (Frame _ (TailApart _ _ Member Known)));reflexivity. }
    assert (NextFrame:subgroup_unchanged_inputs (view_allocation output_view) (wf_event_after event) snapshot).
    { intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its declared source word. *)
Theorem tge_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> tge_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel syntax) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (warp_fold_reference_cells (tge_source_payload (tge_event_load cfg context env (listed_memory entries)) (listed_memory entries)
      xview wview) (seq 0 (Z.to_nat (rows*lout)))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Sizes Run.
  pose proof FactsP as FP.
  unfold wf_kernel in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context (tc_root_constants_pure _ F_root) Run)
    as [remaining [root [Root Tail]]].
  assert (Constant:forall id ty value,tc_constant_is (wf_root syntax) id ty value=true ->
    root id=Some (ScalarBinding (make_bits Index64 ty value))).
  { intros id ty value Is;unfold tc_constant_is in Is.
    destruct (tc_root_constant (wf_root syntax) id ty) as [found|] eqn:Found;[|discriminate].
    apply Z.eqb_eq in Is;subst found.
    destruct (tc_root_constant_member _ _ _ _ F_root Found) as [instruction [Member Binding]].
    exact (tc_root_prefix _ _ _ _ Context F_root Root _ _ _ Member Binding). }
  pose proof (tg_shape_validb_facts _ F_shape) as Shape.
  pose proof (tg_out_plane_positive s Shape) as LoutPos.
  assert (Lout0:0<lout) by (unfold lout;lia).
  unfold tge_source_sizes in Sizes.
  assert (LoutSmall:lout<4611686018427387904).
  { assert (0<=terms*plane) by (apply Z.mul_nonneg_nonneg;unfold terms,plane;lia).
    assert (0<=rows*bstride) by (apply Z.mul_nonneg_nonneg;unfold bstride;lia).
    assert (0<=oc*terms) by (apply Z.mul_nonneg_nonneg;unfold oc,terms;lia).
    assert (0<=rows*lout) by (apply Z.mul_nonneg_nonneg;lia).
    unfold plane,terms in *;lia. }
  assert (Zero:root (wf_zero syntax)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Constant _ _ _ F_zero);reflexivity).
  assert (One:root (wf_one syntax)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Constant _ _ _ F_one);reflexivity).
  assert (Columns:root (wf_columns syntax)=Some (ScalarBinding (Bits Index lout))).
  { rewrite (Constant _ _ _ F_columns);unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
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
    rewrite <-Erase,F_row;reflexivity. }
  destruct (wf_kernel_tail_events syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (tge_source_event_writes env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative
    ltac:(unfold tge_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity)) as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply wf_source_complete_bytes;[exact Chain|exact Writes|exact Present| |intros;apply encode_integer_length].
  rewrite Coverage,Z2Nat.inj_mul by lia;apply Permutation_refl.
Qed.
End Kernel.
