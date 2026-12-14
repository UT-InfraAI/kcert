(** The complete phase-interleaved TF32 convolution source kernel (Tf32ConvInterleaveTemplate.v): every output
    event [(r, j)] writes, at the interleaved index [tgi_address r j], the epilogue's word of the declared sequential
    TF32 chain of its row and position, computed from the caller's initial words, and nothing else changes. Adapted
    from Tf32ConvEpilogueKernel.v: the fold and the epilogue are that kernel's, the store goes through the pure
    index map. *)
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
 Tf32ConvBody Tf32ConvEvent Tf32ConvRecipe Tf32ConvKernel Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent
 Tf32ConvEpilogueKernel Tf32ConvInterleaveTemplate Tf32ConvInterleaveIndex Tf32ConvInterleaveEvent Tf32ConvInterleaveCrop Tf32ConvInterleaveCropIndex.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

(** The output cells after the writes of [outputs] (latest first) at their interleaved addresses. *)
Definition tgi_write_cells addr bytes cells := match addr with
  | None => cells | Some a => write_bytes cells (4*a) bytes end.
Fixpoint tgi_reference_cells (payload:nat->list Z) (address:nat->option Z) outputs cells :=
  match outputs with
  | []=>cells
  | o::older=>tgi_write_cells (address o) (payload o) (tgi_reference_cells payload address older cells) end.
Definition tgi_event_write output columns (address:nat->option Z) (payload:nat->list Z) event :=
  let idx := wf_event_output columns event in
  match address idx with
  | None => wf_event_after event=wf_event_before event
  | Some a => exists allocation,wf_event_before event output=Some allocation /\
      wf_event_after event=subgroup_output_memory (wf_event_before event) output allocation
        (write_bytes (allocation_cells allocation) (4*a) (payload idx)) end.
Theorem tgi_chain_memory : forall column syntax cfg context before events final output columns address payload allocation,
  wf_chain_with column syntax cfg context before events final ->
  Forall (tgi_event_write output columns address payload) events -> before output=Some allocation ->
  exists last,final output=Some last /\ allocation_header last=allocation_header allocation /\
  (forall a,allocation_cells last a=
    tgi_reference_cells payload address (rev (map (wf_event_output columns) events)) (allocation_cells allocation) a) /\
  forall other,other<>output -> final other=before other.
Proof.
  intros column syntax cfg context before events final output columns address payload allocation Chain;revert allocation.
  assert (Append:forall first second cells,tgi_reference_cells payload address (first++second) cells=
    tgi_reference_cells payload address first (tgi_reference_cells payload address second cells)).
  { induction first;intros;cbn;[reflexivity|rewrite IHfirst;reflexivity]. }
  induction Chain as [memory|event following final Execute Chain IH];intros allocation Writes Present.
  - exists allocation;repeat split;try exact Present;reflexivity.
  - inversion Writes as [|? ? Write Following];subst. unfold tgi_event_write in Write.
    cbn [map rev]; rewrite Append. cbn [tgi_reference_cells].
    destruct (address (wf_event_output columns event)) as [a|];cbn [tgi_write_cells].
    + destruct Write as [original [Original Write]];rewrite Present in Original;injection Original as <-.
      assert (Middle:wf_event_after event output=Some (with_cells allocation
        (write_bytes (allocation_cells allocation) (4*a) (payload (wf_event_output columns event))))).
      { rewrite Write;apply replace_allocation_same. }
      destruct (IH _ Following Middle) as [last [Last [Header [Cells Frame]]]].
      exists last;split;[exact Last|split;[exact Header|split;[exact Cells|]]].
      intros other Different;rewrite (Frame other Different),Write;apply replace_allocation_other;exact Different.
    + rewrite <-Write in Present |- *. apply IH;assumption.
Qed.
Theorem tgi_source_complete_bytes : forall column syntax cfg context before events final output columns address payload allocation
  outputs,
  wf_chain_with column syntax cfg context before events final ->
  Forall (tgi_event_write output columns address payload) events -> before output=Some allocation ->
  map (wf_event_output columns) events=outputs ->
  byte_memory_equiv final (subgroup_output_memory before output allocation
    (tgi_reference_cells payload address (rev outputs) (allocation_cells allocation))).
Proof.
  intros column syntax cfg context before events final output columns address payload allocation outputs Chain Writes Present Outputs.
  destruct (tgi_chain_memory _ _ _ _ _ _ _ _ _ _ _ _ Chain Writes Present) as [last [Last [Header [Cells Frame]]]].
  rewrite Outputs in Cells.
  intros id;unfold subgroup_output_memory.
  destruct (Nat.eq_dec id output) as [->|Different].
  - rewrite Last,replace_allocation_same;split;[exact Header|].
    intros a;cbn [allocation_cells with_cells];rewrite Cells;reflexivity.
  - rewrite (Frame id Different),replace_allocation_other by exact Different.
    destruct (before id);[apply allocation_equiv_refl|exact I].
Qed.

(** The interleaved address of output element [idx = r*OP + j]. *)
Definition tgi_index_address s (l:tgi_layout) crop (idx:nat) : option Z :=
  let lout:=Z.of_nat (tg_out_plane s) in
  tgi_store_address crop (tgi_address (Z.of_nat (tg_out_channels s)) l (Z.of_nat idx/lout) (Z.of_nat idx mod lout)).

Definition tg_scatter_index s (address:Z->Z->option Z) (idx:nat) :=
  let op:=Z.of_nat (tg_out_plane s) in address (Z.of_nat idx/op) (Z.of_nat idx mod op).

Section ScatterKernel.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable epilogue:list structured_instruction.
Variable address:Z->Z->option Z.
Variable body:warp_fold_syntax->structured_region.
Variable room:Z->Prop.
Hypothesis FactsP:tg_source_facts (tge_projection syntax ids) ids s.
Hypothesis NoBias:tg_bias s=false.
(** The projection's facts at the source's own identities (the projection shares every field but the tail). *)
Local Lemma F_root:tc_root_constantsb (wf_root syntax)=true.
Proof. exact (tgf_root _ _ _ FactsP). Qed.
Local Lemma F_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true.
Proof. exact (tgf_zero _ _ _ FactsP). Qed.
Local Lemma F_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true.
Proof. exact (tgf_one _ _ _ FactsP). Qed.
Local Lemma F_oc:tc_constant_is (wf_root syntax) (tid_oc (tgi_base ids)) Index (Z.of_nat (tg_out_channels s))=true.
Proof. exact (tgf_oc _ _ _ FactsP). Qed.
Local Lemma F_bstride:tc_constant_is (wf_root syntax) (tid_bstride (tgi_base ids)) Index (Z.of_nat (tg_in_channels s*tg_plane s))=true.
Proof. exact (tgf_bstride _ _ _ FactsP). Qed.
Local Lemma F_lout:tc_constant_is (wf_root syntax) (tid_lout (tgi_base ids)) Index (Z.of_nat (tg_out_plane s))=true.
Proof. exact (tgf_lout _ _ _ FactsP). Qed.
Local Lemma F_columns:tc_constant_is (wf_root syntax) (wf_columns syntax) Index (Z.of_nat (tg_out_plane s))=true.
Proof. exact (tgf_columns _ _ _ FactsP). Qed.
Local Lemma F_terms:tc_constant_is (wf_root syntax) (tid_terms (tgi_base ids)) Index (Z.of_nat (tg_terms s))=true.
Proof. exact (tgf_terms _ _ _ FactsP). Qed.
Local Lemma F_mag:tc_constant_is (wf_root syntax) (tid_mag (tgi_base ids)) (Integer W32) 2147483647=true.
Proof. exact (tgf_mag _ _ _ FactsP). Qed.
Local Lemma F_inf:tc_constant_is (wf_root syntax) (tid_inf (tgi_base ids)) (Integer W32) 2139095040=true.
Proof. exact (tgf_inf _ _ _ FactsP). Qed.
Local Lemma F_half:tc_constant_is (wf_root syntax) (tid_half (tgi_base ids)) (Integer W32) 4096=true.
Proof. exact (tgf_half _ _ _ FactsP). Qed.
Local Lemma F_keep:tc_constant_is (wf_root syntax) (tid_keep (tgi_base ids)) (Integer W32) 4294959104=true.
Proof. exact (tgf_keep _ _ _ FactsP). Qed.
Local Lemma F_nan:tc_constant_is (wf_root syntax) (tid_nan (tgi_base ids)) (Integer W32) 2143289344=true.
Proof. exact (tgf_nan _ _ _ FactsP). Qed.
Local Lemma F_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true.
Proof. exact (tgf_initial _ _ _ FactsP). Qed.
Local Lemma F_row:map tc_erase (wf_row_prefix syntax)=tc_row_template syntax (tg_row_base ids).
Proof. exact (tgf_row _ _ _ FactsP). Qed.
Local Lemma F_shape:tg_shape_validb s=true.
Proof. exact (tgf_shape _ _ _ FactsP). Qed.
Local Lemma F_row_terms:tc_constant_is (wf_root syntax) (tid_terms (tg_row_base ids)) Index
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

Let payload:=tge_source_payload syntax ids s cfg context epilogue.
Let tge_source_sizes:=tge_source_sizes s.

Definition tg_scatter_event : Prop := forall (rows:Z) parent fuel memory after base wbase obase r j xview wview oview,
  room rows -> 0<=r<rows -> obase = r*lout -> check_execution_context Index64 context=Returned tt ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tgi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (tgi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  parent (tid_channel (tgi_base ids))=Some (ScalarBinding (Bits Index (r mod oc))) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  ep_root_literals_bound (wf_root syntax) parent ->
  (forall view,In view (ep_tail_views epilogue) -> exists descriptor,parent view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout -> 0<=r<scalar_half Index64 Index ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  oc<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (body syntax) parent memory=Returned ([],after) ->
  match address r j with
  | None => after=memory
  | Some addr => exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*addr)
      (encode_integer (config_byte_order cfg) Store32
        (ep_word (config_hardware cfg) (wf_root syntax) epilogue (tge_dot syntax) (tge_fixed_values syntax ids r j (r mod oc)) (Z.to_nat (obase+j))
          (tge_event_load cfg context parent memory) (tg_event_chain ids s cfg context memory xview wview base wbase j)))) end.
Hypothesis Event:tg_scatter_event.

Theorem tg_scatter_source_events : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain_with body syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> room rows -> tge_source_sizes rows ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (tgi_event_write (view_allocation output_view) lout (tg_scatter_index s address)
    (payload (tge_event_load cfg context env snapshot) snapshot xview wview)) events /\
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
  induction Chain as [memory|event following final Execute Chain IH];intros Captures Bounds Rows Fits Sizes Frame.
  - split;[constructor|exact Frame].
  - inversion Captures as [|? ? Capture TailCaptures];subst.
    inversion Bounds as [|? ? Bound TailBounds];subst;destruct Bound as [RowBound ColumnBound].
    unfold wf_event_capture,wf_column_capture in Capture.
    set (row:=wf_event_row event) in *;set (column:=wf_event_column event) in *.
    unfold tge_source_sizes,Tf32ConvEpilogueKernel.tge_source_sizes in Sizes.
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
    pose proof (Event rows parent (wf_event_fuel event)
      (wf_event_before event) (wf_event_after event) (row/oc*bstride) (row mod oc*wterms) (row*lout) row column
      xview wview output_view
      Fits ltac:(lia) eq_refl Context (fun id v C V=>Kept _ _ (ConstantI id v C V)) WordConstants (Kept _ _ RZero) (Kept _ _ ROne)
      (Kept _ _ ltac:(rewrite (Constant _ _ _ F_terms),Small by lia;reflexivity))
      (KC _ _ Hbase) (KC _ _ Hwbase) (KC _ _ Hobase) Hj Hr Hch
      ltac:(intros i E;rewrite Init in E;injection E as <-;exact (Kept _ _ HInit))
      (Kept _ _ (RootKept _ _ Hx)) (Kept _ _ (RootKept _ _ Hw)) ParentView Width Offset Strides
      LiteralsBound
      ltac:(intros view M;destruct (TailBound view M) as [descriptor Known];exists descriptor;exact (Kept _ _ (RootKept _ _ Known)))
      Qb Mt RL0 ltac:(unfold lout in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold bstride in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold plane in *;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold oc in *;lia)
      Execute) as Effect. fold oc in Effect.
    assert (Write:tgi_event_write (view_allocation output_view) lout (tg_scatter_index s address)
      (payload (tge_event_load cfg context env snapshot) snapshot xview wview) event).
    { unfold tgi_event_write,wf_event_output;fold row column.
      assert (AddressIs:tg_scatter_index s address (Z.to_nat (row*lout+column))=address row column).
      { unfold tg_scatter_index;fold lout oc;rewrite Z2Nat.id by lia.
        replace ((row*lout+column)/lout) with row by (apply Z.div_unique with (r:=column);lia).
        replace ((row*lout+column) mod lout) with column by (apply Z.mod_unique with (q:=row);lia).
        reflexivity. }
      rewrite AddressIs.
      destruct (address row column) as [addr|];[|exact Effect].
      destruct Effect as [allocation [Present Written]]. exists allocation;split;[exact Present|rewrite Written].
      remember (tg_event_chain ids s cfg context (wf_event_before event) xview wview
        (row/oc*bstride) (row mod oc*wterms) column) as W eqn:EW.
      f_equal;f_equal.
      unfold payload,tge_source_payload,tge_source_word;rewrite Z2Nat.id by lia;fold lout oc.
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
    { destruct (address row column);[|rewrite Effect;exact Frame].
      destruct Effect as [allocation [_ Written]]. intros id Different;rewrite Written;unfold subgroup_output_memory;rewrite replace_allocation_other by exact Different.
      apply Frame;exact Different. }
    destruct (IH TailCaptures TailBounds Rows Fits Sizes NextFrame) as [Writes FinalFrame].
    split;[constructor;[exact Write|exact Writes]|exact FinalFrame].
Qed.

(** The complete source run: the caller memory with every output element [idx < rows*OP] replaced by
    its declared source word. *)
Theorem tg_scatter_source_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> room rows -> tge_source_sizes rows ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel_with syntax (body syntax)) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (tgi_reference_cells (payload (tge_event_load cfg context env (listed_memory entries)) (listed_memory entries)
      xview wview) (tg_scatter_index s address) (rev (seq 0 (Z.to_nat (rows*lout))))
      (allocation_cells allocation))).
Proof.
  intros env schema values entries output_view xview wview rows fuel returned final Contract Noalias Parameters Output Context
    Hx Hw Rows RowsNonnegative Fits Sizes Run.
  pose proof FactsP as FP.
  unfold wf_kernel_with in Run.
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
  unfold tge_source_sizes,Tf32ConvEpilogueKernel.tge_source_sizes in Sizes.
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
  { assert (Erase:forall li,forallb pure_prefix_instruction (map tc_erase li)=forallb pure_prefix_instruction li).
    { induction li as [|i rest IH];[reflexivity|cbn;rewrite IH;destruct i;reflexivity]. }
    rewrite <-Erase,F_row;reflexivity. }
  destruct (wf_kernel_tail_events_with body syntax cfg context root remaining (listed_memory entries) returned final rows lout Context
    RowPure Zero One RootRows RowsRange Columns ColumnsHalf Tail) as [Returned [events [Chain [Captures Coordinates]]]].
  pose proof (wf_event_bounds _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Bounds.
  pose proof (wf_coordinates_complete _ _ _ RowsNonnegative (ltac:(lia):0<=lout) Coordinates) as Coverage.
  destruct (tg_scatter_source_events env root (listed_memory entries) schema values entries output_view xview wview rows events
    (listed_memory entries) final Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds RowsNonnegative Fits
    ltac:(unfold tge_source_sizes,Tf32ConvEpilogueKernel.tge_source_sizes;exact Sizes) ltac:(intros id Different;reflexivity))
    as [Writes _].
  destruct (caller_argument_view_valid _ _ _ _ _ _ _ _ Contract Output) as [Global [Admission [allocation [Present Live]]]].
  split;[exact Returned|exists allocation;split;[exact Present|]].
  eapply tgi_source_complete_bytes;[exact Chain|exact Writes|exact Present|].
  rewrite Coverage,Z2Nat.inj_mul by lia;reflexivity.
Qed.
End ScatterKernel.

Section Kernel.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable parameters:list (nat*runtime_type).
Variable out_position:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable epilogue index:list structured_instruction.
Variable x:tgi_ids.
Variable l:tgi_layout.
Variable crop:option tgi_crop.
Hypothesis CropValid:tgi_crop_validb l crop=true.
Hypothesis CropFacts:match crop with None=>True | Some c=>
  crop_of syntax (crop_ops c)=Some c /\ map tc_erase (crop_ops c)=crop_pattern syntax (crop_ops c) end.
Definition tgi_crop_fits rows := match crop with None=>True | Some c=>
  ((rows-1)/Z.of_nat (tg_out_channels s)+1)*tgi_output_span l crop<=crop_capacity c end.
Hypothesis Facts:tgi_source_facts syntax ids s epilogue index x l.
Local Lemma FactsP:tg_source_facts (tge_projection syntax ids) ids s.
Proof. exact (tgif_conv _ _ _ _ _ _ _ Facts). Qed.
Local Lemma NoBias:tg_bias s=false.
Proof. exact (tgif_no_bias _ _ _ _ _ _ _ Facts). Qed.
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

Let payload:=tge_source_payload syntax ids s cfg context epilogue.
Let tge_source_sizes:=tge_source_sizes s.

Local Lemma layout_crop_axes rows c :
  0<rows -> tgi_layout_facts oc lout l -> tgi_crop_validb l (Some c)=true ->
  ((rows-1)/oc+1)*tgi_span l<4611686018427387904 ->
  (0<crop_full_h c<4611686018427387904) /\ crop_full_w c<9223372036854775808.
Proof.
  intros R [O W H S P T OC OP] Valid Bound.
  destruct (tgi_crop_dimensions _ _ Valid) as [SH [SW [PH [PW _]]]].
  assert (C:0<oc) by nia.
  pose proof (Z.div_pos (rows-1) oc ltac:(lia) ltac:(lia)).
  set (n:=(rows-1)/oc+1) in *.
  assert (A:1<=n*tgl_oct l) by nia.
  assert (B:tgl_hq l <= (n*tgl_oct l)*tgl_hq l) by (rewrite <-Z.mul_1_l at 1;apply Z.mul_le_mono_nonneg_r;lia).
  assert (D:1 <= (n*tgl_oct l)*tgl_hq l*tgl_sh l) by nia.
  assert (E:tgl_wq l <= ((n*tgl_oct l)*tgl_hq l*tgl_sh l)*tgl_wq l)
    by (rewrite <-Z.mul_1_l at 1;apply Z.mul_le_mono_nonneg_r;lia).
  unfold tgi_span in Bound. rewrite !Z.mul_assoc in Bound.
  assert (F: (n*tgl_oct l*tgl_hq l*tgl_sh l) <= n*tgl_oct l*tgl_hq l*tgl_sh l*tgl_wq l)
    by (apply tgi_mono;lia).
  nia.
Qed.
Local Definition layout_room rows := tgi_crop_fits rows /\
  ((rows-1)/Z.of_nat (tg_out_channels s)+1)*tgi_span l<4611686018427387904.
Local Lemma layout_event : tg_scatter_event syntax ids s cfg context epilogue
  (fun r j=>tgi_store_address crop (tgi_address oc l r j)) (tgi_column crop) layout_room.
Proof.
  intros rows parent fuel memory after base wbase obase r j xview wview oview [Fits Span] Row Obase Context.
  intros Constant Constants Hzero Hone Hterms Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout Element Offset Strides
    Literals Views B0 W0 O0 J0 R0 AddressBound WeightBound OutputBound PlaneBound LoutBound OcBound Run.
  pose proof (tgi_layout_validb_facts _ _ (tgif_layout _ _ _ _ _ _ _ Facts)) as LF.
  pose proof (tgi_address_bound _ _ _ LF rows r j Row J0) as AddressRange.
  eapply (tgi_event_store syntax ids s cfg context FactsP Context epilogue index x l Facts crop);
    try eassumption.
  - unfold oc in *; lia.
  - unfold tgi_crop_fits in Fits. destruct crop as [c|];[|exact I]. destruct CropFacts as [Of Pattern].
    destruct (tgi_crop_dimensions _ _ CropValid) as [SH [SW [PH [PW [H [W Cap]]]]]].
    split;[exact Of|split;[exact Pattern|split;[exact H|split;[|split;[exact W|split;[|split;[exact Cap|]]]]]]].
    1,2: destruct (layout_crop_axes rows c ltac:(lia) LF CropValid Span);assumption.
    intros addr Store. pose proof (tgi_crop_address_bound _ _ _ _ rows r j addr
      (tgi_layout_validb_facts _ _ (tgif_layout _ _ _ _ _ _ _ Facts)) CropValid Row J0 Store).
    unfold tgi_crop_fits in Fits;unfold oc in *;lia.
Qed.
Theorem tgi_source_event_writes : forall env root snapshot schema values entries output_view xview wview rows events memory final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  eval_pure_prefix Index64 context (wf_root syntax) env=Returned root ->
  wf_chain_with (tgi_column crop) syntax cfg context memory events final ->
  Forall (wf_event_capture syntax context root) events ->
  Forall (fun event=>0<=wf_event_row event<rows /\ 0<=wf_event_column event<lout) events ->
  0<=rows -> tgi_crop_fits rows -> tge_source_sizes rows -> ((rows-1)/Z.of_nat (tg_out_channels s)+1)*tgi_span l<4611686018427387904 ->
  subgroup_unchanged_inputs (view_allocation output_view) memory snapshot ->
  Forall (tgi_event_write (view_allocation output_view) lout (tgi_index_address s l crop)
    (payload (tge_event_load cfg context env snapshot) snapshot xview wview)) events /\
  subgroup_unchanged_inputs (view_allocation output_view) final snapshot.
Proof.
  intros * Contract Noalias Parameters Output Context Hx Hw Root Chain Captures Bounds Positive Fits Sizes Span Frame.
  eapply (tg_scatter_source_events syntax ids s parameters out_position cfg context epilogue
    (fun r j=>tgi_store_address crop (tgi_address oc l r j)) (tgi_column crop) layout_room
    FactsP NoBias OutputView ReadViews OutputAt TailViews TailRead layout_event);
    try eassumption. split;assumption.
Qed.
Theorem tgi_source_kernel_bytes : forall env schema values entries output_view xview wview rows fuel returned final,
  input_contract_valid Index64 cfg (map snd parameters) schema values entries ->
  native_argument_noaliasb (map snd parameters) schema out_position=true ->
  parameter_environment parameters values env -> argument_view values out_position=Some output_view ->
  check_execution_context Index64 context=Returned tt ->
  env (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wf_rows syntax)=Some (ScalarBinding (Bits Index rows)) -> 0<=rows -> tgi_crop_fits rows -> tge_source_sizes rows ->
  ((rows-1)/Z.of_nat (tg_out_channels s)+1)*tgi_span l<4611686018427387904 ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] (wf_kernel_with syntax (tgi_column crop syntax)) env (listed_memory entries)=Returned (returned,final) ->
  returned=[] /\ exists allocation,listed_memory entries (view_allocation output_view)=Some allocation /\
  byte_memory_equiv final (subgroup_output_memory (listed_memory entries) (view_allocation output_view) allocation
    (tgi_reference_cells (payload (tge_event_load cfg context env (listed_memory entries)) (listed_memory entries)
      xview wview) (tgi_index_address s l crop) (rev (seq 0 (Z.to_nat (rows*lout))))
      (allocation_cells allocation))).
Proof.
  intros * Contract Noalias Parameters Output Context Hx Hw Rows Positive Fits Sizes Span Run.
  eapply (tg_scatter_source_bytes syntax ids s parameters out_position cfg context epilogue
    (fun r j=>tgi_store_address crop (tgi_address oc l r j)) (tgi_column crop) layout_room
    FactsP NoBias OutputView ReadViews OutputAt TailViews TailRead layout_event);
    try eassumption. split;assumption.
Qed.
End Kernel.
